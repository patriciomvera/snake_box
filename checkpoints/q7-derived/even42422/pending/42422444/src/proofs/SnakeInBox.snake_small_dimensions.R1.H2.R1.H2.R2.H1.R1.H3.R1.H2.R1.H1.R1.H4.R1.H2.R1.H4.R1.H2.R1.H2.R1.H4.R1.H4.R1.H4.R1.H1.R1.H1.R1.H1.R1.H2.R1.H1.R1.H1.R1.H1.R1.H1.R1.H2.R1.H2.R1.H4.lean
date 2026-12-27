import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s32423 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 83571943604235) (lf 882798991359115306) (lf 90117)) (node (lf 7046766601) (lf 8412670155297269645356) (lf 7046766601) (lf 7046766601)) (node (lf 130306155323595) (lf 137998104739852) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407076245678) (lf 882806691161735176) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 221195) (lf 1116998270033264704) (lf 999913472794427462) (lf 221195)) (node (lf 16040583343) (lf 102263037968442) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 138004682096666) (lf 14698569875) (lf 14698569875)) (node (lf 2105533) (lf 101164465258508) (lf 2105533) (lf 2105533))) (node (node (lf 12013707411) (lf 1138794) (lf 12013707411) (lf 12013707411)) (node (lf 864796144299262110) (lf 954875278302806092) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1826911) (lf 138001864130628) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 936849887495585812) (lf 3277089) (lf 3277089))) (node (node (lf 1279072873855746060) (lf 954865381221548072) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 8412670172896167501956) (lf 14630764634) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1108016365787996386) (lf 7453115184498247565320) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3391829) (lf 107756837699610) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1204359) (lf 10201653272) (lf 1044931877553242160) (lf 1204359)) (node (lf 837765199746654346) (lf 11543756844) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449747535) (lf 1103509461450686476) (lf 7449747535) (lf 7449747535)) (node (lf 2056419) (lf 8560172030501967134728) (lf 2056419) (lf 2056419))) (node (node (lf 918828891648401546) (lf 1117004867103031372) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12550824099) (lf 918839885556187200) (lf 12550824099) (lf 12550824099)) (node (lf 14967005335) (lf 138003608223776) (lf 14967005335) (lf 14967005335)) (node (lf 3187075) (lf 882782497476739084) (lf 3187075) (lf 3187075))) (node (node (lf 954846693886673028) (lf 83571339755544) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115557171377) (lf 9150611993433217990732) (lf 106115557171377) (lf 106115557171377)) (node (lf 12986944728738600517712) (lf 134702925807678) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178801) (lf 82465519779862) (lf 3178801) (lf 3178801))) (node (node (lf 2214846489) (lf 105561572507688) (lf 2214846489) (lf 2214846489)) (node (lf 48933166964745) (lf 125352782151780) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282128667113555558440) (lf 675614713043927048) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3318163) (lf 936845484885409824) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 327691) (lf 130854232637510) (lf 4630618117)) (node (lf 95119232770189) (lf 900822188511789114) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395977) (lf 1103509461987557396) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130791) (lf 8781650052977196253192) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695883) (lf 1035947770391609434) (lf 1695883) (lf 1695883)) (node (lf 136352328261784) (lf 9150593972437638709312) (lf 136352328261784) (lf 136352328261784)) (node (lf 66526963769369) (lf 1130525563267301412) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293449) (lf 765693303332225044) (lf 3293449) (lf 3293449))) (node (node (lf 48930482233365) (lf 8265042148516679974936) (lf 48930482233365) (lf 48930482233365)) (node (lf 14161584323) (lf 8486511196778003169364) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 16442392646) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 855766398478565398) (lf 3391803) (lf 3391803))) (node (node (lf 12013838499) (lf 119853881704488) (lf 12013838499) (lf 12013838499)) (node (lf 127557309112516) (lf 1103464381204840456) (lf 127557309112516) (lf 127557309112516)) (node (lf 61030076801099) (lf 909801896485797896) (lf 61030076801099) (lf 61030076801099)) (node (lf 3457387) (lf 127550328717344) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1122313) (lf 1035930178205564986) (lf 8781560010671462629438) (lf 1122313)) (node (lf 1433647) (lf 119859250413626) (lf 1433647) (lf 1433647)) (node (lf 1008921229322158224) (lf 1103509462121775126) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056315) (lf 8559955859918876213260) (lf 2056315) (lf 2056315))) (node (node (lf 3288604689) (lf 1035953267949748324) (lf 3288604689) (lf 3288604689)) (node (lf 12953559213) (lf 9150503904843137646664) (lf 12953559213) (lf 12953559213)) (node (lf 104576584816600607743361050) (lf 1103489672657010736) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293463) (lf 81369766297620) (lf 3293463) (lf 3293463))) (node (node (lf 3959644179) (lf 126454038577176) (lf 3959644179) (lf 3959644179)) (node (lf 125908377182403) (lf 1117009264277127252) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307766132901) (lf 134705744511064) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162439) (lf 792723697592205338) (lf 3162439) (lf 3162439))) (node (node (lf 94569074278532) (lf 1032232) (lf 94569074278532) (lf 94569074278532)) (node (lf 927853687049044106) (lf 1130511267736879112) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676909) (lf 738665110377365512) (lf 15906676909) (lf 15906676909)) (node (lf 3506553) (lf 1044936279626416164) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 155659) (lf 83571943735320) (lf 101166881636400) (lf 155659)) (node (lf 1400875) (lf 8486484153190006341676) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 1130496974353940492) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007699) (lf 1044936277747367944) (lf 1007699) (lf 1007699))) (node (node (lf 1400971) (lf 109960491778120) (lf 127550328864838) (lf 1400971)) (node (lf 35737416572945) (lf 7822320312737077985344) (lf 35737416572945) (lf 35737416572945)) (node (lf 51133264076869) (lf 138000520839200) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153058959936815292) (lf 936825693675978764) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 945853788350218387) (lf 16643981323) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 105565935485086) (lf 8412697194487219961932) (lf 105565935485086) (lf 105565935485086)) (node (lf 12913288357932668928030) (lf 134704134553680) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3227941) (lf 7453367392674450538516) (lf 3227941) (lf 3227941))) (node (node (lf 4228128799) (lf 102261695397928) (lf 4228128799) (lf 4228128799)) (node (lf 1468229558448218178) (lf 1026943868799320160) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 135255904026855) (lf 666607513386516488) (lf 135255904026855) (lf 135255904026855)) (node (lf 3178841) (lf 127550328717338) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1335435) (lf 105562444922920) (lf 936853188446388286) (lf 1335435)) (node (lf 26941055131685) (lf 8043645209526441345082) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 1103472078591655956) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 74772696842248) (lf 1859763) (lf 1859763))) (node (node (lf 385035) (lf 1008922874092453972) (lf 385035) (lf 385035)) (node (lf 2523156) (lf 8486457142587358347328) (lf 2523156) (lf 2523156)) (node (lf 135254830104726) (lf 1103478676735262756) (lf 135254830104726) (lf 135254830104726)) (node (lf 3260675) (lf 1071933684510818316) (lf 3260675) (lf 3260675))) (node (node (lf 1252017190694215698) (lf 8412490000317058220056) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 1153027620231151792) (lf 1035940072937799756) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 141302345490641) (lf 1130531062570352702) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309873) (lf 82469277876246) (lf 3309873) (lf 3309873))) (node (node (lf 6509830169) (lf 981896874993221672) (lf 6509830169) (lf 6509830169)) (node (lf 57730333745221) (lf 15435907174) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835899593) (lf 7231799291609604079624) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490145) (lf 107764488110112) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9463472261) (lf 9060728872) (lf 999913478834339920) (lf 9463472261)) (node (lf 97318390243469) (lf 112162668904506) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632502259728) (lf 137998775877654) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1693419988264484952) (lf 666609712812425228) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1433759) (lf 14630469643) (lf 1433759) (lf 1433759)) (node (lf 1414197357364863002) (lf 9150611986836148224064) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 12691900407449987481624) (lf 1130500274902138922) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3244301) (lf 81368558288916) (lf 3244301) (lf 3244301))) (node (node (lf 84122774184073) (lf 8412670144302153367576) (lf 84122774184073) (lf 84122774184073)) (node (lf 1613893) (lf 1026937270387376212) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 138004279394374) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 936831191771381782) (lf 3522875) (lf 3522875))) (node (node (lf 1017911383730454691) (lf 1026943867054456872) (lf 1017911383730454691) (lf 1017911383730454691)) (node (lf 1663051) (lf 134699301470216) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261609002) (lf 738665108095631368) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3244399) (lf 122052099637280) (lf 3244399) (lf 3244399)))) (node (node (node (lf 9740205143287027277828) (lf 1116994971498381370) (lf 909834881834991684) (lf 9740205143287027277828)) (node (lf 7449485359) (lf 1008908578226700346) (lf 7449485359) (lf 7449485359)) (node (lf 5704933443) (lf 137999715434522) (lf 5704933443) (lf 5704933443)) (node (lf 1007675) (lf 675616915825278988) (lf 1007675) (lf 1007675))) (node (node (lf 11879456909) (lf 1117018060974129252) (lf 11879456909) (lf 11879456909)) (node (lf 69823350956091) (lf 119860189937736) (lf 69823350956091) (lf 69823350956091)) (node (lf 137453652033738) (lf 1103492971191943216) (lf 137453652033738) (lf 137453652033738)) (node (lf 3244315) (lf 7231862348601457147924) (lf 3244315) (lf 3244315))) (node (node (lf 85232590957989897410068490) (lf 136349643374616) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377215173) (lf 9150593986731289870426) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003056068993060733092) (lf 1130534363923857512) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293511) (lf 101166478606362) (lf 3293511) (lf 3293511))) (node (node (lf 1026915284114751620) (lf 102266124582956) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 1130514566271811592) (lf 1679437) (lf 1679437)) (node (lf 61030076833871) (lf 8560027915313891016712) (lf 61030076833871) (lf 61030076833871)) (node (lf 3375485) (lf 936838888352776228) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548883) (lf 918817895927611416) (lf 882802288686039088) (lf 548883)) (node (lf 90067113590792198824411146) (lf 123156845821996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 936861435992506508) (lf 1130507969470382092) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056437) (lf 7674701293364533772296) (lf 2056437) (lf 2056437))) (node (node (lf 5167489029) (lf 981896874993221643) (lf 8781695125257353756746) (lf 5167489029)) (node (lf 11215908654132681310224) (lf 900825485704495168) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12544200349672429731860) (lf 104461859536928) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 14093884496544902529118) (lf 792710504929165324) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 204821) (lf 136348502573176) (lf 204821) (lf 204821)) (node (lf 175926223028272) (lf 8412724216084984234060) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321423) (lf 138003608961118) (lf 15101321423) (lf 15101321423)) (node (lf 3260711) (lf 81369766608916) (lf 3260711) (lf 3260711))) (node (node (lf 6375596059) (lf 918839882200645672) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453701) (lf 1117015860944126048) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273498665) (lf 828743704423596040) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342681) (lf 792723697592205344) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1597603) (lf 116557292929064) (lf 936856486981271620) (lf 1597603)) (node (lf 26941055082509) (lf 864793390150582330) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 101165002874900) (lf 14966989007) (lf 14966989007)) (node (lf 2007269) (lf 909801897425715208) (lf 2007269) (lf 2007269))) (node (node (lf 9961593105864873607178) (lf 14227767307) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 974911) (lf 954868682575216704) (lf 974911) (lf 974911)) (node (lf 53332287332425) (lf 1130507971080994852) (lf 53332287332425) (lf 53332287332425)) (node (lf 3449251) (lf 6272568606372032331796) (lf 3449251) (lf 3449251))) (node (node (lf 1253401) (lf 7379535382582227583000) (lf 1253401) (lf 1253401)) (node (lf 4765294659) (lf 13691240524) (lf 4765294659) (lf 4765294659)) (node (lf 140752589668560) (lf 1130517868833275972) (lf 140752589668560) (lf 140752589668560)) (node (lf 3473717) (lf 6272631657866327261206) (lf 3473717) (lf 3473717))) (node (node (lf 87046201075363972919787536) (lf 981901273039798312) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 48933703852041) (lf 1032298) (lf 48933703852041) (lf 48933703852041)) (node (lf 1117020816129425608) (lf 8559964864919107715080) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391845) (lf 127555697704992) (lf 3391845) (lf 3391845)))) (node (node (node (lf 10000375941) (lf 11543085067) (lf 130854232637528) (lf 10000375941)) (node (lf 103915460010125) (lf 8265096210403906191418) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085573321) (lf 1130500273559961622) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303956299961) (lf 828743704692031500) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1187857) (lf 119856096591962) (lf 1187857) (lf 1187857)) (node (lf 105015911276715) (lf 12885770304) (lf 105015911276715) (lf 105015911276715)) (node (lf 52233044189211) (lf 1130514568553513002) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244303) (lf 738671705165398036) (lf 3244303) (lf 3244303))) (node (node (lf 828746454143238280) (lf 8486484142194890063896) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 46734143692805) (lf 1035944469642133588) (lf 46734143692805) (lf 46734143692805)) (node (lf 13134568226422340206660) (lf 1130525565817438282) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3375425) (lf 93461307195418) (lf 3375425) (lf 3375425))) (node (node (lf 6778298403) (lf 15301640232) (lf 6778298403) (lf 6778298403)) (node (lf 58829979607107) (lf 1130496974085505032) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315742821) (lf 74771488571400) (lf 7315742821) (lf 7315742821)) (node (lf 3359091) (lf 7010555471708161441828) (lf 3359091) (lf 3359091)))) (node (node (node (lf 110511187435657) (lf 900825487650652224) (lf 1071964470836248644) (lf 110511187435657)) (node (lf 516143) (lf 125356808634426) (lf 516143) (lf 516143)) (node (lf 12470404363979179180050) (lf 138001460477978) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 1007709) (lf 101164465209356) (lf 1007709) (lf 1007709))) (node (node (lf 14027202705) (lf 15435874315) (lf 14027202705) (lf 14027202705)) (node (lf 4228341791) (lf 9150611991234194735176) (lf 4228341791) (lf 4228341791)) (node (lf 6241869901) (lf 134701986283568) (lf 6241869901) (lf 6241869901)) (node (lf 3375389) (lf 738671708655091732) (lf 3375389) (lf 3375389))) (node (node (lf 1812111373) (lf 981879282806915112) (lf 1812111373) (lf 1812111373)) (node (lf 117111747289221) (lf 9150612001129799385178) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616135) (lf 630578716770140168) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342667) (lf 104465953177626) (lf 3342667) (lf 3342667))) (node (node (lf 843817) (lf 7822320301741961707564) (lf 843817) (lf 843817)) (node (lf 59928551710733) (lf 137997836812296) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438291503) (lf 765686709349597192) (lf 69826438291503) (lf 69826438291503)) (node (lf 3473789) (lf 792726998811541546) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1138821) (lf 981868290979348504) (lf 999895880608301104) (lf 1138821)) (node (lf 102816082665643) (lf 126455380754476) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695823) (lf 1130514566540247052) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 882780298453483528) (lf 2056439) (lf 2056439))) (node (node (lf 112711552835717) (lf 13691314252) (lf 8781695128555888640080) (lf 112711552835717)) (node (lf 105564995961004) (lf 8043699256020504772672) (lf 105564995961004) (lf 105564995961004)) (node (lf 134154714497220) (lf 16844898336) (lf 134154714497220) (lf 134154714497220)) (node (lf 17249018049) (lf 936849886958714892) (lf 17249018049) (lf 17249018049))) (node (node (lf 117108257235091) (lf 1008889885857480728) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115691421873) (lf 9150593979034708475980) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332690018337) (lf 134702925660222) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195179) (lf 8191291198819703324692) (lf 3195179) (lf 3195179))) (node (node (lf 12819095703) (lf 1026926274868150312) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852103) (lf 1117015861346893920) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500738633) (lf 7674512142180183867400) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490139) (lf 1044925280483049504) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409359877) (lf 126450682626059) (lf 114361557975110) (lf 1409359877)) (node (lf 97318390292645) (lf 8043681238323460374586) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 1130517865612050452) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 8560226073697495678984) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433745) (lf 116556688949259) (lf 1433745) (lf 1433745)) (node (lf 16644571321) (lf 9150566950839874437184) (lf 16644571321) (lf 16644571321)) (node (lf 48933972287513) (lf 1130514568150859812) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178761) (lf 7674521155976508391444) (lf 3178761) (lf 3178761))) (node (node (lf 18143619768329) (lf 837753102030815256) (lf 18143619768329) (lf 18143619768329)) (node (lf 5570617411) (lf 119860995244116) (lf 5570617411) (lf 5570617411)) (node (lf 7181492323) (lf 1103509465208782916) (lf 7181492323) (lf 7181492323)) (node (lf 3408183) (lf 792716003695263766) (lf 3408183) (lf 3408183))) (node (node (lf 352291) (lf 14227767336) (lf 352291) (lf 352291)) (node (lf 128107132035269) (lf 1103458883646619656) (lf 128107132035269) (lf 128107132035269)) (node (lf 61030211084363) (lf 101164196773896) (lf 61030211084363) (lf 61030211084363)) (node (lf 3539301) (lf 936856480001851424) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221666949) (lf 981886982408585274) (lf 882809986475393086) (lf 13221666949)) (node (lf 8707655931444491223180) (lf 954865384040333370) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085524113) (lf 1130514567211335702) (lf 123709085524113) (lf 123709085524113)) (node (lf 9445854497302812360888) (lf 7453151215494289850380) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5435957261) (lf 15033524320) (lf 5435957261) (lf 5435957261)) (node (lf 1126003273486450858) (lf 1116998269160849472) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 50033349713947) (lf 1130534359763107882) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162391) (lf 855765297221861396) (lf 3162391) (lf 3162391))) (node (node (lf 101165338640520) (lf 1008889887871205400) (lf 101165338640520) (lf 101165338640520)) (node (lf 117111478853827) (lf 14227947604) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134568226422339960868) (lf 138002668650576) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3547567) (lf 4697882650) (lf 3547567) (lf 3547567))) (node (node (lf 6778363941) (lf 868392) (lf 6778363941) (lf 6778363941)) (node (lf 99740291233317385788735498) (lf 138001058430984) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315693613) (lf 6272631650169745866760) (lf 7315693613) (lf 7315693613)) (node (lf 3375481) (lf 855785095276511268) (lf 3375481) (lf 3375481)))) (node (node (node (lf 900803497552822404) (lf 1035933476740448320) (lf 1044942872669519940) (lf 900803497552822404)) (node (lf 12819243183) (lf 126456320278586) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 138002265882650) (lf 14295916691) (lf 14295916691)) (node (lf 2056429) (lf 936825693675929612) (lf 2056429) (lf 2056429))) (node (node (lf 1812111379) (lf 126452897923174) (lf 1812111379) (lf 1812111379)) (node (lf 8523341855) (lf 136352864600136) (lf 8523341855) (lf 8523341855)) (node (lf 794717) (lf 1130534360165761072) (lf 794717) (lf 794717)) (node (lf 3490077) (lf 792714904183635988) (lf 3490077) (lf 3490077))) (node (node (lf 6241394701) (lf 11543085096) (lf 6241394701) (lf 6241394701)) (node (lf 7822338331541218279556) (lf 14630600794) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927751) (lf 828739306377019400) (lf 7449927751) (lf 7449927751)) (node (lf 3244369) (lf 12348751898) (lf 3244369) (lf 3244369))) (node (node (lf 2751766537) (lf 112161729380396) (lf 2751766537) (lf 2751766537)) (node (lf 59928551661581) (lf 1130534357481406472) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040902830) (lf 792708305905909768) (lf 16040902830) (lf 16040902830)) (node (lf 3383707) (lf 101166478983210) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 9060024331) (lf 855785096081817648) (lf 155653)) (node (lf 26940786647049) (lf 954857686116761644) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082829) (lf 137998104789004) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007735) (lf 101164197134344) (lf 1007735) (lf 1007735))) (node (node (lf 352267) (lf 105561572507659) (lf 1044949469739221062) (lf 352267)) (node (lf 1071961176731410602) (lf 136351925076026) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 1744981) (lf 134701180551200) (lf 1744981) (lf 1744981)) (node (lf 2007277) (lf 855760899175350284) (lf 2007277) (lf 2007277))) (node (node (lf 14161191059) (lf 136348770959466) (lf 14161191059) (lf 14161191059)) (node (lf 105565935583406) (lf 116561923440716) (lf 105565935583406) (lf 105565935583406)) (node (lf 69825498701915) (lf 16443179078) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293473) (lf 101165002588180) (lf 3293473) (lf 3293473))) (node (node (lf 1302559) (lf 981886979388424232) (lf 1302559) (lf 1302559)) (node (lf 56630151028807) (lf 1117012562812010586) (lf 56630151028807) (lf 56630151028807)) (node (lf 1108016365787996386) (lf 630578720528236552) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3424597) (lf 111055641034778) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335431) (lf 1116976279532273688) (lf 882809992917844030) (lf 1335431)) (node (lf 837764100167843978) (lf 7379562422871689527354) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5302214727) (lf 1130534357749841932) (lf 5302214727) (lf 5302214727)) (node (lf 2056403) (lf 8781532959386884407304) (lf 2056403) (lf 2056403))) (node (node (lf 918828891447050372) (lf 112158642372619) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12550824083) (lf 8043735284817523802176) (lf 12550824083) (lf 12550824083)) (node (lf 16577716375) (lf 134705744511008) (lf 16577716375) (lf 16577716375)) (node (lf 3195139) (lf 882782498684698636) (lf 3195139) (lf 3195139))) (node (node (lf 116558232961156) (lf 7084324427007554584600) (lf 116558232961156) (lf 116558232961156)) (node (lf 141300197695665) (lf 1026932873683042380) (lf 141300197695665) (lf 141300197695665)) (node (lf 12986944728738600517664) (lf 138001460691006) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211569) (lf 101165136298006) (lf 3211569) (lf 3211569))) (node (node (lf 4362346527) (lf 1035937872303685672) (lf 4362346527) (lf 4362346527)) (node (lf 57729259986953) (lf 136354743648356) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835916005) (lf 6051207670890045292552) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342687) (lf 96762929217568) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483200005) (lf 1138728) (lf 111063023157322) (lf 2483200005)) (node (lf 130303739125925) (lf 8265060181606887161914) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750363153) (lf 1130531059751780372) (lf 53331750363153) (lf 53331750363153)) (node (lf 2040055) (lf 8781695088973470040072) (lf 2040055) (lf 2040055))) (node (node (lf 1302663) (lf 119853881704459) (lf 1302663) (lf 1302663)) (node (lf 1531963) (lf 1008911878103760960) (lf 1531963) (lf 1531963)) (node (lf 66526426767385) (lf 1103509463061299236) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326217) (lf 101165002080276) (lf 3326217) (lf 3326217))) (node (node (lf 48929945329673) (lf 109961363914776) (lf 48929945329673) (lf 48929945329673)) (node (lf 15235326147) (lf 123159530176596) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 16845045830) (lf 15504007363) (lf 15504007363)) (node (lf 3440955) (lf 882787995034877974) (lf 3440955) (lf 3440955))) (node (node (lf 15235063971) (lf 14630469672) (lf 15235063971) (lf 15235063971)) (node (lf 114362699776136) (lf 1130485978969063432) (lf 114362699776136) (lf 114362699776136)) (node (lf 61030076801067) (lf 74772696481800) (lf 61030076801067) (lf 61030076801067)) (node (lf 3506539) (lf 111056580591648) (lf 3506539) (lf 3506539)))) (node (node (node (lf 40134926016521) (lf 102263641948218) (lf 936853182003937342) (lf 40134926016521)) (node (lf 3288719403) (lf 981886981804605498) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229187940496) (lf 1130531059885998102) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1040507) (lf 8781316788803793485836) (lf 1040507) (lf 1040507))) (node (node (lf 5436088337) (lf 15301927012) (lf 5436088337) (lf 5436088337)) (node (lf 105565801365676) (lf 954873079279550536) (lf 105565801365676) (lf 105565801365676)) (node (lf 122610245066955) (lf 1130511270421233712) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326231) (lf 1071938082556870676) (lf 3326231) (lf 3326231))) (node (node (lf 6107127827) (lf 1035911485635477528) (lf 6107127827) (lf 6107127827)) (node (lf 117111747322053) (lf 8412724223781565628506) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108474179749) (lf 138004682096728) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211591) (lf 90164651393050) (lf 3211591) (lf 3211591))) (node (node (lf 125355869642914) (lf 7084387488397454164012) (lf 125355869642914) (lf 125355869642914)) (node (lf 981897982156300426) (lf 134699301781512) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15906480301) (lf 7453223270889304653832) (lf 15906480301) (lf 15906480301)) (node (lf 3539321) (lf 855774095059959844) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286731) (lf 83572212170776) (lf 1044936280431722544) (lf 286731)) (node (lf 58827831877675) (lf 981879283881033772) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323533) (lf 1103478675124649996) (lf 130306155323533) (lf 130306155323533)) (node (lf 811091) (lf 7231979435594699227144) (lf 811091) (lf 811091))) (node (node (lf 1663115) (lf 13422878792) (lf 130849266401350) (lf 1663115)) (node (lf 91880723694654925561987088) (lf 8043681241621995257920) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48933972254741) (lf 16443179040) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975227999) (lf 76971719786508) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1220629) (lf 16644137080) (lf 1220629) (lf 1220629)) (node (lf 105015844126878) (lf 981896876067078220) (lf 105015844126878) (lf 105015844126878)) (node (lf 12913288357382577569822) (lf 138002669437008) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162407) (lf 7674728321559367811092) (lf 3162407) (lf 3162407))) (node (node (lf 6375612447) (lf 12482723880) (lf 6375612447) (lf 6375612447)) (node (lf 1468229558850879559) (lf 1035951066711900256) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 135255904018658) (lf 666607513789169672) (lf 135255904018658) (lf 135255904018658)) (node (lf 3211609) (lf 111056580591642) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1597579) (lf 109960223064104) (lf 104465953390654) (lf 1597579)) (node (lf 26941055131661) (lf 8265006138411358617658) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 1130496974890811412) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 999873890375745544) (lf 1728691) (lf 1728691))) (node (node (lf 385055) (lf 1035944471588290644) (lf 385055) (lf 385055)) (node (lf 20669825044) (lf 954868681233039424) (lf 20669825044) (lf 20669825044)) (node (lf 16510501014) (lf 1130500274499485732) (lf 16510501014) (lf 16510501014)) (node (lf 3318163) (lf 675621309711040532) (lf 3318163) (lf 3318163))) (node (node (lf 10268893331) (lf 94568200896536) (lf 10268893331) (lf 10268893331)) (node (lf 1153027620231119024) (lf 13691076684) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140752589668560) (lf 1130534361105285182) (lf 140752589668560) (lf 140752589668560)) (node (lf 3375413) (lf 101165136347158) (lf 3375413) (lf 3375413))) (node (node (lf 4362346513) (lf 1008918473160097832) (lf 4362346513) (lf 4362346513)) (node (lf 48933166948361) (lf 136354877866086) (lf 48933166948361) (lf 48933166948361)) (node (lf 1117020816129425608) (lf 7453160220494521352200) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3514795) (lf 12348604448) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 9329164328) (lf 1044949475108126800) (lf 10000343173)) (node (lf 130304007577765) (lf 9150503897146556252218) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396644407632368042000) (lf 1103472078725873686) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 206716307161192) (lf 6051198665889813790732) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1695903) (lf 14630871130) (lf 1695903) (lf 1695903)) (node (lf 11585104751532957843482) (lf 1026926276613275712) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12691900407449987383320) (lf 1130507971483648042) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3293453) (lf 936830091722440724) (lf 3293453) (lf 3293453))) (node (node (lf 101715094462613) (lf 116558433779736) (lf 101715094462613) (lf 101715094462613)) (node (lf 46734412161093) (lf 125358553464916) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139264549) (lf 138004682096710) (lf 57731139264549) (lf 57731139264549)) (node (lf 3244351) (lf 999881586957287446) (lf 3244351) (lf 3244351))) (node (node (lf 1351717) (lf 123152416636968) (lf 1351717) (lf 1351717)) (node (lf 50032947060803) (lf 137997836353544) (lf 50032947060803) (lf 50032947060803)) (node (lf 109412288167125515646877738) (lf 792708304429383688) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3285391) (lf 127550328864800) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205152083120300036) (lf 102263642112058) (lf 936856480001867844) (lf 9740205152083120300036)) (node (lf 385067) (lf 123157785346106) (lf 385067) (lf 385067)) (node (lf 5704933395) (lf 138000118136858) (lf 5704933395) (lf 5704933395)) (node (lf 2056411) (lf 738667307118837772) (lf 2056411) (lf 2056411))) (node (node (lf 14026940557) (lf 1117018061242564708) (lf 14026940557) (lf 14026940557)) (node (lf 8523358271) (lf 123158724870216) (lf 8523358271) (lf 8523358271)) (node (lf 1126021967331868874) (lf 1130514568956166192) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3277083) (lf 738671707447132180) (lf 3277083) (lf 3277083))) (node (node (lf 2214813717) (lf 837764092583575592) (lf 2214813717) (lf 2214813717)) (node (lf 117111478853765) (lf 1008926171754922074) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074083391570215076) (lf 5460866824533992112136) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342663) (lf 93464394285082) (lf 3342663) (lf 3342663))) (node (node (lf 125355869642884) (lf 837764097147093036) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388921925) (lf 1103496267042521096) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438324303) (lf 8781388844198808289288) (lf 69826438324303) (lf 69826438324303)) (node (lf 3391869) (lf 999889283538681892) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548899) (lf 954846692946640920) (lf 882802289893998640) (lf 548899)) (node (lf 90068884478223274941366282) (lf 1026915280154820652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062963875027697804) (lf 1130511268005314572) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007267) (lf 855758701897170952) (lf 2007267) (lf 2007267))) (node (node (lf 5167751181) (lf 1026932874287022156) (lf 999913472794493008) (lf 5167751181)) (node (lf 106114751783085) (lf 109964048269376) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544200348022960848916) (lf 138001460477984) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 14093884496544902529086) (lf 792710506137124876) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5704458261) (lf 136348771008632) (lf 5704458261) (lf 5704458261)) (node (lf 175926223028256) (lf 8486511192379956658252) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321375) (lf 134705745166440) (lf 15101321375) (lf 15101321375)) (node (lf 3309863) (lf 7674755343157132083220) (lf 3309863) (lf 3309863))) (node (node (lf 4228112407) (lf 954868679756480552) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964805) (lf 123153758896224) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755017) (lf 7010429355525432049672) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359067) (lf 90164651393056) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7158066364012550996100) (lf 116557561364520) (lf 107764488273988) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 105565599039546) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040730831) (lf 138001058529300) (lf 16040730831) (lf 16040730831)) (node (lf 2007253) (lf 8560199052099731406856) (lf 2007253) (lf 2007253))) (node (node (lf 1187979) (lf 14228217940) (lf 1187979) (lf 1187979)) (node (lf 170432221659158) (lf 8265123235300205346880) (lf 170432221659158) (lf 170432221659158)) (node (lf 66526963769429) (lf 1103489671851704356) (lf 66526963769429) (lf 66526963769429)) (node (lf 3514795) (lf 828744804740546580) (lf 3514795) (lf 3514795))) (node (node (lf 18143619768341) (lf 7527109335172172431384) (lf 18143619768341) (lf 18143619768341)) (node (lf 5033730115) (lf 1117004866230616140) (lf 5033730115) (lf 5033730115)) (node (lf 17181712592) (lf 134703328460868) (lf 17181712592) (lf 17181712592)) (node (lf 3506485) (lf 738672808166719510) (lf 3506485) (lf 3506485))) (node (node (lf 1335331) (lf 1008922871206674472) (lf 1335331) (lf 1335331)) (node (lf 57729796874249) (lf 136347898544234) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355080093896) (lf 74768938385416) (lf 136355080093896) (lf 136355080093896)) (node (lf 3424613) (lf 104459510726688) (lf 3424613) (lf 3424613)))) (node (node (node (lf 11074117765) (lf 11543863340) (lf 1071984267011932264) (lf 11074117765)) (node (lf 130303739076749) (lf 8412670162993851039802) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556937) (lf 134702523662358) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905775456441) (lf 7010429357724455305228) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1140957193) (lf 123154631311456) (lf 1140957193) (lf 1140957193)) (node (lf 9224227824150620029098) (lf 105561572851776) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398212635) (lf 1130517867088445482) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260687) (lf 765693303332274196) (lf 3260687) (lf 3260687))) (node (node (lf 84122707067016) (lf 981868290106933272) (lf 84122707067016) (lf 84122707067016)) (node (lf 55531042086981) (lf 126458065109076) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134568226422340206628) (lf 1103509465611436106) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3408193) (lf 12348293146) (lf 3408193) (lf 3408193))) (node (node (lf 3020234789) (lf 1117018059967332392) (lf 3020234789) (lf 3020234789)) (node (lf 99739700883462732043010058) (lf 1103478674856214536) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742797) (lf 936823494652723208) (lf 7315742797) (lf 7315742797)) (node (lf 3391859) (lf 792723699068698660) (lf 3391859) (lf 3391859)))) (node (node (node (lf 684626317392527492) (lf 954868679756480523) (lf 909834882774548548) (lf 684626317392527492)) (node (lf 909359) (lf 9150611983537613340730) (lf 909359) (lf 909359)) (node (lf 1745107) (lf 138001863180314) (lf 1745107) (lf 1745107)) (node (lf 893021) (lf 855760899175301132) (lf 893021) (lf 893021))) (node (node (lf 936845489248239752) (lf 15436177510) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 8523341883) (lf 126457259802696) (lf 8523341883) (lf 8523341883)) (node (lf 761947) (lf 138000521166896) (lf 761947) (lf 761947)) (node (lf 3391773) (lf 765693306419363860) (lf 3391773) (lf 3391773))) (node (node (lf 6241345557) (lf 1008900880973791272) (lf 6241345557) (lf 6241345557)) (node (lf 125907840311429) (lf 1035947768177016922) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449944167) (lf 6051162634893771505672) (lf 7449944167) (lf 7449944167)) (node (lf 3457357) (lf 12348604442) (lf 3457357) (lf 3457357))) (node (node (lf 385059) (lf 109962706092076) (lf 385059) (lf 385059)) (node (lf 59928820162629) (lf 1130525561388253192) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503516619794991923246) (lf 828759097586614280) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3506557) (lf 855785095679164458) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204357) (lf 1008889888475185176) (lf 909823887658270768) (lf 1204357)) (node (lf 102815948431523) (lf 11543593004) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 1130517865075179532) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 7453367386077380771848) (lf 2023651) (lf 2023651))) (node (node (lf 774698310208405636) (lf 13690830859) (lf 1044957166320730200) (lf 774698310208405636)) (node (lf 97318457409680) (lf 8412634137495366893632) (lf 97318457409680) (lf 97318457409680)) (node (lf 134154714497172) (lf 138002265882656) (lf 134154714497172) (lf 134154714497172)) (node (lf 17248821441) (lf 101164465717260) (lf 17248821441) (lf 17248821441))) (node (node (lf 117108257235077) (lf 1026904284635398168) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115691389105) (lf 1008918475173527628) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332689952801) (lf 138001460543550) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244331) (lf 8560226080294565445652) (lf 3244331) (lf 3244331))) (node (node (lf 14966579351) (lf 1035933474257109032) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874311) (lf 126459138850916) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500738601) (lf 666607517547266056) (lf 66527500738601) (lf 66527500738601)) (node (lf 3539291) (lf 101166478606368) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483101701) (lf 126453166161960) (lf 12348751942) (lf 2483101701)) (node (lf 97318390292621) (lf 8265042167208377647162) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071978771065200842) (lf 134700107235348) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 991351) (lf 8781587002582412951560) (lf 991351) (lf 991351))) (node (node (lf 1695889) (lf 116557561708628) (lf 1695889) (lf 1695889)) (node (lf 136352328261784) (lf 981890280339488832) (lf 136352328261784) (lf 136352328261784)) (node (lf 66526426865689) (lf 1103496268921569316) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211529) (lf 675621313871790100) (lf 3211529) (lf 3211529))) (node (node (lf 48930482233367) (lf 7822284261949826400280) (lf 48930482233367) (lf 48930482233367)) (node (lf 5570650179) (lf 9150566961834990714964) (lf 5570650179) (lf 5570650179)) (node (lf 6913024035) (lf 1130534361507938372) (lf 6913024035) (lf 6913024035)) (node (lf 3424567) (lf 909828289865531414) (lf 3424567) (lf 3424567))) (node (node (lf 811043) (lf 1117009263874179112) (lf 811043) (lf 811043)) (node (lf 114912455598217) (lf 1130480481410842632) (lf 114912455598217) (lf 114912455598217)) (node (lf 61030211084331) (lf 855758700152045576) (lf 61030211084331) (lf 61030211084331)) (node (lf 3309929) (lf 107758045659168) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13221798021) (lf 981886979388424203) (lf 936853181466984510) (lf 13221798021)) (node (lf 8707709976289488486540) (lf 8265123232001670463546) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229322191048) (lf 1130517865746268182) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1153058410315284664) (lf 7674512144379207122956) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214731785) (lf 1117015861950873696) (lf 2214731785) (lf 2214731785)) (node (lf 1126004372998078634) (lf 8043699260418551283784) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 104576584825608357357961290) (lf 134702523875376) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211543) (lf 882786895388737556) (lf 3211543) (lf 3211543))) (node (node (lf 101165338624136) (lf 8486529178191163850776) (lf 101165338624136) (lf 101165338624136)) (node (lf 125907571876035) (lf 116556689129556) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108474425541) (lf 1130525566220091472) (lf 128108474425541) (lf 128108474425541)) (node (lf 3178821) (lf 114354578259994) (lf 3178821) (lf 3178821))) (node (node (lf 88255274378863047984037892) (lf 136347495776296) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410282221763) (lf 1103486371437723656) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315497005) (lf 6493992579054663139336) (lf 7315497005) (lf 7315497005)) (node (lf 3408249) (lf 882806693040783396) (lf 3408249) (lf 3408249)))) (node (node (node (lf 900803498022609030) (lf 105562445267008) (lf 1044946171204288582) (lf 900803498022609030)) (node (lf 16040468655) (lf 1035930177333149754) (lf 16040468655) (lf 16040468655)) (node (lf 1794259) (lf 138002668584986) (lf 1794259) (lf 1794259)) (node (lf 2056381) (lf 76971719737356) (lf 2056381) (lf 2056381))) (node (node (lf 5570207763) (lf 126452293746699) (lf 5570207763) (lf 5570207763)) (node (lf 96114251527134608856825886) (lf 13422805064) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6241820749) (lf 134702926594110) (lf 6241820749) (lf 6241820749)) (node (lf 3522845) (lf 8560081965106489327636) (lf 3522845) (lf 3522845))) (node (node (lf 1279072873855795220) (lf 1116987273641295912) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 8412634141899923931268) (lf 1117012562409242714) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798663) (lf 7010393326728413020168) (lf 7986798663) (lf 7986798663)) (node (lf 3342673) (lf 127555697704986) (lf 3342673) (lf 3342673))) (node (node (lf 7046766629) (lf 9150503889449974857772) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114947084) (lf 1103463281961631756) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407076245678) (lf 7674638242969750470664) (lf 131407076245678) (lf 131407076245678)) (node (lf 3408255) (lf 855777393594843178) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 286725) (lf 94567060045835) (lf 882806693846089776) (lf 286725)) (node (lf 57727649128485) (lf 116559775957036) (lf 57727649128485) (lf 57727649128485)) (node (lf 112713566560397) (lf 1103472078054785036) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 936849886690279432) (lf 974947) (lf 974947))) (node (node (lf 614411) (lf 105562445430848) (lf 1071971067906097222) (lf 614411)) (node (lf 1450033) (lf 12483280954) (lf 1450033) (lf 1450033)) (node (lf 48933972369429) (lf 138000118136864) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007229) (lf 882782497342226444) (lf 2007229) (lf 2007229))) (node (node (lf 12013723795) (lf 9329164394) (lf 12013723795) (lf 12013723795)) (node (lf 105565935583390) (lf 9150539935839179931724) (lf 105565935583390) (lf 105565935583390)) (node (lf 69825364451407) (lf 16845832262) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326241) (lf 855765298966937620) (lf 3326241) (lf 3326241))) (node (node (lf 2214846491) (lf 1008908577555300392) (lf 2214846491) (lf 2214846491)) (node (lf 1468216364308684866) (lf 125359358771296) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 130857454854370) (lf 8559919828922833928200) (lf 130857454854370) (lf 130857454854370)) (node (lf 3490133) (lf 114354578571290) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597575) (lf 83571944439832) (lf 104465953243198) (lf 1597575)) (node (lf 837765199679471754) (lf 7527136375461634375738) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6375989323) (lf 137998641610772) (lf 6375989323) (lf 6375989323)) (node (lf 2056371) (lf 909801896486158344) (lf 2056371) (lf 2056371))) (node (node (lf 253969) (lf 981901276328181844) (lf 253969) (lf 253969)) (node (lf 102266595197074) (lf 8265096213702441074752) (lf 102266595197074) (lf 102266595197074)) (node (lf 16510599378) (lf 138004682096672) (lf 16510599378) (lf 16510599378)) (node (lf 3227907) (lf 76971720097804) (lf 3227907) (lf 3227907))) (node (node (lf 116558434312324) (lf 7379472332187444281368) (lf 116558434312324) (lf 116558434312324)) (node (lf 869299194305118384) (lf 1035940071595622476) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 12986944728738600452128) (lf 1130525565012131902) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244337) (lf 855766396733440022) (lf 3244337) (lf 3244337))) (node (node (lf 2214797329) (lf 13422362664) (lf 2214797329) (lf 2214797329)) (node (lf 48933703852101) (lf 15301853284) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108608659657) (lf 828744803935240200) (lf 128108608659657) (lf 128108608659657)) (node (lf 3408225) (lf 1044931877552914464) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630683653) (lf 136348502523944) (lf 1071967774337515594) (lf 4630683653)) (node (lf 103915460059277) (lf 8486421110491804434490) (lf 103915460059277) (lf 103915460059277)) (node (lf 101553310987325458780586000) (lf 1130534358286712852) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023655) (lf 5534689831825006821388) (lf 2023655) (lf 2023655))) (node (node (lf 1433735) (lf 119856096428122) (lf 1433735) (lf 1433735)) (node (lf 34638576050203) (lf 1026926275271098432) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691900407449987481672) (lf 1044925281758674980) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3178765) (lf 855765297221812244) (lf 3178765) (lf 3178765))) (node (node (lf 48930482233353) (lf 8486421091800106762264) (lf 48930482233353) (lf 48930482233353)) (node (lf 14161633475) (lf 9150593983432754987092) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 138003608223814) (lf 15504007331) (lf 15504007331)) (node (lf 3473723) (lf 882787996242837526) (lf 3473723) (lf 3473723))) (node (node (lf 12013887651) (lf 1117012562409111592) (lf 12013887651) (lf 12013887651)) (node (lf 127556839309448) (lf 134699301421064) (lf 127556839309448) (lf 127556839309448)) (node (lf 61030076604459) (lf 1044909887320178696) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539307) (lf 114355115524128) (lf 3539307) (lf 3539307)))) (node (node (node (lf 40134926082057) (lf 12482723851) (lf 1044939574134636606) (lf 40134926082057)) (node (lf 401455) (lf 8412724206189379584058) (lf 401455) (lf 401455)) (node (lf 1728595) (lf 1130534358420930582) (lf 1728595) (lf 1728595)) (node (lf 1007723) (lf 675616911664529420) (lf 1007723) (lf 1007723))) (node (node (lf 5436219409) (lf 15301640203) (lf 5436219409) (lf 5436219409)) (node (lf 1564735) (lf 116561655005256) (lf 1564735) (lf 1564735)) (node (lf 137453853434066) (lf 134701986136112) (lf 137453853434066) (lf 137453853434066)) (node (lf 3408153) (lf 6493992585651732906004) (lf 3408153) (lf 3408153))) (node (node (lf 6107389979) (lf 10201415704) (lf 6107389979) (lf 6107389979)) (node (lf 125907840344261) (lf 1008926170412744794) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041039229124) (lf 1130534363252768862) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227975) (lf 90165859352602) (lf 3227975) (lf 3227975))) (node (node (lf 1026915284114751620) (lf 8043618180232095678508) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981896882577490058) (lf 137997836664840) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1957999) (lf 7674584199774221926408) (lf 1957999) (lf 1957999)) (node (lf 3187075) (lf 8781505953182282924068) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548875) (lf 837753102903230488) (lf 855780690921766960) (lf 548875)) (node (lf 58827831894059) (lf 119858310889516) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886822541) (lf 1130500272888872972) (lf 130305886822541) (lf 130305886822541)) (node (lf 1666398940256026706) (lf 855758700689211400) (lf 1666398940256026706) (lf 1666398940256026706))) (node (node (lf 1155085) (lf 13422911560) (lf 999910174259609674) (lf 1155085)) (node (lf 11215841098488869093392) (lf 8265042170506912530496) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51132995510293) (lf 12349038624) (lf 51132995510293) (lf 51132995510293)) (node (lf 69826975227967) (lf 738667310608580620) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1677893651) (lf 1106046) (lf 1677893651) (lf 1677893651)) (node (lf 1581121) (lf 119860458373196) (lf 1581121) (lf 1581121)) (node (lf 15101321435) (lf 16443179096) (lf 15101321435) (lf 15101321435)) (node (lf 3211559) (lf 882786896731209748) (lf 3211559) (lf 3211559))) (node (node (lf 2080595991) (lf 102263037575208) (lf 2080595991) (lf 2080595991)) (node (lf 1468229558850871362) (lf 126458870415456) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 1908841) (lf 6051198663690790535176) (lf 1908841) (lf 1908841)) (node (lf 3227993) (lf 127550328864794) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1335443) (lf 109960491499560) (lf 1071961177267748926) (lf 1335443)) (node (lf 24741897609229) (lf 8412580091001303466042) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 1103478675661520916) (lf 7449862223) (lf 7449862223)) (node (lf 9224480056518695862450) (lf 1044909887320539144) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 647199) (lf 116557561544788) (lf 647199) (lf 647199)) (node (lf 20669825044) (lf 116561118134336) (lf 20669825044) (lf 20669825044)) (node (lf 16510599318) (lf 134702523777060) (lf 16510599318) (lf 16510599318)) (node (lf 3326211) (lf 675621310113693716) (lf 3326211) (lf 3326211))) (node (node (lf 10671562903) (lf 9150359763266782461976) (lf 10671562903) (lf 10671562903)) (node (lf 1153027620096901296) (lf 1117004865827848268) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15101313232) (lf 134703328313412) (lf 15101313232) (lf 15101313232)) (node (lf 3391797) (lf 82468069965846) (lf 3391797) (lf 3391797))) (node (node (lf 6510092321) (lf 13690830888) (lf 6510092321) (lf 6510092321)) (node (lf 57729259970569) (lf 15436071014) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355080093924) (lf 7674521149379438624776) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539297) (lf 114361557975072) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11074084997) (lf 1035922481624170540) (lf 1071971072872398928) (lf 11074084997)) (node (lf 103915728511117) (lf 918836587021303866) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858317001) (lf 1130493676490096662) (lf 114912858317001) (lf 114912858317001)) (node (lf 206716307161176) (lf 6272559594774731063308) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695919) (lf 1117012563684425818) (lf 1695919) (lf 1695919)) (node (lf 1414197357163397146) (lf 126456722931776) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1794139) (lf 1130511270018580522) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 81369766248468) (lf 3162383) (lf 3162383))) (node (node (lf 101715094462601) (lf 9150539907251877609496) (lf 101715094462601) (lf 101715094462601)) (node (lf 55530505183301) (lf 9150611997831264501844) (lf 55530505183301) (lf 55530505183301)) (node (lf 59930430971941) (lf 1130517869235929162) (lf 59930430971941) (lf 59930430971941)) (node (lf 3277119) (lf 1044917583902081046) (lf 3277119) (lf 3277119))) (node (node (lf 2751766563) (lf 15033172008) (lf 2751766563) (lf 2751766563)) (node (lf 58829979623499) (lf 1103472077786349576) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176132714901618730) (lf 101164196823048) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3342703) (lf 7010528450110397169700) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9740205152083657228297) (lf 102263037575179) (lf 107758045675588) (lf 9740205152083657228297)) (node (lf 4228243499) (lf 9150593969139103825978) (lf 4228243499) (lf 4228243499)) (node (lf 6107586627) (lf 138000520839194) (lf 6107586627) (lf 6107586627)) (node (lf 2056379) (lf 765688905285713932) (lf 2056379) (lf 2056379))) (node (node (lf 11879456905) (lf 126453166194790) (lf 11879456905) (lf 11879456905)) (node (lf 69823350956063) (lf 1008916276150272072) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321755) (lf 1103496269726875696) (lf 6510321755) (lf 6510321755)) (node (lf 3293467) (lf 7453223277486374420500) (lf 3293467) (lf 3293467))) (node (node (lf 2214813709) (lf 900814488306286632) (lf 2214813709) (lf 2214813709)) (node (lf 125907571875973) (lf 1026940568922259546) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074085041038983332) (lf 5534653800828964536328) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408201) (lf 96761721258010) (lf 3408201) (lf 3408201))) (node (node (lf 335907) (lf 9150449846254446313516) (lf 335907) (lf 335907)) (node (lf 44535388921869) (lf 1130517864806744072) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438324271) (lf 7010528434717234380808) (lf 69826438324271) (lf 69826438324271)) (node (lf 3416479) (lf 1044925280483475492) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 9518817198302440800260) (lf 954846693215076376) (lf 936845484885590064) (lf 9518817198302440800260)) (node (lf 90068884532267570048622602) (lf 125355869110316) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1062962225558880396) (lf 134699570216972) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007251) (lf 8560145008904202862600) (lf 2007251) (lf 2007251))) (node (node (lf 81000834017446539126980612) (lf 1035940073541779532) (lf 1044949469739286608) (lf 81000834017446539126980612)) (node (lf 106114751766673) (lf 9150485886046581620800) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544200349672429617172) (lf 138001863180320) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 14093884496544902398014) (lf 8560081960708442816524) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5704458261) (lf 774702701744554008) (lf 5704458261) (lf 5704458261)) (node (lf 175926222913568) (lf 1008918473831350348) (lf 175926222913568) (lf 175926222913568)) (node (lf 1008928926708908190) (lf 138004682702958) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326247) (lf 909808494495481876) (lf 3326247) (lf 3326247))) (node (node (lf 6375596055) (lf 981890277923356712) (lf 6375596055) (lf 6375596055)) (node (lf 57729259987013) (lf 136354475212896) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500754985) (lf 7231790284410349322248) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391835) (lf 936838887815544864) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1089541) (lf 119856096297000) (lf 1044942878038360132) (lf 1089541)) (node (lf 11068262641749675245580) (lf 9150449853951027707962) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972619) (lf 1130507970007253012) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 936823495189987336) (lf 2023543) (lf 2023543))) (node (node (lf 1187975) (lf 1117009264881107028) (lf 1187975) (lf 1187975)) (node (lf 136902151184537) (lf 8412697187890150195264) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332287332377) (lf 134701180829732) (lf 53332287332377) (lf 53332287332377)) (node (lf 3547567) (lf 7010438369321756573716) (lf 3547567) (lf 3547567))) (node (node (lf 13745439023113) (lf 7822257240352062128152) (lf 13745439023113) (lf 13745439023113)) (node (lf 5570601027) (lf 8265123246295321624660) (lf 5570601027) (lf 5570601027)) (node (lf 6913040483) (lf 138001863344196) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 828755799991205910) (lf 3522869) (lf 3522869))) (node (node (lf 303139) (lf 1026937269984591912) (lf 303139) (lf 303139)) (node (lf 57730333745161) (lf 16644030584) (lf 57730333745161) (lf 57730333745161)) (node (lf 136355080077512) (lf 738665108095582216) (lf 136355080077512) (lf 136355080077512)) (node (lf 3457381) (lf 1044939574134423584) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221601413) (lf 1116987274916986924) (lf 882809985267433534) (lf 13221601413)) (node (lf 6936768500368374268044) (lf 954865382698156090) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724066449) (lf 1130507970141470742) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303956185273) (lf 7231790286609372577804) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2214731789) (lf 15033491552) (lf 2214731789) (lf 2214731789)) (node (lf 1126004373065261234) (lf 136352327729216) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 52232909905947) (lf 138000118513706) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293455) (lf 792714901499150356) (lf 3293455) (lf 3293455))) (node (node (lf 101165338640532) (lf 8412724187497681911832) (lf 101165338640532) (lf 101165338640532)) (node (lf 97926090784102505085681668) (lf 9150621005030519259220) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13134550210374361710628) (lf 1130534361910591562) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3440961) (lf 104457765650458) (lf 3440961) (lf 3440961))) (node (node (lf 2751766533) (lf 125352782102568) (lf 2751766533) (lf 2751766533)) (node (lf 99740291179273090748661770) (lf 1130500272620437512) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742765) (lf 74772696530952) (lf 7315742765) (lf 7315742765)) (node (lf 3539315) (lf 792723700276658212) (lf 3539315) (lf 3539315)))) (node (node (node (lf 7379382255801213173892) (lf 981890277923356683) (lf 936856480538820676) (lf 7379382255801213173892)) (node (lf 7449600047) (lf 1026922978078392378) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 16442245146) (lf 14698586323) (lf 14698586323)) (node (lf 208915397443676) (lf 882782497342177292) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1204243) (lf 1117019160485757030) (lf 1204243) (lf 1204243)) (node (lf 69823216705567) (lf 13422641224) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321749) (lf 1130525564072607792) (lf 6510321749) (lf 6510321749)) (node (lf 3440925) (lf 7231916391796985692180) (lf 3440925) (lf 3440925))) (node (node (lf 2214764557) (lf 1035922479140667432) (lf 2214764557) (lf 2214764557)) (node (lf 125908377182341) (lf 126458467762266) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274567) (lf 6272523563778688778248) (lf 7047274567) (lf 7047274567)) (node (lf 3490125) (lf 111063023042586) (lf 3490125) (lf 3490125))) (node (node (lf 1324114368627277858) (lf 8412634126500250615852) (lf 1324114368627277858) (lf 1324114368627277858)) (node (lf 44535388872717) (lf 1103509461182251016) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503584176538181550126) (lf 7010555456314998652936) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3539325) (lf 909828291207708714) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1335429) (lf 1026904286984699928) (lf 936845485422542896) (lf 1335429)) (node (lf 6862972516324592599178) (lf 1116987273641803820) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 134699570364428) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 7674728314962298044424) (lf 2023635) (lf 2023635))) (node (node (lf 918813498284261508) (lf 13691347020) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105564995960976) (lf 112163071557696) (lf 105564995960976) (lf 105564995960976)) (node (lf 1098995421161226388) (lf 138002668584992) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303889002688) (lf 1044936278015803404) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 83572884127876) (lf 83569997578264) (lf 83572884127876) (lf 83572884127876)) (node (lf 141300197744825) (lf 1026932872340865100) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332555800609) (lf 1130514569895690302) (lf 53332555800609) (lf 53332555800609)) (node (lf 3309867) (lf 999880487445659668) (lf 3309867) (lf 3309867))) (node (node (lf 14966841503) (lf 105560230330408) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453641) (lf 15301689444) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731139051561) (lf 8559955857719852957704) (lf 57731139051561) (lf 57731139051561)) (node (lf 3162463) (lf 93464394285088) (lf 3162463) (lf 3162463)))) (node (node (node (lf 4630585349) (lf 9329000488) (lf 122058139484230) (lf 4630585349)) (node (lf 130304007577771) (lf 8486403096093294919738) (lf 130304007577771) (lf 130304007577771)) (node (lf 1712209) (lf 137998642118676) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 999873890375893000) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302667) (lf 1008926172627337306) (lf 1302667) (lf 1302667)) (node (lf 16644513944) (lf 1008911876761583680) (lf 16644513944) (lf 16644513944)) (node (lf 66526963769417) (lf 1130517866685792292) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 81366008152084) (lf 3227913) (lf 3227913))) (node (node (lf 48929945346057) (lf 105563317338136) (lf 48929945346057) (lf 48929945346057)) (node (lf 6644392003) (lf 981901275455766612) (lf 6644392003) (lf 6644392003)) (node (lf 15504023779) (lf 138002265882694) (lf 15504023779) (lf 15504023779)) (node (lf 3522871) (lf 936849887629803542) (lf 3522871) (lf 3522871))) (node (node (lf 6644129827) (lf 116556688949288) (lf 6644129827) (lf 6644129827)) (node (lf 128106595131529) (lf 1103463281693196296) (lf 128106595131529) (lf 128106595131529)) (node (lf 59930565173291) (lf 882780298318921736) (lf 59930565173291) (lf 59930565173291)) (node (lf 3391851) (lf 114354578571296) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1122439) (lf 981886982677020730) (lf 104459510792254) (lf 1122439)) (node (lf 8707709974640019669132) (lf 8486484160886587736122) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 941365585509941392) (lf 134700241453078) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1121531563521933496) (lf 666609716570521612) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3288473609) (lf 123153758814219) (lf 3288473609) (lf 3288473609)) (node (lf 12953559227) (lf 8265060189303468556360) (lf 12953559227) (lf 12953559227)) (node (lf 104576584825608357357961242) (lf 138001058758704) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227927) (lf 81368558338068) (lf 3227927) (lf 3227927))) (node (node (lf 3959676955) (lf 125354526933016) (lf 3959676955) (lf 3959676955)) (node (lf 117111747289283) (lf 136353669906516) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474425509) (lf 1130534362313244752) (lf 128108474425509) (lf 128108474425509)) (node (lf 3195205) (lf 5905842202) (lf 3195205) (lf 3195205))) (node (node (lf 125905692565667) (lf 8456585256) (lf 125905692565667) (lf 125905692565667)) (node (lf 981897982156300482) (lf 1130507969201946632) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 13429720636300764741676) (lf 828752500516749320) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3424633) (lf 936849888569327652) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1138699) (lf 12885426187) (lf 1071967769371164742) (lf 1138699)) (node (lf 12819226795) (lf 12483117114) (lf 12819226795) (lf 12819226795)) (node (lf 1728707) (lf 16845045786) (lf 1728707) (lf 1728707)) (node (lf 2105589) (lf 738667307118886924) (lf 2105589) (lf 2105589))) (node (node (lf 1812127763) (lf 126453166358630) (lf 1812127763) (lf 1812127763)) (node (lf 106115691405487) (lf 8412670172889455689804) (lf 106115691405487) (lf 106115691405487)) (node (lf 761941) (lf 138001461477438) (lf 761941) (lf 761941)) (node (lf 3178785) (lf 855785094202769428) (lf 3178785) (lf 3178785))) (node (node (lf 1279072873855795212) (lf 864793387331960872) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 8412670170696942895236) (lf 119855224012890) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407277777123) (lf 7231754255613330292744) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342675) (lf 104458302767130) (lf 3342675) (lf 3342675))) (node (node (lf 3288670217) (lf 8043735273822407524396) (lf 3288670217) (lf 3288670217)) (node (lf 100344827939109294114897932) (lf 1130484879725854732) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040706222) (lf 792708307113869320) (lf 16040706222) (lf 16040706222)) (node (lf 3441023) (lf 8781505956480817807402) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 548869) (lf 1105931) (lf 936849889374634032) (lf 548869)) (node (lf 57727649128457) (lf 9150539918246993887276) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323589) (lf 1130493675819008012) (lf 130306155323589) (lf 130306155323589)) (node (lf 974931) (lf 101164197281800) (lf 974931) (lf 974931))) (node (node (lf 1155211) (lf 1035937874518523976) (lf 122052099637318) (lf 1155211)) (node (lf 35737416605737) (lf 1116994970625966138) (lf 35737416605737) (lf 35737416605737)) (node (lf 51132995625029) (lf 134701985955872) (lf 51132995625029) (lf 51132995625029)) (node (lf 1941693) (lf 76970511826956) (lf 1941693) (lf 1941693))) (node (node (lf 14161207443) (lf 16644104312) (lf 14161207443) (lf 14161207443)) (node (lf 864796144299262110) (lf 8265123241897275113548) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 12913153249393756454942) (lf 138002266783818) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195173) (lf 882786895523250196) (lf 3195173) (lf 3195173))) (node (node (lf 2214846487) (lf 1035930175722176552) (lf 2214846487) (lf 2214846487)) (node (lf 12027736546106405347394) (lf 9150612004428334268512) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 135255501365474) (lf 5534689829625983565832) (lf 135255501365474) (lf 135255501365474)) (node (lf 3539285) (lf 5906153498) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1204363) (lf 102263909990440) (lf 909831590682116158) (lf 1204363)) (node (lf 1417261) (lf 7822284280641524072506) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 137998641659924) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 936823494653034504) (lf 1859795) (lf 1859795))) (node (node (lf 647185) (lf 1008922873824018516) (lf 647185) (lf 647185)) (node (lf 2523172) (lf 8412670166292385923136) (lf 2523172) (lf 2523172)) (node (lf 14899888278) (lf 1130496975964553252) (lf 14899888278) (lf 14899888278)) (node (lf 3252619) (lf 999876089399148556) (lf 3252619) (lf 3252619))) (node (node (lf 1237015) (lf 7822194189957278826520) (lf 1237015) (lf 1237015)) (node (lf 1153027620231151800) (lf 126457528238156) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 12986944727638820388896) (lf 1103509464806129726) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3260721) (lf 82468069916694) (lf 3260721) (lf 3260721))) (node (node (lf 4362346521) (lf 954875276826345512) (lf 4362346521) (lf 4362346521)) (node (lf 44535120437257) (lf 1117018060370149476) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915977) (lf 7010438362724686807048) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440993) (lf 104465953177632) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630814725) (lf 136348770959400) (lf 114361558040656) (lf 4630814725)) (node (lf 103915728511141) (lf 918836585679126586) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396576851988690042896) (lf 137998775828502) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2039929) (lf 666609712409772044) (lf 2039929) (lf 2039929))) (node (node (lf 1695879) (lf 14630838362) (lf 1695879) (lf 1695879)) (node (lf 1414197357364863018) (lf 125357211287616) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 12691792317210304249880) (lf 1130534359360454692) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3195149) (lf 882786895388688404) (lf 3195149) (lf 3195149))) (node (node (lf 10330573015638421438472) (lf 8043735262827291246616) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1017928978064244931) (lf 1008922873220038740) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1035953273856082082) (lf 134705744511046) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3506491) (lf 82469278236694) (lf 3506491) (lf 3506491))) (node (node (lf 15235113123) (lf 119855223881768) (lf 15235113123) (lf 15235113123)) (node (lf 127557309112456) (lf 137997836304392) (lf 127557309112456) (lf 127557309112456)) (node (lf 109412288176133265261609034) (lf 1071931485487054856) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3195245) (lf 1044949469739221024) (lf 3195245) (lf 3195245)))) (node (node (node (lf 9740061028098951421956) (lf 12483387450) (lf 1071961172301512766) (lf 9740061028098951421956)) (node (lf 4228259887) (lf 8486511182484352008250) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 16844587034) (lf 6107603027) (lf 6107603027)) (node (lf 1007707) (lf 675616914617319436) (lf 1007707) (lf 1007707))) (node (node (lf 9731940489) (lf 15301959780) (lf 9731940489) (lf 9731940489)) (node (lf 4362592315) (lf 9150539933640156676168) (lf 4362592315) (lf 4362592315)) (node (lf 137453853434058) (lf 138000521019440) (lf 137453853434058) (lf 137453853434058)) (node (lf 3195163) (lf 7010501419716539875348) (lf 3195163) (lf 3195163))) (node (node (lf 50031738740763) (lf 83571340296216) (lf 50031738740763) (lf 50031738740763)) (node (lf 112713432342661) (lf 123159932829786) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074085041039229092) (lf 1103512766159634536) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260743) (lf 792726996127137818) (lf 3260743) (lf 3260743))) (node (node (lf 125355399856260) (lf 837764095804915756) (lf 125355399856260) (lf 125355399856260)) (node (lf 981897982089117834) (lf 1103492968507588616) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826438324327) (lf 738665111585325064) (lf 69826438324327) (lf 69826438324327)) (node (lf 3219847) (lf 90165859631140) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286739) (lf 900803497418096664) (lf 8560145030894435418160) (lf 286739)) (node (lf 58827831861283) (lf 8412724198492798189612) (lf 58827831861283) (lf 58827831861283)) (node (lf 1062963875027697860) (lf 138001058463756) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023669) (lf 7453340364479616499720) (lf 2023669) (lf 2023669))) (node (node (lf 3020038157) (lf 1117002667811340360) (lf 8781650089261079969866) (lf 3020038157)) (node (lf 11215908654132681342992) (lf 8412616123096857378880) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544200349672429731908) (lf 16845832224) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 69826438225983) (lf 828755799320117260) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 172051) (lf 1138814) (lf 172051) (lf 172051)) (node (lf 35738356162593) (lf 9150566957436944203852) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025195727) (lf 12349038680) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227943) (lf 936830091722801172) (lf 3227943) (lf 3227943))) (node (node (lf 4228112411) (lf 900825483422728232) (lf 4228112411) (lf 4228112411)) (node (lf 1646665) (lf 1035951068054077536) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 6493920521460625080328) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277145) (lf 1071984262045827098) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597587) (lf 112159246352424) (lf 107764488126532) (lf 1597587)) (node (lf 59926403964941) (lf 8486367067296275890234) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027448523) (lf 134702523645972) (lf 14027448523) (lf 14027448523)) (node (lf 2040053) (lf 1071931485487415304) (lf 2040053) (lf 2040053))) (node (node (lf 647215) (lf 14228185172) (lf 647215) (lf 647215)) (node (lf 516119) (lf 9150539929242110165056) (lf 516119) (lf 516119)) (node (lf 135254830104726) (lf 138001058660388) (lf 135254830104726) (lf 135254830104726)) (node (lf 3350935) (lf 6051207677487115059220) (lf 3350935) (lf 3350935))) (node (node (lf 711652314142883974) (lf 7084387477402337886232) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1597507) (lf 136353133035596) (lf 1597507) (lf 1597507)) (node (lf 17181712606) (lf 138001863196740) (lf 17181712606) (lf 17181712606)) (node (lf 3424565) (lf 82469277925398) (lf 3424565) (lf 3424565))) (node (node (lf 53330676293657) (lf 1117004865827602472) (lf 53330676293657) (lf 53330676293657)) (node (lf 57730333810761) (lf 16643981418) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108541542600) (lf 675614716802023432) (lf 128108541542600) (lf 128108541542600)) (node (lf 3375461) (lf 12348751904) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221568645) (lf 11543830572) (lf 127555697705048) (lf 13221568645)) (node (lf 130304007577741) (lf 8043735281518988918842) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085573325) (lf 1130496975025029142) (lf 123709085573325) (lf 123709085573325)) (node (lf 206716307046488) (lf 6493920523659648335884) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 7600842271574581133446) (lf 119855223881739) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105016045559979) (lf 1035933475868033088) (lf 105016045559979) (lf 105016045559979)) (node (lf 52233044189267) (lf 138000118366250) (lf 52233044189267) (lf 52233044189267)) (node (lf 3211535) (lf 1071938082556821524) (lf 3211535) (lf 3211535))) (node (node (lf 101715094446217) (lf 954846692342661144) (lf 101715094446217) (lf 101715094446217)) (node (lf 55531042054213) (lf 1026937271729553492) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139018789) (lf 138002265997386) (lf 57731139018789) (lf 57731139018789)) (node (lf 3350935) (lf 90162369658906) (lf 3350935) (lf 3350935))) (node (node (lf 3020202019) (lf 123153758814248) (lf 3020202019) (lf 3020202019)) (node (lf 58829979639883) (lf 1130493675550572552) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941613) (lf 882780298318970888) (lf 1941613) (lf 1941613)) (node (lf 3482023) (lf 828759099465662500) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110511187370117) (lf 102263910547514) (lf 1044942872669372484) (lf 110511187370117)) (node (lf 7449468971) (lf 1008908579568877626) (lf 7449468971) (lf 7449468971)) (node (lf 6107586579) (lf 16845832218) (lf 6107586579) (lf 6107586579)) (node (lf 1007725) (lf 792710503452590092) (lf 1007725) (lf 1007725))) (node (node (lf 14026940553) (lf 15436144742) (lf 14026940553) (lf 14026940553)) (node (lf 4228341807) (lf 125357748158536) (lf 4228341807) (lf 4228341807)) (node (lf 6241869909) (lf 1130517867491098672) (lf 6241869909) (lf 6241869909)) (node (lf 3326235) (lf 7674584206371291693076) (lf 3326235) (lf 3326235))) (node (node (lf 6241394715) (lf 954857684640038952) (lf 6241394715) (lf 6241394715)) (node (lf 125908377247941) (lf 125358956118106) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 630578716367486984) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 96762929217562) (lf 3195211) (lf 3195211))) (node (node (lf 385065) (lf 864785694911365164) (lf 385065) (lf 385065)) (node (lf 42336231399437) (lf 134699301928968) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438291535) (lf 765686708141637640) (lf 69826438291535) (lf 69826438291535)) (node (lf 3441021) (lf 8781695104366632828964) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1106053) (lf 981868290710913048) (lf 96762929397808) (lf 1106053)) (node (lf 90068884532267569981440010) (lf 9150611975841031946284) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062963875027648652) (lf 137998105100300) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007219) (lf 8781505937789120135176) (lf 2007219) (lf 2007219))) (node (node (lf 112711552868493) (lf 112159515033676) (lf 1071971067906162768) (lf 112711552868493)) (node (lf 864788446912544912) (lf 7822338327135587500096) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 117112149942421) (lf 16442245152) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018081) (lf 855785093665898508) (lf 17249018081) (lf 17249018081))) (node (node (lf 696341) (lf 864774695634141208) (lf 696341) (lf 696341)) (node (lf 106115691421881) (lf 123158993305676) (lf 106115691421881) (lf 106115691421881)) (node (lf 1843297) (lf 1130511271360757822) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 936830092259754004) (lf 3162411) (lf 3162411))) (node (node (lf 6375858207) (lf 1008911876090232872) (lf 6375858207) (lf 6375858207)) (node (lf 40136939708425) (lf 15033417824) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273269289) (lf 666607516339306504) (lf 57731273269289) (lf 57731273269289)) (node (lf 3440987) (lf 90165859352608) (lf 3440987) (lf 3440987)))) (node (node (node (lf 872488965) (lf 123154362794024) (lf 1071964475802632260) (lf 872488965)) (node (lf 11068532857727317475340) (lf 864793391492759610) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040714443) (lf 1130514567077117972) (lf 16040714443) (lf 16040714443)) (node (lf 8523817079) (lf 8191291192222633558024) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302673) (lf 1117009265149542484) (lf 1302673) (lf 1302673)) (node (lf 12886417560) (lf 119859653066816) (lf 12886417560) (lf 12886417560)) (node (lf 66526426865737) (lf 137999715713060) (lf 66526426865737) (lf 66526426865737)) (node (lf 3383707) (lf 675621312663830548) (lf 3383707) (lf 3383707))) (node (node (lf 48929945346069) (lf 102264782405656) (lf 48929945346069) (lf 48929945346069)) (node (lf 5033746499) (lf 8412697198885266473044) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 1130525565414785092) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 792716002487304214) (lf 3359031) (lf 3359031))) (node (node (lf 2885984291) (lf 116555346772008) (lf 2885984291) (lf 2885984291)) (node (lf 99135754527527676485877828) (lf 134705744666728) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 61030211084387) (lf 792708304429334536) (lf 61030211084387) (lf 61030211084387)) (node (lf 3506533) (lf 107756837699616) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074183301) (lf 864793392365174842) (lf 7674728344649111994430) (lf 11074183301)) (node (lf 8707709976289488486564) (lf 116560715481146) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085556881) (lf 137998776188950) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153058410315284712) (lf 666609715362562060) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3288473613) (lf 15033171979) (lf 3288473613) (lf 3288473613)) (node (lf 1126004373065261226) (lf 12885934144) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 52232909840411) (lf 1130525563669954602) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 101165002129428) (lf 3326223) (lf 3326223))) (node (node (lf 828746454143238280) (lf 123155503644696) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97926681079912863791333380) (lf 1035944470984310868) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134568224772871192612) (lf 134704133767248) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3522881) (lf 107756703186970) (lf 3522881) (lf 3522881))) (node (node (lf 6778331173) (lf 15435874344) (lf 6778331173) (lf 6778331173)) (node (lf 99740291233317385855918090) (lf 134702523547656) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315693645) (lf 1044909887320227848) (lf 7315693645) (lf 7315693645)) (node (lf 3252619) (lf 8560081973902582349860) (lf 3252619) (lf 3252619)))) (node (node (node (lf 900799099506311300) (lf 981890281211904064) (lf 999906875724726340) (lf 900799099506311300)) (node (lf 11879702699) (lf 1035930175990972474) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 16844898330) (lf 14295916739) (lf 14295916739)) (node (lf 2105595) (lf 76970511777804) (lf 2105595) (lf 2105595))) (node (node (lf 1543675923) (lf 1117019160754192486) (lf 1543675923) (lf 1543675923)) (node (lf 8523341871) (lf 109959619362888) (lf 8523341871) (lf 8523341871)) (node (lf 6510321741) (lf 1103509463866605616) (lf 6510321741) (lf 6510321741)) (node (lf 3473693) (lf 7674638249566820237332) (lf 3473693) (lf 3473693))) (node (node (lf 6241394709) (lf 94565113888808) (lf 6241394709) (lf 6241394709)) (node (lf 8412670172896167502018) (lf 1035947769519194202) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927779) (lf 6493884492663606050824) (lf 7449927779) (lf 7449927779)) (node (lf 3178833) (lf 114361557975066) (lf 3178833) (lf 3178833))) (node (node (lf 3288670245) (lf 918828889097732140) (lf 3288670245) (lf 3288670245)) (node (lf 59928820162573) (lf 1130531058946473992) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040902862) (lf 7231916385199915925512) (lf 16040902862) (lf 16040902862)) (node (lf 3359103) (lf 936849888971980842) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597573) (lf 1035911486239457304) (lf 999895880608448560) (lf 1597573)) (node (lf 783720904639398026) (lf 136350985551916) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 1130525561656688652) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 882780299661443080) (lf 2023603) (lf 2023603))) (node (node (lf 7527046280383705464964) (lf 1117004866834595916) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105564995944592) (lf 9150503900445091135552) (lf 105564995944592) (lf 105564995944592)) (node (lf 134154714382484) (lf 16845045792) (lf 134154714382484) (lf 134154714382484)) (node (lf 3162371) (lf 855760900920426508) (lf 3162371) (lf 3162371))) (node (node (lf 116558434312338) (lf 10200875032) (lf 116558434312338) (lf 116558434312338)) (node (lf 141300197744817) (lf 125358016593996) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332287299617) (lf 1130517868430622782) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457325) (lf 8781695095570539806740) (lf 3457325) (lf 3457325))) (node (node (lf 122058542669974) (lf 12885426216) (lf 122058542669974) (lf 122058542669974)) (node (lf 57730333745223) (lf 1117018059967381604) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500509225) (lf 675614712641273864) (lf 66527500509225) (lf 66527500509225)) (node (lf 3277151) (lf 96761721258016) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483134469) (lf 1105960) (lf 127555697705030) (lf 2483134469)) (node (lf 103915460059301) (lf 109963645616186) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750412361) (lf 1130525562193559572) (lf 53331750412361) (lf 53331750412361)) (node (lf 1040503) (lf 1044909887320686600) (lf 1040503) (lf 1040503))) (node (node (lf 1433739) (lf 1026940568519524363) (lf 1433739) (lf 1433739)) (node (lf 136352328261784) (lf 123158187999296) (lf 136352328261784) (lf 136352328261784)) (node (lf 53332287234073) (lf 134701180977188) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260681) (lf 738671705165348884) (lf 3260681) (lf 3260681))) (node (node (lf 18143619751945) (lf 864774699795087384) (lf 18143619751945) (lf 18143619751945)) (node (lf 13624713411) (lf 8412724220483030745172) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 138002668585030) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 101165136805910) (lf 3359035) (lf 3359035))) (node (node (lf 11476967587) (lf 1035947767908483112) (lf 11476967587) (lf 11476967587)) (node (lf 128107132035209) (lf 1130484879457419272) (lf 128107132035209) (lf 128107132035209)) (node (lf 59930564976683) (lf 74771488522248) (lf 59930564976683) (lf 59930564976683)) (node (lf 3441003) (lf 5906153504) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1237127) (lf 1008908580441292858) (lf 909831584239665214) (lf 1237127)) (node (lf 8707709976289488437388) (lf 981886980462428218) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229322190992) (lf 1130525562327777302) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1153058410180968632) (lf 8191020978444014092300) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5435957257) (lf 1035953267681312868) (lf 5435957257) (lf 5435957257)) (node (lf 12685107373) (lf 112163608428616) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357895706) (lf 1130507971886301232) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3277079) (lf 936830091722489876) (lf 3277079) (lf 3277079))) (node (node (lf 6107160603) (lf 9150611964845915668504) (lf 6107160603) (lf 6107160603)) (node (lf 125907840311491) (lf 14228111444) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307766132933) (lf 134705073340504) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227973) (lf 765702099425329178) (lf 3227973) (lf 3227973))) (node (node (lf 125905692565637) (lf 16643981352) (lf 125905692565637) (lf 125905692565637)) (node (lf 8043708269824413548682) (lf 1103489669972656136) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676941) (lf 7010501413119470108680) (lf 15906676941) (lf 15906676941)) (node (lf 3449251) (lf 101166076330020) (lf 3449251) (lf 3449251)))) (node (node (node (lf 106507) (lf 12886040640) (lf 114355115524166) (lf 106507)) (node (lf 16040452267) (lf 1116994970223198266) (lf 16040452267) (lf 16040452267)) (node (lf 1728659) (lf 138003608223770) (lf 1728659) (lf 1728659)) (node (lf 2105581) (lf 765688905285763084) (lf 2105581) (lf 2105581))) (node (node (lf 10134659219) (lf 868363) (lf 10134659219) (lf 10134659219)) (node (lf 106115691405471) (lf 8486457149184428113996) (lf 106115691405471) (lf 106115691405471)) (node (lf 761933) (lf 134703329247300) (lf 761933) (lf 761933)) (node (lf 3244321) (lf 101165002440724) (lf 3244321) (lf 3244321))) (node (node (lf 1279072873453092876) (lf 900822184887795752) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 8412670172895966150788) (lf 136354072559706) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726957799) (lf 630578719320277000) (lf 135805726957799) (lf 135805726957799)) (node (lf 3375445) (lf 104459510726682) (lf 3375445) (lf 3375445))) (node (node (lf 7046832169) (lf 8265096202707324796972) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082885) (lf 1130485979237498892) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407076245678) (lf 8560081958509419560968) (lf 131407076245678) (lf 131407076245678)) (node (lf 3539327) (lf 882798990151155754) (lf 3539327) (lf 3539327)))))))
set_option maxRecDepth 524288 in
private def p32423 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a528c0d14d22811ade35b87f70e5d1ebe2a9860d23021eba8efc70d23bb1f9c38c51db8d9a1f9436251d9810e012404d51d7806e1aac03581f50d72004c3508761070d45ee217917aa353109c2158d3c8d5f1dac05886af0dad1aae38587130d421aac35c87692351475636880b0a34b4694134866d0cd6469c6358ccf17a210ac5ba8a7902ce1a9e05886cd0da21a8435386b90eca46a68d4806aa3a702c41c386d123a31f5c3b251cf8e261e843b451cd8e520a328e5c2690cda2ea453c820b051a1c84350870b239306e40fa51c799ce47162bc91c2a2f7021c335917aa3870cdc1c651c18af20e1a8dfc42b19cd46f602690daa377039421091aaa3731b1c391c7e70e4546de045842f019d46d60b68c0ca36705b464251b18cf619dc336832d060546be3eb86dca35b2b5c56885e7159946ae05886d5051e1ca63558728a353001c1c351a78102020c63551a581ca03745f651a38fca1b628cbc06722cf02c48b386b88dd71f2c375516d8cda082c4c685e7130d3456336831b060507ae8b68cc7232e455c311861903d607e45fc8d1500ba01240398971829a12aa0f5c1eb12e145fe13e830a92e325c467c866d22fe0c0a4b8d16d12e2089c33d8679050a095c6408081234646840708ca4a34719b413e9197010e0894011915708324584067819d1ac94686132866d22d60c34181516d994a465c4b8824919f246845fc80dd048233640dc91a31902014c8ab8087013a098c04182270cda45b4181830d051645943908d5d0d421024201869f0e2e34ec6aa8211007a0ccc0b08014a343465c640805322ae46828d1cc81232e25c41248cf900a6455c0fe8bf92343345402e8073029e32940b58c44a33f1a8436c8128a33b1f94385519b80ba01ca8ccc7e70dcd465e6118ca502da32028cac67b0cf219b412d825f011209f48c8519384be46460df8224a31f1f943b051878fce1b3a4b8c9711a29461605891670df9458e8b1816d010e308a4b8c66d230a25c467c831b060e02dc14b4971a2fa33644b88229198e08ac6119185194a461c5fc80e122da098c0419189033a06646b28c651902458409c918d81fa462e05886d10d4e1b7409451898cda0c2a8c3c053010e039c04d518592e245f466c80b9017e09e467c82290456331c611918380a6026a8aec14f00e545663f286b892e34564336830b12e2457413c8cf903ee078c66351818ff21f428bfc31b1a2945f6336916f811245ba8bdc40307c545e63558712a2ef067425751758ff645ce3f687bc92e319b44b5866b12e2059464051718e2602c435586d4a2df09f411041eba2da32920f1c1e3003a07aa8b6c185190145768af915ca2d70a2c8b4c0b10e42459e3f286cca2cb039414587210d421b34058841d1a95458e0b5816d188a308c028809aa2c310a46a5515f8cda030c062830aa2bb455c8ad827919f225e40fe8bf91a2a454c039814d0609456e336830b22b306740cc84ad8c4612b28abc66d22ab02dc05c830a80f3017403c51538cf21884308804d009e15aa8a8c01f006207828a7c04f218945363fb86b70fd31fa433a50a78c6e429a182c6230c3212aa181c30501920c0a39ec63306c6126235ac6b50e79452e164873f0d6e1cac3ec82a703f6192a894d1290e7d4526319865aa28f18bc2d38656a28b1244359c7850c9a1acc3f0514382ca05ea8a0c6370e5d44fe3ed872d8fda1cb2897c6750a4a44bc3f5513d838600ca89dc6b70ea144e631f8694a26f06bc18951358d6e1d44189513386260acc3a887378ff21cda898c781225f1fb43d2512d835a0c4a397c6630d291ac639783130d621d52895c7f722531fe43955127855243c633a90f10e5d449637a87838fbe1e0a3c9c7930ff21bc2891c7990f561d1a890c7f90f25447e358873b0565447637a911b8fbe1cba88cc02d005e151a88bc1c704fe087a88ac27d0439444e29084638fba1f7c3d3445b88b602ec23151118c621262887c01b005e0de2886c1c1037e43fa885c2d521fe02240df827d043d44260df823f0439441e02e80ed00e54416080811ca20703fc08e4afd934e2c142cd8afca1f343e471a839b1c51197e34b865ea1f343e471c839f1c4d4406146870b0fca1c8216cc66d05be0b6287fc66d05b143f605b80bb0a291976321865ca1f70b8434450f9875e0e6471650f78f961b7a87ac55921e719d43d990f18fbe1fba0e1c1c1038618b2877c08b17e610d41f350ed8c86195a875d0eb0bc6155c29b8a1aa1d7178c50a50e9943e439e16f8a82a1cb10e406750e38c36189c25450e18d32197a86fc6410cb9437628185248f3b1f943ce49ed93da0b7c51a50db80ba0efc03b50d98c5e197a86bc43108c143563368a80a1a701740768076a1a301741de8076a19f09ec2ff44ad8c3212a2253c4ad0c3a129a866c6770a65432e2948688a19310c423080b70a29431e5f484d717e54306045833f2181431602e80ef077601da861c05d01de0eec03a50c187fe10bc1ef50bf8cea0c443f587ed0ea542f63f786b10e5e0a9a85dc63b0982193285cc4f10cce0f342e990b789b619d43c990b58ff21fa2859c64b0aa642c63ed87b18fda1ec2857c6230c2a42b62f18688a15713b426e50a988a2116406750a78c961a4c852c7d921471fe43fb50a18c76193223cc47708f200ca84fc5d513b1427633482e7058d) (ReplayFast.packedGroup 6 0x7be335866d15760bcc51441eda4d230d40ce813901b6060c06580bd0cd6303c36c86ff0e021f5c3e586a50d7a1b7436986df00ce07f40f781ed18da33d404080fd01620054212832f24911b7e09c8183000604a236ccc0f033a04e406d81830362467c36c86df0fca1f2c35c87210da6488c0338035006e00f49368cf50a36498a936c2650521498e05b80bd181a338c9318ceea447067406d818303fa07bc6368cf50102146c0588cef237e482c67c519f8306036c09c81b1033a467c9118c7ea33f060c68ac0fd0251303e09c80db0306345463780fd181e32bc8cf926a981f303c637526b83f200ec0334c35a4d230d2933c0cb24cb03242fe4d178d421c9261ac2af18e2020406d8127030602dc05e8c3524ca347c9338035006e00ec01e8c111962345c04d809d184a089c202924d1a3a07f4132841b22d549a609c80db024e060c05b80bd0cda0c3418182af18e2020461a92651a3e499c01a8037007600f46088cb11a2e02746128405249a34740fe82650836459c036526798e203f409c80db0306499a932cc3518e203f409c80db03064994933c069233f467c35c5265816e02f401a8037007a30449318d16a42f032405e866d036606e490b4c35a4ca347c61a8d170756348a932c3b11a4530d663880b7017a05ac0b68c3518220144931c409013949862b78600a4bf336491b8cc6a4bb09b41318cdea4b709d466c5259861e0a4292bc397070d495628d8448a4a710b48b05251816e032414e524f884a02c2926ccdf055e31428c8d1af0dd1435686a8a30a30f005405891870d451c763d0871c995719b46558cc901124642925d24b190148de0df9236a4970b1466c524987ce33aa3afc7d70ebd491e0df825aa48b03fc8fc476b8e9e1daa921c31b05394906043866d0476088291fc27b0bf9476e8ed80b0a47b014c12081bf03c148ee36780b0a47333241628cde981f05b46128c0ea46f19b40448239044548d635086c8a4670b14108523184f20c1a917c083042148b61438ad0a4570ba4188522984ee089290fc7fb0e831fb43a05183a35e1bfa612c08701d209248c149678fba1d5239fc96724361cfc1798c250c22188c90f52278c96489633a87db0fda1faa90fc49b022e2d6a8aec6190c4612924b3c73f05ca435490c896722ba311c157873e92cf486c39f90d524320b9433d8677243e311c4b39225178e0174025807301da0ca2912c13d18f9259e1798966a43f1cfc02f80ff025e0324065819b18fe487c91285fd19014896633868f1726488e28c8c7ca43f19dc297515d8cf619dc0a58326a29709ec90451458bfa319252ac467097613bc8a2446388c6148a39fc73f18e1218e0fb8cb08e7f19b439f89d910c6452c33686110c46309408b849b14a9452e6378d1518da452c0fb8c68a2973454636915700ae07f48ae8bc6a27718dc3254ad38a6614523cac7ed0f291cfe39f913b0cc22b4c39c513b8c7e19841598127243e44e43fd8ad38fda1d04906473f93b2198439f8bb30c76452a39fd13b15a61984164873f0ff21cac63786110c460ad44b382a90216045424d8b5aa2772ec433082c90e7e1fe439589d9227607dc15352218c76192c0ff8310a43f18643118501095144d689a873e8fbb1f7c3ee521d8daa02c23c0c7ed0f01485e1128ccaa1ab0c3490b82eb21a948663369218a43719b453e52199462485e17382f315a544ee906831122761cfa90ad1c9242715bc2fb52119a3a109c695520f8366088a85ed0bd0ce9483617982c8a4170a04904c4330bf91fde3fc87f7228146c663585c518f1431e8638bc69417282c14291b0a40f10cc067520594320c2a901c66d03320c2a900c0e723b147fe14085fc984f309c8ff8bfd02d630028ffc17502da3092613cc2718ce05c46014a0b94160a048ad51f980be06640974a19819617f2505ca0b03d6188430c8a210bce162c50c4a0ba3f219ac3368a0b12ee279c0fb81670cda279c172866123e947f6642818518d547ee10991e58162461c38c47178fca1c5a61bcc3723ca30228fcc61903d617a431184aaa343039c03951598856108420c91ef2351329e044827d0cda088411391a0987f1f5c3874c3d83ee07f45e74c37846208ac65345e98cda017c0cc830322ae0c2c18680bf019a09f42f480e101ae47b460180491857053403945e9a34e017c2f48c6b190a30dc09780ff02d630aa61bcc6b026205340a58bd1185630f48f1891d8dfe1a863eb86bc8bd31a84633891d026205340a58bc70bd230948ac91e2923b017c335812f003600bc07f807307ce30945e38c7903fa04fc2e2891c8d43017c336866b187e04bc00d802f01fe01cc1f385e90d421ae48ff91f9177e47f461b51f9a3f647e28ffc66d0cd62f2c64d91fd83fa17144c48165138147ee09f814117e147e68f1816b179530fe098814d029617a435086b90dfa30f45e591e3184d30f633581b102d6145c61e85150a3230fa2f4c2690d9a1c2c058842b17ca07f48e485e90bde27728f1c1fd23c547de07280b0a3eb0a9c89482c8a3e71fe439f4d498ae615e46a451f181960c2a8f7c66b01160f8c60b84031a7d47b607080dd179547ae15391e9a27e192a8f3c573175147961148c06a3c700e403351e18af234f28dcd1b901291b1e3f386c6a2d345a4146514d8af231da85ac60d0cea42d43e84695a29a)) (q (ReplayFast.packedGroup 6 0x49d421c818f010202c436887d70eca1c3c95d8ccf2582498613f9260a58319b46678ce7011209fc11281fd036607d295dc43924f20cdc1c683850ade0e84300827f19a949e6668927d24f149d621c923e9a6f49d4040818f1a6d49d606980df24e934de6b2826f1a6e351421580b10da21f5c3b292baa57f19b454285e714f94af61f283e9088d4aee6b28d45257310ac2bc838a9a6f19ac6a28397073a34dc8608d5aa56f359431086190cda351495ac58b256715e453b524184ee4902958c7d70eca4712957c57907190f2e95283cb02c7058c00a52ada5523272955cd1b060e0c6c68252a9811619ac21780f125134a241f34d2b83d634aa953cd4b19f234ec0fe803d072e01aa952c03701294a8e05d829ca543355431086190cda162c8f08a7aa53f0c2c68e529d8d421c6a911c0dd0846488a94dc41b066e4a661ce8386a52f07b48c452958ade17e2949c0dd01a6303293bd27701614a463bb84469833306412d928f84563302946c39d07154a2e0088384a513009406752878452282a942c28106154a0e21b85fca50319b4044827f044a00c4335843707cd49fe13085fca4fb10cc93dc27f0bf949e63368c9b19a2353406d808904fe08941ce81bf04e232e405881f9007649de36886a100d549d660f917b1ab549ce611917b1ab949c66328d2b01fa0b140b4526f9a9632648cf842102da47ba8b1cca51a56458c162822702d2003c10846d78dae02c262fcc5f09ae3162936c7d70d49142e347850aa4d304e40945263816e032414d525b8e7e46c464043d98b8a0f6292bc26d24b549266ae917b184605b465243d184da0b14008801302d20f4410b5223840e0e8c35351a98d5e0e2a8cfd1a91a96108c6aa51719a4a066c62a51618d9a02c2660c30f058a278a609d25d04ce332a36ec0b122d21b343f2872124b2332c1148cb083db032c06485fd03d91b56162851b14551a2e8d38c6b0b8706e419e41ed8daa06640f682fb84e609c469541eda2e21b540cc81ed0306032405e866d05f632046528d2b1aca458404080b10d9a1f9435c85c319b208940df8cc724d605146b145c3990202040c1916101621b3c3f38719016e0b140dc833b8422089c8b142fba2e21b540cc81ed05f6349463f833b19ae0b142e1842b1a89170e19d8cd7037231fc0408183019602f433580b10d9e1b443f387d70e321d9410b85c51aa20f9c6a2832f067e15e492b8d36867731fc04081830196032405e866b0cda089401881b3037e0f9c6608d5103f2109c19e85791a890bee8b886d5030610b42e182fb0d16020405886d10fae1d9419d80c90dba07f40fc8caa8dbb10b40c1808101621b343f287210cee19ec0cc8329233e1a3c60986dd1936135c36c519f819202f43368ccb19be08848a2c2270519304e34786dd061e304c36c46dd810210b43358abb0dba304e26b8cea8d1719dc33d86d503320ca4216818318e2319c636868f03fa0c3c44186dc85f71b540cc85c3085a060c04182fb18e2319c63681fd061e1b722e1c42d22e2060c06580bd0cd6170c39f868b234e46c405883e70da2453463b832f067e1f5c639876524ad1a2e0c180c9017a19b41129241246e06cc6008c6900fe07e48a6833c8b8710b48b886d50332060c04080b10da21b4c3eb87cb0eca1e7c17d833b0b86324c26a8c9a8b8710b48b88183010202c436887d70eca0bec19d86d30f961e7c36a819901921a2c34785c309ae3344920874d82da3062345c0c9199649040b68c108b87060c28544d58d1e135c28544d18cd6332c668868f09ae2dda19dc0cb019202f4335866d07ce00c4197833f044a33342688cce85f710b48b88183010202c436887d70eca1b3c3f3876f0e321b540cc80cb017a19ac19d83e7065e0bec19f917b09aa170c0b68c168b8715e41c3839702da304a26acc99192a13462bc925685f702f4065866b0daa06642168183010202c436787e70e321dbc19d83e7065e1b443eb876505f6327464c839d23810bee0f686d50cee14c405e866b019606642168183010202c436787e70e321dbc36987cb0e9a0cec1f183e90d9a1f943bb866d09a21a3c16282fb035a29ba268cd1f1a36146c1ce844486770204216866b0cc2451426892171a3a135c2e2821316fa0f5c1ec868b0675134633586610cda1a3c1628a631502135426885c30b760ac485a51458cd619b48a28c92a2e31b540cc81ed019219ac33680db01ba034c06f8c67192632846528c8918063274920917b190a451664d82c50b8a135c52f46d583da12b219ed17103e90cee2ed833b067a05bc85a41ed8daa07c40cd81ed0daa07f46289267188e067462a81f9189a48dc62782c50cda29e431086190b151b560f6819b033a315436a866d05ce1d2e175898c8dab07b40cd874b033a315413880cb01921b540fa856f0c0231942bc8c568e97032405e866d036606e41128c4e8dab07b40cd819d18aa312406d82710e161f9439086d50522493236ac19b03da312406d8c470102067462a827103061c4c3d086d501621c3c3eb874b0e36032c064919f189e06e416282fb042e17ac8a2519f8336311c62480c9248205b45ff4c3588563262607c5c519951b7613980dd01621b343f28721052107b60f682af0dba067464947d38fda1f4c30646df83720b1411382108dbb049c25646d98cd619b417382eb14c5) (ReplayFast.packedGroup 6 0xcbc19b92b51a394b563b487a10e26484c0fa52ad84f24ab2955c06302c648fc695842b010209cc34687650fae1b440af80b08d1b10ac955832f066e4ad48f0868d07154ad633592af81160f9a8afd15f019d4aae21592aea39710ac685838a87bb10ac33586cd0da21f943eb87770eca11141c2838b07d20cbc1ee91e09a171d843f287770891058e031915d0c42186421c8d2b02c6342c673858b03fa34ee4eb89d90bce2782685c1ed019a19b403192ab02c7018c8ae84391a5610c4310861902c6342c677858b0af207f44eb4d0b83da0334336806322ba10c40b18d1f060e0c6c6854163a2ba10e469d80631a56058c13784350832020431086190cda162c8e585c524e602c40b38a7ca39733ac8f081fd23954a7e05892738da21f5c3b2839d24930cdc1c24d3b80c645740b18435019a07b433692491a763474183831b1a0d34ee8ae84390c3218842c580631a5619b469d524980c6457421c8d2b02c609bc21a8419019a02040f6866d02ce02c436887d70eca15e494d929e82c7457421c843102c60e740318d2b086a106406680c10c421864336858b0f7a08841138a4702ce4afc8d2c66d14f1291e139808125aa33ac0fe91688f7b018466481fd0af246920b1c06322ba10e469584350862106404086210c32162c0b287bd0796058c9208273238a47f4357416382c6061460143cb8cf202341f6841307951ef633687bc879719b45238a4d0bce29120b1c06322ba10e469584350832302413983ca80c7058c06d8063193147be2188d3e80c7058c06d80d301be300c04380dd191234c416280610cd6188430c866d00c648fc8f792730b1645ec1f184050af234d41e18a3c80c7457421a8062a3df188430c866d247e162c64d8ca51a771714959444b9a9a35742e2844a9a6332149208c028d7b306c9208cd28af733649208c2280c7058c06f80d301ba029c8ae8431237235346778c1b066e490466982c50b8a06f43f38763070a19b40318988837b1b9c38c876f0379112e31086190cda4ad20b1c57b02c634c4045866b22ba10d41f3833f1a5e07b428a851707c60fa469d923f19ce112c8f7816d1931112e0fe803d074e01ac35e87d70ef2112a69dc43524dd34c60b1915d0af634ec215841d249230e6045866b086a0f9c19f832f005e00940f6851507c60b14336923f1872114c69a8a3e987302040f68cef1a6206e40fe803d072e01ac35c87e50d3e005407c80fd1872316c097814b1a15058e2bd808b0cd6457421a83e7067e0cbc69d826d0102063c05886d10fae1d9496c8d2f007a1b3c3f386a30372058a96cc3851a6b0e841cb8d348af745742bd8d4f1a7a34ec2bd82c50cda0f3c53e52d7861e28c26a7c66b03da106428a8517031e108c20e919f0d1a35349048c9b1a9e09ec0a28ceb03fa0c3c03692bb923a06c22bdcd3b04da063c04080b10d9e1f9c37387190ede15ec95d81bd1a794aee2bd915d24ae34ec1368081031e06e46a592bb259317dc2b7833d03fa339a95dc27b24ae17f46a552578872352a2bdcd3b04da02040c780b10da21f5c3b286cf0fce1dbc38c86e7058a457428086610af606f4346833907091a361d08d4e86731c6404080130672085c27985bb216d085605d80cd053506f6162826d031e0204330866d09b2134c1e885c507aa085c10a8a810bb606f434690b48f7b478453c457ba57634ec1368081031e02c436887d70e1e1b3c3f38719058a457428086610cda495c67581b903fa085c10891c90baa14e42e3857b0f7a1fb43fd86911319495e69d826d0102063c05886d10fae1d9436787e70e321b9c10482e522ba0f4496b91b924ae0a0c909838ca577457495d92751aa94aee69d826d0102063c05886d10fae1d9436787e70e321b9c8ae83d125ae495c13d92c8a4af46e41c2838d074215bc3008d62a37310c421c8d5c9a77063c8ae80810cd619b495d808b086a0f8c1f383e900620cfc92b92cd250208941118277044e34ec6a58ce71a5e10840fe803d23de46e496d4d3b8856107469d9273254e00f491a8094a59b333c20e8cd322f646ce8d98c08a4af19ac21a808b07ce0cfc197802500620b9433692572502089417d827701621b3436887e50fae1ae43b292a7255e4b7292bc66b086a022c1f3832f199e4b643b287d70da202c4130928324ad4aee8ae92bb233e4b3296cc3850742335296bc39d07094b369668275031e4b3c1e592d7031e020413a80b125b2031496ec0890d9a1f9439086b903da19b467381fd25b6089c111802d037e32dc157926b18ae04c409752db84ea0a3296cc0890cda088411386cd0fca1c8413a8ce703fa0a3296bc2750102063c05886d10fae1c3c3b292d523c233ac0fe81f500260e3296ac08125a70cdc603c0b10da21f5c3b292ae8797022404080b10cda09dc91b92410442089411381b3180e34f436787e70d461b343f286c5010232dc60b803b0795301e04080b1180e4b462bc81f90679301e36787e70d46020465c8c07066e00dc0b152cf84ea02040c780b10da21f5c3b28cd1238a333a966d15d257635548cf82e505f6063c04080b10da21f5c3b28d4b25970cdc964c385258f0e846b152c58d9a1f9435c8cd9011207b4336925f04ee49ac1128131004600b4157812f18c94aee13892bb258634f4667841b24fa34fa961c423083a334493e8d4ca577))) (q (q (ReplayFast.packedGroup 6 0xf745ba92bd0bee15bc04080b10da21f5c38783d125814af61e88081019a10e46a18d1b04e207f405886d10fae1c3c94a91c925812dd61e88ce68bd306e496443dd80c6188430c85e907ba07ac3bbc58b148d1a9e162877687bb17a41ee80630102188430c82fb0b161a9c5ba80b08d4f1b443eb87650d4d492e30c86210b1619ac66f8cf919ea484e347857916ed17a61ee91ff07a20f742f4818f25b117a61ce83d1010217a492e80b10d9a1b443f287d70d721d9468281fd130f261c0354d0581020f4492e80b10da21f5c3b286cf0fce1b9c1048063247234122f4c5e904ca17a41ee839d231302040fe921325c517a61e88cdf19924a042f4477780c619ac3368a6087bb018c310861907ba162c3bb8b75831e34ac523c66b17022de42f38b748eef03340f6866d06160f441ee87bd0eee08241ce8063148e1864310858b0cd619b491c8cf90af22972523c08101621b3c3f386e70d9a1f9435c806303fa4b8c0358579000634ac92581688f7b0bec13981ea8eef0f4406680c10cda10f41ce83dd0f7a088411282270062020405886cd0da21f943eb87770eca462452392cb1aa946261ce866b25791ef630c86210b161ef466c43dd819a07b4336843907ba0c2c6a143dda3120f72963c06b0d721f943b08384a31307b40669188996f0b144c143dd886e0334060839d07a202043368cb707ba08940df85e919be32c413281fd007649da2f4c39d0bd132de21b80cd07a2020492e8cb701610f7621b83d101023324665826707ba02c28f7d1ef199e4b1c68d8d4525bf19ac33682c50d1e298a963cd4b258b10cc69f529981624b1436748bd8a3622f269bc0630102359466b8d371aa20f6619b83d8a4af063c68d4d43831e06446924cb7a52a1b443eb87650d9e1f9c373929b2532058c68e43d183da19b496d83d09473146c5b3430783da09e433683070636323a1e8ca3900c60f4491f8cb71a35303e3358089181e231265bcd2b0cd6188430c925687a30f4451c8d1f00c619ac31086190866346c2c583d71a5528e61e88063196e10646a1923f147249be20c926e947319ac20c81ed0a2a018c336842b233e357404583e32552430422982771a6a492c51c4d439a86494c6b2842b25c9350e20c923e996f45741e892df031e020491f82fb01621b443eb876523521a3436687e50d7232646a1814524d605b465b8c25182d46a66a592c723514b7e031866b0c42186421c91b923de495e2c583d69a1703c469743d78af22dd21e8d25707ae0f440f6866b25be145491f85171a360e7468586a6a5bf018c0408439086a346c6958d1d0af20cdc94d92e1259f1d8c962c7e70edd0f5e1eb925788321074210923f1a950f5e1e8843d03da19ac33b83d715a534be0448277019d1b7e04583e28d4f0e748d443d787a210e417d8081031e02c436787e70ede1c6436687e50d8a10d406680c100c619b4353839d24ae34f436f83d707a617140038d2e8d4f02040c780b10d9e1f9c3b787190dce1b343f286b9087210d403186a71a7a1b7c96f83d28d4f02040c780b10da21f5c3b286cf0fce1b9c03186a7058a341694581688d4f02040c780b10da21f5c3b292c5259e15e491b86a7253607e465c43d19a0a346c1e88d0500c648fc972c66b1a8a352c3478b80a5c702c436687e50d7201ac002833c87a334141e88d1aa5c30f641e98ccb07da490460843d19a0a018c1e880630cd619b46a28d4b0d1e298c1628ccf246e32dc0fc89c687a3063c20c80cd0182020433684371a7a09c405886cd0d9e1f943f386c50dce1c643b786df07a6001c1e88d2f999e49041108c17044e025236fc2710176030404083e907d60fb46978c172482015466786df013d4b7e0c78081000e0f440358ccf03f248dc65b4d05810210741ce8d05247e0bec9708d2503224b7a970cd05247e0bec1ce841d0102063c96fc0b10da21f5c3b291a9870a0e2c1978337256a47846aa4d05873a10740408d051a4a064496f8d2b05f615e48d452df819a10740318081086e347419b92df252a4a6a96fc7630eca1f9c3eb876f0da20f4c05883ed04d64aae60892411995341620e8081031e341417d80b10da21f5c3b286cf0fce1b9c0c7839d083a018c0408385071600440b482c50af24b12682c437031e0e7420e85e981020f7413880b087bb1b3c36887e70fae1b9c3b2838502c7063c031808100220cdc0b482c524f1018e0f6915d00c6058c06880db01ba034c06f8c931912300c13c8087193a10c48af416387ba058c95592df0c32188c64c8ce7095606142f48d04a5bf4aac96ec1ed0cda4b6e13c830a82c7058c0318d2b23fe4aaa95fd1ff1a55433633590cd0a294aae1ee80631a3549ce05886cd0da21f943eb86b90eca01a44c3c00707090f76955816300c6020431086190cda0f74695858b08561a3413987650fae1b44058818502ce32242bc81fd130d348e2bc91a487bb058c1ee927f1a46108c03185fd0502347c8e5cd1d22f630440b68c929a47058c03191cb074247fc69151cba556058c04091cb01621b3436887e50fae1ae43b28385065e001c19b92b500d607f467551cb80c606142fe828119250f761ce841d255619ac8ae81ed02c6145428b806301024b6469582732396059c058927307b9472e95f91caa5b30e7420e85fd04c20a0413f8ccb19be06e40fe92d5070a) (ReplayFast.packedGroup 6 0x1c2c95a833f18e60e5c97186ab0e27002c0fa470b801e10bc21a88fb18f50f9e007843725024ad419f8c7318da31dc635803d072e03740fe806b0d721f94385921485630ac442c43e39412319217acceb1992171467c42b184ea0ac417d86190c42162c8cf800f190231e42bc83e3234a0bd45d643e3810a003c63680dd25a50ac642c82b1001e31e419b842304ea003c636826703fa17f413f8c6b037231f41d092d507090c1e92e8c1319910ac613a800f08720f5c2198721083231b463c8c7b18ee099c042929e84eb003c6388859060e0bec13a800f0cd619b4622808b07c60f9c1f48031065e0cfc6398c81229a00f41cb842b071a1d843b187690fca1f9c3d0875b0d461c4c1ab83552452003c39f85d10a6e19848d38c6b0372472400a820103f20ac423587ae988b0c1c17d919f001e320463c8c390af20cdc91b838d18d21da40da81f90f421c4c0fa4c39801e496a13ac00f04ea311461c8c76988b003c2188c7a987309d4066800f03da30e49548c7a9873003c1eb830705f6106406680c1001e1cfc3368c8118f246c40429237248208946348c010366034c968427584ea216260dc2af18c909d618382749413171462749838af2336213ac00f190209d41ce80df08321cfc2bc8983236210d447d4983801e48dc9208c69180207e48eb48fb801e32042bc86190c42162c13a80df08320f5c63f868f11f602c436887d70eca4a32183c00f18e209ec2fe914b001e21641838c7a90b3003c63b4307801e10dc63c800f08720f5c20c914b0e4209ec13883068e43036c06f8c9c8db30abc62c46bda31e1ae21ebc19718fd0c1e94a8063810a1abc94d400f83da018c00780d101ba037c1eb8307252633bc0438a09050210cc8af430787ae003c06d830687af1b64031800f01ba034c06f83d70d7a1c846088d2b22f634742e287779a5619ac31086190b16346c2bc8b728e4319b433580630db20b141eb86210c32162c52e81f113051b6600780dd01b6322400780d301b634c235ec66b0c4218643368cef1a3e357435e82c514be298c2f3858b14b90f5e1eb8433247e003c1eec0dd01b632221ebc00f01be034c06e80d100c607b4335866d19de347c60d86bd04f60b140438859019e0f4621c915c801f018c1e8800f07ae0f740f5877716e90f761eb800f083247fa1ebc00f07a2018c33d866b0cee19b439083d716ea0f741628a5f14c617ac1948ca50bd30c3c51443dd801e0f5c6228d2a87af0f5c2f48d1a87af1b641eb8721001e108c8e5800f0852108c1ee83d100c60b146558c391a9d32ae104867b0cd619e43368d5122f6096c60f822b13c91b6639083dd1a3e34fc00783dd084610a46a68c391ab50f5e1e883d719bd07be36c81ee8e43003c1e880630e422dd46228caa996f0c3c0f74cab8cf619ac33b8d2b065232940fe830f13293116215926e96eb46fc67c4721801e1a3466792cd25851a3620c927a801f018c346800f0e4207ac3bbc1fd0cd6188430c89c71382179c2c589be8e43003c14092968bd30f441ebc06302c719ec33b86d9065207ba007c6a70d1a02040b182fb01621b3436786d10fca1f9c3eb86b90e421b9c387800f07ae346c17d86a70102018c1628169000603d4336866b10b2298c0f681fd2392019c3bb8131025e49c21ebc00f1a36003c353808102c60bec05886cd0fca1c8434680630cd607f42f483d71a96271c3bbc66b0cda179c52f82e9052117a60078cce87af022405886cd0fca1c84336833d03661b6411182270515003e1ee86a70102058c17d80b10da21f5c38786cf0fce1c6437386cd0fca1ae4346806307ae17a400782c51a5607f42bc91c8801f1864310858b07a2018c040866b0cda297c531885d02d2297400780f90bce084462292a7044e08ac02c8c2301d6026a2f4c16305f61a9c34680810cda17a46658d2b03fa02242bc920e8bd3058c35382fb0bd21864310858b00c6291c04080b10da21f5c3b291a88bd3018c1ee816307ae1864310858b0d4e020417d80b10d9e1f9c3b7868d0cda03040668431085e17a43bb82208bd3336469b857909a10f5e30c86210b1619ac1eb8d5c82c70f74353808107a22dd492e8163258a17a25bac3dd0d4e058c962927b199d1a9e0c781851925058e0b186a707a24974346808101621b443eb870f086607f490a46a78d1a0f74031866b0cda1a9c68f41638d1a018c040866b16ea10cc93e927f1996063c05891890d9e0e3c1cb87e7199a1b9c3b790c102c617f493c80b907a60fa422e4b758d1a0f743368cd31a3e09c4044827f0442063c3bbc22716e91a361ee83d100c633bc34687771413339c67c867b0cd6188430c86790cda15e42c58b7314ba26fc0fc8cab041217141058ceb141245ec12d4cab999209f465547778d1a0b941ee83d119de179421992be8d1b0f4467383d119be063c040877719f209d405886d10fae1d941ee806319f233bc92584310d191dde1e88ce707a2337c0c783dd19de49f46648d05074233ca1eec3d107ba106420e84211a9647fc6738421083a106c6a580630cd619b468d8d3d03fa4a0465b92cc8d4f07f465b43dd8d4e0f740318776a41f45a419e8227241d2dd6040806303fa1b648b547778c4218643bb8d4a8d4f07b4336928507ba495c1ee8b75257a0f4404086a724f609942f48cca8d4f0f745ba82670d4e)) (q (ReplayFast.packedGroup 6 0x10ee335866d14522794187822b18050f9e8da8c8887bb003c335866d17a22f545e590c7058a17a21e8c41b23ed0f2e2c385f683db19ac33b81ed22b90ce613a8cef193a356c070924e84eb106c05880e501c632220f6c43915a502ae33680ab017a03240c181ed18e231e4042827124ce496c640923724820884112842718d23004113801d007e09d41eb80d518cd09d60078bc707de0fb463990c518f507b604080ab019648fc8cf81ed1a3a34ac68d9217066e15e413a8c5501fa0ce42e28ccb255648dc658803f0af50ce630c80cb247e34ac68d85790c42162c33686e684eb032c91f8d2b024e45c464984d70eee17140b692aa83db02ac0f686d9019648fc6aa91e10c3218842c5866b0336354434792a102ca2dda0f6c3390156032c91f82fb0c3218842c5919f0102060c05b80c9018602f43368275183607b491b9241044a06cc00782af1786315c6248c4d17fe13542bc80d518c607ec19e41ed8c3218842c581ec8673186405580cb247e18842c583391aaa478436c8d4d0cee066c64d85311aa2146c3478b8e867302ac065923f0c3218842c58275067249040f6c2af03da0b1462743398c3218842c583cb183509d605580cb247e032406180bd0cf619dc336819b09a20ce413a822507ce0c9c0f784d7194249040b68c1e84eb09d466b40ab87a231c405582af188d02ae1e8800f178e19b4055808904ee08941f38c6e87a302ac10483dd255648dc658803f07a248446958d1d010219b40448277044a06cc68d83370af210ec62a80fd0af7005435187e70ec6470a21dc00f17ba02ac336808904ee0894016802324821c821f3c0ed07cd0f760c7808107a219b4055808904ee089401183dd0eb61c2c36c9241011209dc3368221044e089430c86210b1606cc104843b079719e420982af18b62ffc62b83ed079615e41798b28887702046328d5d0af6497c6a580fd08751d6e040818f0c32188c25783dd87a2467c33680ab011209dc112802d004608841139241246e457438583dd0e4304bc0a48c268e1703c4345c431019d134630c86210b16003c3358bf917ca431c9098bf287a302ac1e882770bf910ee19b803f07da036404a801524da1b221eec00f07ba2fa21f3c023003a30aa1eec00f17da2f3c5dd8271007e0fb406c83d7a3b60252055c6210c3219b405583d724b6063c68e8ccb1a5617142c58d1b0eee15e40b38a7687af0f74638927507ad0f7693a8d4286770abc62f40ab81560c120f6c66d055e315c63283e3256502ae0f683e724b602ac30c86210b161344336833b0e42347219dc6190c42162c162833b1a7a348c6aa433b858a1864310858b01da017c33586770cda0ce428a853309aa0cec2e28d4914ed0cee30c86210b1619ac3368d4b1ac635a41cf857514ba29dc51e83cd08a6291219cc2c50cda0ce42e28a810d1e4ada19cc6190c42162c07686771a96359426b868b09aa14c43858d5c815707b41f384d1083202ec02f80ab234e19ac31086190cc219b421d85010862162c19d8d1d1a7a0f746aa82c50af202c452e86cf0da21f9c3eb83390eca0e1c1c78d07029a01ea19dc61907ce18848d3805f03da134421d858b086202ac336833b0e43346c69585790b8a1b9e3bb816514ed0cee20c80bb0cd619b4162844b0676297c2e28ca501c602c436787e70dce1c648b1444b889634fa19dc2c50c3218842c584190cda0cec2e281bd14ee1f9c36780b101c615e464c433b883202ec65281b901c602c436787e70e320cea385c66b0cda0b1496f8a5b0a36329221dc0bb0c4218642c5843b087a13543858d1d1aa23554162868f25411c2e3858d251aca0b142e292b68e171864310858b09ae47bc34587770b8a34aa345c66b0cda0b1496f8a5d0aea35a226ac3bf0b5e454c03b44d1801e188430c866d17ba2fa45fc82c50b8a162c9598be487cf0f4491f43dd9a9a038c64d432f801e2f2c0718bec84eb33643108619199e162c4c184d083db33440f68cd9084e003c5e880ed18d602ac8d3866b0c4218646428275065e02c406a80e31812334c043804907ba0efc2c18d4909a2335c28a8453013901ce0a4807287bb0124076805f00ed0cbe66c84270da21f5c3b28ccf066e260c1c64275990a334466c84270156188430c82750162038c6698ccf0862260c66b858b09a109d666c84270da21f5c3b2827519ae333c21883371306334c1c3839919a909d636987cb0f3e109c26a8cca83db452c669827b001e2f440768c6b19a2017c3358677190a0f4493a80cf0a62335c26b88bc815709ac1388cca814b146c283400f84ea003c0f6866d014a45fc63540a5865e003c63681fd07ce31dc1ee80ad014a02ac13a873f0c42186434581eb0b1645348b6897523924654355917b073a31ea345c27505024a0a1f3c27503da19b48bf827503da19b438543dd8e420f9c13a81ed01b6037c95683dc87cf1c841978275001e188430c8c7718da07f413283e703d6162c21585790d1620e465347218e42036c0078c668e430cbc13a82e5001e31b463c87210832109c95f472183fa003c63c808504ea07b43368ca70e174a1461c432fa5ba09d6007827518e10ac62118d1a84eb0ac413a800f0e16029405683d7086a4ad4197833f18e631b463b8d35007a07f4963470b801e31dc13a82b104e20f9c0078c8118da453421580dd03fa) (q (ReplayFast.packedGroup 6 0x337c64980e104ca02c436787e70e3234ac0078bdd00ba088407783bf04ea01dc665801904450a2669586210c3219842c18d29051215cc8f384d909a62eb42e085b90c7e42d213ac265001e2f740dc85c50426089c11591d91821088666f8c9301c2099469586770cf60ca4336827501120ac41108225044e06fc43191688563032406690cc84eb038413280b10d9e1f9c38c8ccb03721714109922d13b107be6958d1d001e2f7469284d7181e07bc13a8223051334ac31086190b06291a111c0ef00ba19ec33c866d077e46f403b801d0092097c11142759a3a349426b8d2b192606140408cdf01c2099490880b10d9e1f9c3b78ccb07b2346a0f7cd25192619ac33b8d1f0a6228e2052ccdf1926003c5ee80a503de0bd4158800f17ba03bc1418cb1036a09d421c80e1030a0994040833d24c20a2219cc27f0c010a0e02e82828513003c5ee80ef030a020414442f588720f2a144c0e104ca003c5ee805d04ea1b74141c04d00ed09d60078bdd00ba07dc03b804d196107be21c92652199029664981850102349421284d7014a49f466f80e104ca02c436887d70e1e332c0078bdd01de10cc66f82650cf619ac33c866d0bee29845bc856f04164724506825703fe46f469440a5992606140408cdf01c20994692842501621b4c3e5879f09ae029468f41ed8cda06f651982f315ad058e0b180ab0cf619dc19481bd03da33ac64d830f050635440cd86d883db06f406480bd0cee19ec055832902c619b48ae819b03da0884144822703de09c40c78081249a0c3c0709219079e46aa0f6c6770cf60ca40f6827505130abc6244275861e486415783e2837b19dc33d80ab0652058c138818f0102003c33581bd17d233ac6aa8c9b061e038413a808905063544144808d05ea145429983390e021f2c369915901610bd620c83d085131d3464d42839aaa19ac336868f1576059451b427599d6326c18786770cf60ca43368cd1058a28ca0dec0ab02c606f413a828305120bd4647800f1796012402e86190c46135425542f584e203841878089031e0204335867705ea109c05886cd0fca1bf419d83d10a2a0ce429943d1811219b406684310442089c12091bb22d607dc65e433b831e0204070842701621b443eb8765001e47145f242f581c20c3c044818f0102003c335867717f20bd428a853306721c043e586d30162108c6a543398a2e039c024805d036204c404e845300e90bd6044866d019a46e41108227048245940fb8cc6851309c40c780810512329461a8c0301ae02c436887d70eca471464c428981c2063c040816d1846109c05886d12562305a141c0ab02c60a0c33b867b065215ec65042838cee19ec1948283031e02040708271084e02c436887d70eca19dc33d83290af6109c8e28d448507359426b8cb684eb09c46448b7519f209d430c86230956003c5ea804900ba135466e4275831e020460680d501621b443eb8765238d0846044867b0cf219b48c98220837b19dc33d80ab0652058c138818f0102188430c828303da4574144805d037a021c07380cf0862162c10882c508960f4436787e70e3206e433682170b8a32941878a3284233364642830f235906f633b867b01560ca413883e70156058c33b867b065207b48d982c50cf2096c21d915d0cd62b4c0dc82c504e2063c0408419037a1f9c3678275089506f616280810e3206f4108822b18450a26007866d17f22f445e585c5058a4b5a0f6c66d05ea48e486a416382c619b413f8089044a06fc1108227015609c40c7808103da33ac65c8c9b03ee0c3c070868d22d507b6055816304fe286433c867b011209fc3368221044a06fc12f81b3005a008c1138271031e0204007868d03da10e406780e705122f520f6c6770cf60ca4138818f010207b414480e7019e10cc33b867b06520ce419d81ee867302040c7827106721b443eb870f252a07d40fb812f029a32ba144c00f179647b461e830f22d507b6007866b0cee19b45ea8c8919ea039c26b80cf086614c4677851b1566296c1748b6a82c7499c055816319a20b140078be900ba33ac33d866b0cee0ca464d830f03da039c02482890872145429980770797188430c83bf07950a26335866d145228dc33b8d510a0614bc51541ed99a233ac33d86790cda30620b1c6770cf602ac19481ed086609c4335866d02c614541f380eb09a20b14390875b009207bc3b08c9f0dce17a43bb82890e951dde3368a31079a28942048453192a288c1c98c988bd306e4162818f010202c436787e70e3217a23b0c05d0cda0c3c51883cd144a114c03b475b801e19ac3368bcb17e20c3c5188a29079a2894204845317c2288c1c98be48e4302ac0f682710cee19ec19483e7001e2f5402e804919ba0abc26a8c508dcf19b41e790d48bd3084411391d889a319ac21985150cee19ec194866d1992321466a830f03de059451883cd144a10242298ccf199a0e4c51143e7831e020433d86790cda096c8d982c503720f9c21d84d1180608ac06b89e704220f3c8f244d189a20b1421d86790cda0c3c6608a31045630dc1e68c27009a2894157841517fe052486144d1801e19b45e5928f17750f7636980b082c719dc33d80ab06520f7402e84d10092058c26b833b09aa34422bdc4d703dd13560a691a089a319ec33c866d04b646cc16283e70876135c650928f183d) (ReplayFast.packedGroup 6 0x1d5688d8754999b0bcc85090a50e5d332e29a8552824b1a64344411f824a006c08f4cc98b521f02663c4991983189c2b24cbd84fa0c223dfc47509311ece299852f065a2f6419343818f661efa1bbc377003e0e0265cc0eb013d32de32b861b0acd32c628184ed0a4532be23a849a9957174462d42cb85d20b2a653c369093d329617582b28b971f1c3da85ca994311cc24d4c9f86de15aa64ec7431937446c1544c998df21f5264ac3692221324e2a08032991f140c26f4c858c6e193263fc7dd0922181c3264c7d8a8214fc0194c5f89f2317a63dc47b09c931ce16f868898b313bc62c4c7192ce0c4a637c11702fd31a63da87c698cf1fa48f982cc98cb06fc10f4c5b810a020c62d4c63a44a193262fc08100fe06b40be4c5b8a6e172a62cc46709c11c4e3b491d122f21c4c8ea4c57810a109c3ac4c5580360782628c0550139313e02b81e6989b0e1c35e806a989318c40f34c47807a0e5c1c38c458d7a01a261ecc39202e0eac8084c39872e0e848094c378092027261ac27b086617ea615c5e30829309e05d80b90bf9308e076804f21a1307e23d850d09d5306e06c804107ea025260cc0f10535305e2a3862c982709e41844c11849a1a221e5c3cb204d303e13c831b180130362398498981306641844c038a2e1182600c0f105392ffe87882aa97f3017c0cc80ce97ef0c843444bf380ae2fc607f814b02392fb60cd812e97d305348fc801b233523ee21488fa97cb066413c831b060129160258a4497c305341444bdd81e2117218fc31f0d112f6613c819d0e152f560ce8bbe97a311cc39e4bcf8a3e11125e5c331070915ee0cc805f0af52f1e1a0837c978707d40098386948f10e45234bbf850243925ddc55d0c592de607790da96d700c40f34b29854e1cb43a9831095a7070c0f34a77a1ee1aa2129c25304a21a2218ec31d0d11261e3ac86d70d721dac4c34a5fa30604a252ec7592521291e14085fe948b053c8cd4a3d8d5a1caa51cc331070d286607f812e84b3063468a425584b21a1c12a4a0da1e6155a504c56306f9279e33a875706250d061a183410c592796140830893071cdc3954975a39e0e1a47dc19123190f5e03f83d68d2b198c34a48bd8b9e43aa431c0852445018e21180628ff3020c91947f5883e49523f9c26724b1142e216850a8fe3198c8c047ef8cc6429a32ec62f0cb91fb62c690f88fd719b488547e7830e49a23f2c07f25491f7e33491f48faf19a490647d180ae07823e7c66322711f3633590ee8b9b19942e645cb8cca172a2e4c6650b91171e33285c689bf199c26f44db8cce136a04ac07f0129084e041821282d302040b443d5810a0f521e9c08507a5085e04182168d23198c34842c78cd20b1a270c66709c1137633384dc8f97199c85542cd8cd20b32165c66905950b2633482c88d27198c34947c18c5e43b2039c05f00e51cee3ef873a8f671f7c3d947ab8fda1f42379c7ed0de51a963eb86a48f1b1f5c3c647098fae1c223acc7e522c11a7e3f2869e8eaf1d643ab47498eb21d2239ac7590e691bee3ac86fa8f531eac3d447998f561e623c2c7ab0f091dd63d587748df31eac37c47b58f9e1f023b9c7cf0ee51d3e3e787b48d5b1fe435644718e9e11c23ddc74f0f991e8e3a787a28f231d3c3c8477b8e9e1dea3d0c7a10f751e7e3e5879e8f1f1f2c3c747018f961c022eec7e70bb91a8e3f386a28ebb1f9c3ae47078fce1c1a33ac7f50ce91f563f986748fa31fac33a47c78fe219d23bec7ef0ce918363ea860c8d5b1f4430645dd8f8e1772238c77d08e1005635680148d531aa400a46a58d4a0052351c6a300291a7e34f801490b3039c024919a907319048a347af8c8645223bbc089222d1dc604491148cbf18bc32f476f8c5e437a3b2c05722091d8604491088eb718bc87043df81160f7a051c0870145027e043809e8acf18c42b343e181160f821f2c08b07c908960448224843b022410e421f8112087a16ac66d05a9195e3178656893718cc24d44e58cd61392273c66b09cd13a633584e8825f017c097407580ba01d203dc05d00f50276043809c8137021c04d40a1810e02822b2c6310ac915b6318856c8ad318c42b4456b8c6215aa24fc633093d12663198498893b18cc24e407780ba01da32cc62f0cb1196e317865a85b719b416d42d78cda0b5a169c66d05a513ae33584ea86770f2419d42238112088a3a6c14b24891d2e02690d28e7f03bc8de4723801e2fe2390c00f17e51c7e0078bf08e33003c5f6470f801e2fa2373c00f17c91b760078be08db3003c5ea46d3801e2f42368c00f179d1b3e0078bca8d9b003c5e1468f801e2efa346c00f177517a60078bc68b73003c5ee4583801e2fda2bdc281240d14c6204845c89b31cc426ac7cf0e3d134e06e91e289a3178c12b444b84ce0384187828a8877012402f84d487cf1c8c38c43e38d360b8485643d983ee0a321e8c0b90bfd0f3e2f1840e851f099c147432b8a2a11ec274432586561a0419243cb855e3cea17ac2f50e7d0cee052827922b50bd6523816524350ac63a78770851301348834073809601ca13ac02f06fd088e33692288443003c5ec41ef83ae42ca0f6c1490955058e09684aa8157066c25540a5814a02ac6388c6d0cf619dc1948c67061e07b463840b1809e430a052c163015634740408c93030a029490881ef0512))))) (q (q (q (ReplayFast.packedGroup 6 0x13e4334808f0bb219d43a4863b0a2e0bbc40c82f11ce60b246aa84bd1ab90bc62ec820b1a4a319c0b288d085df19a42ec87e9011622b4105853718ce1ab40b2846509d22292047c63b09f2145c334808b010e01f40448ddf0faa1eac3d487db2176193425e8d5d09f2082c6928f691e6a3a3c7fa82f105de023c0b6918d083610942924d5d810e3574444881908e639cc39e8e6f1ce1377e04580870b9e176c2ea8ddf11ce22b41b784148467214c40684f909663d9c3c284830cd2021c0138019022e048c24886070c9a394411987da9ecf1f848504ec39dae3b0c0b68e5094bf1f6c42fc72d055120d652f81b0901b3ad4359880d121620d4433885f10a53d7e15487350fc6193242fcf5f06460b8442f8f618bc218c4344485f8636217c1708087011200a44738c4f1ec2097242fce7f11760b1442f4f61908618ec2e7890103ae14dc421859b21653d7e1708f3b810e022412d82550bc242aa798c5531db31d3c3984ed382220aa241ac83510cd39e632284aa9cdf024c44b4e659da205b472547ef85e61fba42fc0871cca22ea41ac80d121620d442f8e6f1cfe059473c8ec19032232a737c20b107a074c739863b103235743268e6d8fb6352639682a690bf089c00c80291cda352442f81e11ec139b605f82270166021c0448e6d1e423d7c118829b1ecd217e043822d045239ba41aced306421acc76c8ec1044e006401481e106420c5c0598e79148a206442f88349db3089c00c802903c213cc0b28f61044e34dc0e9883d0416319a76ac5370aa53b0673f820b1d813b4e34d8227017e02f4059829b06160ca2760c0bf017a0c2c86288ba9cff02247608e7f02da05c47694e7f9d82021c0448e4d02d639fa75ac0bf017a022c18580a498ff13d425987d50efa1e1463f4ddf8baa225a42fc08903a63d8442f82c51bbe07f47e8485f9f9a0abc798485d879a136a419c4670921203615a880d004e006408e8ca09033022c853480d856a203440ac111022e2052406c81909fa203240cc027056a006408e86b310660ad440a80b30032466c0438eb1103204ec09c8d9a9033362c75682af03fa3b6418d8ed4901b009c15a8019023a02cc8cd86b31032203415487330f0a217c04580871d62307c42e8467092204ec09e8d8a90bf203486d885e9033009c15a8019023a3cec40c4eb19d5639140b68eac90331acc15a8819016600648cd86b3017e02f4044830b21c23ac475a50e1855e364c09e8f049d633ac41628eaa9033206415481650e563aac8f990df855e0b2286dc4b503523b8286ac49121a70aa43c3c7350f0d3d8604380891cd63d7c1158f60a14f11d42744f21803200a40f04e65855e3aac79081751cc91ace05f80bd0d660c2c85350cd806e019a853c027017a04bc85380871a51431e14e82548afb15f431650a7829622ea359c867214e1acc43390c70d324332633c66918cd4346624825ca18f02f4013812f218e1acc48550cd85e6244a863c2b51a9d3d463e3874f0aa13b0604380891cda3d440ba8ec08b931ed42e450c585e62412861c25b216302fc059829ca1570064741c02903cd1ad635a864a9ce705944624d37920217544294d258cd23492694cd291ee134d669a8d368d6702f443380bf1ce61acc1858e829eab18ec8624e839e76234445dc087117634d669a8ed902e23a0a359c0bd1ce6219c05f86b306023d54853c2e7214d3d560b288bb810e34da359c0bd1ce6328443380bf0d661a6c2978501061622ea75ed11f0ff922ee04381651d7a22ec1798d379a6e3d5275ec16509e6119c26e879b0e921f5c4874d5585ca3552359ce7310ce0c3405e8027194204bc0988127010e431c0a6816521561acc45484b7022e391c6c48d631d7a00dc069806905e24aea359c1650c76328409390c305e61acc45d50ab810e42ac76646b389661acc85850c782ca021c7a98e7102ea3b0a862c2b30c9a1ad635a87e2a18718ec0b282c9223e1d0a858c4ed010e119c259849121573d740ba8e7a9ce702f405f830b1ce539e60138019024539ce0858f3b10ce049c73c886709e6059473950a785e62212739c0bd004e04bc0a588670292042c33481311ce6449a7fcc461082539ce6aa8e731b723e9e1d08f729eeb140c26e4f3b81163b1623d84e89cf3358c468c2f311a139ce045808701123d4c7ba8e711ed236e41f880d5045e359601b8069246a1f926b1c63b0552260c1594d5d915a12cc4694d5b99f61a226aac0891ef23fe4162902a9aa318ec17391329a9f190c32d4d4d82ea352e0b58e789a93089c6a2c0bf01660a6a6a1ce9b1a7f05b47d74d3d8c861a6432d4d379d8a05d47394d3582d605b47294d3182e23a2a694ce9702da3e9a119c72d0f5608cc1564d258baa082c3f491f3058d348e33e86771a3f07140e3862c9a3b020c131921c8d3f06d434f4d1b884e471268ac0d701c235c23fbc7f70fb13446858864a9a0f017c2534d058a6e155a5e3c05b178d0fb61f683eb1ca933e691290a0988b31141c24cf59cba04f47224cf389ae0f4a675c057024133762e283d499b31ea43ea4cd7811209f40674cd581ee03f47234cd386661a8c35d4cd180b6158c0f34ccf836e08b491743e784c60a2c1f3922e8f4f15ac2ef85e101451e962158571070d0a7e27a85210f4a1e9c3c087dd092a12441ca86070c910a6614f80b90531) (ReplayFast.packedGroup 6 0x2012365d1bb053e23d46cb8d0707d20ffc2048407071e46c410e91b30d96445c16046cb80ba34540988d710d9637546c1816d1b8535c602e8dd11afe05b46df46cb80be01741cf8db11bae38cc6e28265030e0214211918c843b14a41828ddf0d9635c410e430580be0c126b8c0231aba1f42365c05d0d96432c19088059bfe37e41cf8dfc8d9701748d086d8843b0c34142821d05c2097a10ec21d00ba345402f88051ae209943658de11b46379c6e48de3030e35cc21191848d9700fc04a86cb0e5207dc1454d738276061c0d84d7180ba345402f8d7f1ae235cc6c08d6d04ca061c0fb842322d50876062805d0046089c10e8dd91ae608a46ba51bda3d20aa28ddc8f5071e46ea6ecc22b046237628ddd1b323730dbc8dad14d222e16aa8d9c021002e048a8d8c025002e18cc318837ca35b101c22e51ab84560f5a8d4d2870da5469e06280b505354686063805d004a4ad419dc33b0e1d20ce27788329fd3031c05a840108b93c1e012801706fa177c1bc4db39f5a0e747d54837906e3fa26cbc29f11a923d647a805d1b2e36cc78783b11e2136ce02e88f51b2e0e3c78883ab1e0e3b74012801719420de42048ec902da395a41bc1f9106d23d61c788f5072e0e841ce8ca11e2e009400b8f0d1dc20de42048e5d02da3b3247ac05d11ea0e641c98d991b2a01741c78025002e32841bc8d8b081236ca47ac05d1b3506ee0dd86ac80131d9c8e890f723aa0024094429f8a2e0a7c21f838f018e02d402e88f508c2389a8cfc5370ba2154a47ac29f071e031c05a846111e9460e29e85669c77189c30d84aa91eb10fc88380c7018a017471a84bd230623d42bc85ff1c7543562da85b30a7a15aa2c4c38303e90a7e2c4858d087e43541d0829f0a43193c3f087a909f2148214fd0d507420e5c2c4829f087e0e3c88380c7016a008c230907523263fa40fc8844a327158c62750d5a20e435425e8906a1ab10fc1c790d4a30712f425888b5229b191488a50d5818e02d48a64589887e0e3c06380b50b1243541da914d88c241fa86ac38f018e02d423090828b130e841d1843f071e031c05a846121290a7e21f838f018e02d414f85890746118478d482f8e5a0ab22c4c43f071e031c05a882e8b0b162430d8584853f10fc1c780c7016a0a7c417c4611e1d0a7e21f838f072e0e8486a8f0b053e20bc88385b4905f1634883836f0ac63bbc0fc8845105e193c27b9112853f0e841c7839721aa3c2c8838a091dde07e414f4f599eb20ed41d0903e9eb340ec1d1904e9cef40e41cb90309413009400b8a08853f211414f8830980f158c86d446988d23d640b88e8688d305d40b58e76887f11a41d8914d087d243609c8eba900f017c79681351db9110e31b8690887f11a41d383b3076210fc221838f220e009400b908920da3efc486837d100e0dea486c05f1e8e158c7f3926b0d72468c3f380fd1f0d201e88a836f0c8a16c2234c43f00ba11a428f8dd088d310fc02e8e28887f10fc221910707320e6c1c889070c9e1f6c3ec87e10f02428c3d49183115e13d424785230c0e11a4403890d0e5e1a440c48271180d460e22088992306441c1cc8391073a0e3c02e8e1f23130dbc2da518387360e641ce805d1c7d46061749140a2ff06348c65171818a030c18b8308a2db075c153516594be193a8b1cd6f1b1636ce6b5816d1b1135be6b78d7102e236ca6b7c17502d635ba8b0c1d90bb21562626c013000a31328afc39d074e3c1a8aecd97072236528adc4ed0d2922ae4558830a2b3079c2f08688a2a7045424a514d80be0e747a381391f7d311e1988c46a293017c255513983ee07e46fe51339db20a9a88fc1fd107d147628e87aaa217031c061805f2215445e321911580be444623984aa915707c4455510b895611ec28a501f9802407a884c5fd0b11441e68380c70186017c28a864308f612aa87dd0fb00be0174882ce070276369287dc05d1b9943e60108017024143c617587cf21df0c44876c7570ffd43ae0fb8dfea1cb07fc6e550e1818a02d414e4efb9df608046c750df83fa07e47e750db802e008c0f350d5818e02d423050d18d0a4342862c26506791aae35581f4a16706340c791329feb0b7c16a4fd186620e4c1c24fcd84e607d27cdc387015e07d27b4c04901ce01d27b3c1fd1f493cd605d83d09e47135c0b44ec1803a0472747c0e700ed39ce2958d07215125260888117129139be02f805d02a51e4e3ed87b10aa105f63c9817c9bbf19b416e86889abb1a6c87d4d55809601e269bc5af0cad349639a82aa98cf14dc2a849058c0e43523b9c6370c9108ce29e823287fb176c04987c70ee60ff2469c35b06da00ca13ac01b04e9234617583129167119485a43cb90ce203435980bf017a0c2c05f80c10116022448783cb05e63fcc48085fd0b8a40b2456c53d0b0d229634c8658912f0da41e248898a021492047c08f10cd08ce2d28564811f023c119890a85e30cdc8c34233901a34f2117ccd90a45023e359880d10a6023c7608087011213cc0b286691ed239c4791822f0cea1d2486f408f90a6203404788b304161754043808909fa319c747816d1f35023e04788d3115a214c40686690116021c27e82f1112e176c0498e711ce6139c48290c504650bc631d8d370f561f6c326869b096e2224177c4530a6508ce28087f0811f1acc40688530466)) (q (ReplayFast.packedGroup 6 0x38d421f881b10be14ca61cc18700ba03dc6078dfd04ca22d6070918a8817017410e81331ba9054610e805d02a2102c09a81371c0d102e206805f00ba36941d08f3e82a3102c02e8151081a22d461c8e06916b087402e8151071e14c46bc81751b9914c606380b50a6105460a880d3081a0e5c1d0838f018e02d445a845d1d36102481948b582a2036c6d94151881a0e8c1ce8151116a39dc825926b180e3f7245ac40d072e0e84819821d00720544033805d04420e3c7ac81f3180e437a0f9cd752362031c06280b5180211846ae829a82a322d435c86bb043a00e420683a102160e3c02f805d02a220046ec8faf1e7e201c0c380f72086108c19b81f29bb3087402f86b9234610341ce8fad1e7a365e0c38c7581ee04a20f9c1f30d4530f60ca812883e707cc3ac48b5881a0e5c1d09032900f009400b83ff218232bc1bc440d843a10347d588071f3e11a48d3824f192e01743738c3c900f0874234821d116a1034085880709a61b04394826503fa037405a8017228a026a21fc517087d10366cb821d02d63e1410e88b5074e05ac09f80db00ba1b9c05a805f002e31d42348f731e4e3e0404e8187080a10347c18c3d010a106c7b684d304ca459a62bc26918ad36c60fc8fd29b2f22d410e846902d602d400b809d08123e041d58f86916b22d410e443f8a3610fa45ac05d1b7e01740b58dd0914f229c25e88b49b03189c24e4d718c8a161a667c23101291e8e29e85648a0f141c3d186e2987b43845fbc32317ed30e61d083931c01087610e88f58a02341a42fc0c501861a6c184484581ba07f413287ed8eb2462c35c800300cd1f461cf83a91c311db634d852e881736c420583a1073a411a205d03b076240e214fc05d053e1fb420583991c711c1e383906d076a41ba383c3ab075a42222c4c39707460e8483c429f87420a7a205c05d0fda38fa14fc39d0746425210ec8f51b2e0874422829f081614cc1c7839707421f44422800f00be017401080170b1235d4344870702b20472383c0c51ae116263e880c7018a02d48198c011bc61172205c21d11ea365c422853311ea365c10e829f08160e841cb805f0b1240cc7a282af22e241622c4c8f51b2e087414f83a108160e8c02f85891eb23d34157917120c9162647a821d053e0e8402f80230e0e3cbc79c919303fa0994799805f074206d406d8021002e047479481310102061493586b9233a16243ac470791ea087414f83a1071e009400b80230eda3e8c8c980db02723f5401d81f9036a49ac35d870710be089c0ed85491ede0dec0b684091d25217e6c08e9302da3dba427c26b199d15662ec81d9055a3b642ac476da23e0872205c38f072e0e843e8884508161db23e8d1b11a65102e1d08397001e0e3c06380c5016a017c01186891aea3d1461c8fe901ba09947dd845d20e6061c1f485e30816108c10f8ea31bb240023b6c3a107460e5c1ce800f071e42546ab90750d12157c8da8f06853f23d46cb821d108a14cc47a8d97043a2114007838f0186017c427903b1e8e350414f9089075a41b46ba8689055e417418b89e50b0a422c2b988ee876f09ac8e4429f843a017c4278f471b2e23d47df813901b6350481d8845001e0a7c0628023076e41b401e876d24d6019c7f381fd0fa2313c61e85e11ae21a223b6c05f1e8e3efc0c3813901b6031406186bf0e0206c41868c01202e0c3c184905c876f1634427843d06920edc42f876c909f23d410e838f00be01741d5884f1eb240bc0ac90f92372031c05a845c9aeb031c05a91ac909f08741d58d9711ea2114007829f071e031c06280b508ba35d47db8d2d109e30f46008de3864242b414d484f80be3d0c0c3813901b634b405a80c708ba003c0fe82af20aa213c186831703621a2437f840b0d424334750484f84ca34b405a80c708ba0fa400780c50186008c18089e520e2213c3448fe90bc6102c834821f1d42109c7ff8dd9806e46aa427c2df059e36044278fff04563a826bac0b5071e031c22e8d9711ea087442291b1080e102488f800f0d12017c6ba8317064240341578f369aeb43847cf8e9102da3db2422c0c50d3621146ba8dd90a52300480c4dd9a1c240541d890169aeb1a6c062839d0742345429490e12039345680f9092908b0e3c06380b500be008c06e8845073a0e5c1d183a103fa212483b90931e96426c8c9845d1fd63f241f484090076061c6ba8ea690931a6c06280c300be14a47a482af0612418a422c845207640f41d885292071211634b869b057108766cb88f500ba008c10e87ed108a38a47138e2d074a38648c98de10a661a6c8708d151bf12116422853300ba017c6d780c501861a6c15783091c25211602e87ed00be008c1cc83931b5a38e470e91931bca14cc34d869721c237ec0fb8849108a18dc89d87d921460abc39747f78fee44ea6d8c05d1c06381c1cc8e04843b365c683805f00ba14a410e8e031c0e056487d839f1a9e20944118637227612dc3ec8813214645343488579103d08761c780c7016a087422e4da3846245a2365ce2d0726388210ec8f5043a1b2a6bac265036a08c46ba4d81816a005c04d4d7587ae02541c186c9187e07d26b9c3011c1935c61908c009a2b07dc41f480583ee4312365c021002e3034091421d853e23d46cb8d0707d20ffc2048407071e46c48dd821d018a02d4365829d00ba) (ReplayFast.packedGroup 6 0x40f63be911b20f11ede81e87b6992715b42b383731925134e0d784d2890f14dc332863f054e1cc4395874f0d5a121c6354e6d9cda428280fc639203d422e0ec82a6a11341dc5c4507983b20ab258ec5d120f114e629c85e70b8d284e3318bfe93ef284c2ec85d713ed284e50985db163941e62ea85d313e941de2599069822e41a2839c053013941c60d689e69a4b0bac4f347b99a4a1ee2837c4b320d114ae217852aa0d324147af506585d61ac2821c5d30ba22c8281ec78509293b8e0e582a69d9f3b3c771816d1cc5120624084e4a03f163c32550198e661cd43c286750c12124a80bc5d7081940561e0804f078d4036736913aa003199429b85d121e6154a7ffc53d1fd719143164fe98b962392639c66d18e53f4e747864c9f9b4abc21784169f930b84092488f804a223a438c02510e13eae86a856c9f0b09dc1124f8381de01da7c0c62f0d2e1a227b3c59b13b93d6631f82eb0d253d3632284a49e9719142c54f498cd2449a7a3c2a9227e44ea7a2c43704fe3d120e3c1c7037e159a7a2c22500624aba3eec7dd0ff93d0e25984b715d528f651e82a89e6f189c30d84a49e470d9411946b18d620aa278ec6631b653ad62d1853d1d691e8e2d187a29e0f190c2524eb58c821602753c11716b13a8e2f38af29d43179c5c64e918bce2d4a747c82f0fb539de01982a308fe18b2719c2a90eaa0c5252ec0e514b907be2cd81ee94ab044c52a4e2d803e079a711c023018a0892092c62f024938861669129054d173629c85e70b99386e08b8dff94be42826f1cc71214137661b98dcf83be15aa3eec7dd227536f608b8b5c9b671eac3ed913a9b630ba43ef4dad8cc61eac3ed87729b5306b40bd4da58b1616b26bec1ad15a935e60df81e69aeb17445a545cb8cca17442e54d6f9dc23c5c28d8f1c8b9714dc2e54d058cc618dc6314ccfa44a193a1fec4ff07f9333631f8ccc917b177c45e46af88521aba206c58f0819323e34190d0990308047b3406381be018a3bbc6290eed20de04388368e0f00fc66745898b121c1a63cc1911e451fe62768c8e8feb09b43fc47f381c61fd2285c0e10fe5065e0cb850a98ef13b486e481b80b6206a402c41b100931ae2e88d0497d30bac3e749e5833a27923f2c0ed17d11f3606987e4801f003c3e644d58102021463c8c77010631ac9408c810c42186426a448f84fa123a6b6c6971a9d34c60248e8e9a3b0ad469e4d158cda3ad2634c5790d55316e0408083059908de11b88fe89ab15e42c588f0846f316c33285cf10a21f1c03f808309aa08dc0e9884098b719942e785e111ca31a462d4cd98b46195a622c02d0036079a000d27300020034622477785aa0b6c16f8776989b18a42c34c3981ba1aaa61bc3310711301e21b83388d5731343554bbf887228260ce851491eb015c09148db91b62e742eb8b2a91b7174c2e88b1e916b102c6988f5c90bf03b414e4849a1fe08e43f5483780ba039c5df483581ce30da40dc2390ac606fc0f2481788ea139206cc0d908420f5a403c4f322850d0631683410a8b1514019480586660fac1e9480186160c243c9c2dd21fd01d607783bf00e91d860fe8db08bf319142c045f78bee03342fc4709a32205a21aac3a507ea010406c841d06623f443b191d10eba1de41aa84b508891abe04081910d5e3f42366c331083a306c36491d1070919be02783bd00e914c62eb8550881b18e429a87930c95087629a858f0c961f6c3d887d30cde15420f9c5791f99009602f8025081a087429883a1071e0174366839d1e920e5c7a281f31e7207f408581531e5e04fc404453180be01741c78daf07320e4c6d68da90a6235b402f805d02ea36820edc6c90e12076a34fc691214a193229dc1b5100914860858ca089a73364293448f859e1d8221fc18711690a7e0c3883482a348bc38e8d1c804b05442068025073a0e8414f88f5212614cc206839d0742212214fc151043a009409a840d072e00e41d080f70216017c02e8153100223d414f8ca10a1a204c412881708ce198c277848f0efe448426d84dd08460cdc0c681290db61b8c351876b071a18f429d86ac881705d40b58e7a853f0e3c20683a1072e08740859077100e14c43b6840d07460e7410e80390742031484d8ea7211a345403f833709a61ae434f8c071fd505460a88025043a04d4085805f00ba441c40d4151871e031c05a8461043a009420683a3073a0e5c1d0810b071e017c14f9075094e1404205852102a1102e02f84a7018e030c21f4151941220da012c21d02160544012840a887f32bc28a402582a2009410e8137087e217c453c6970a65217e02e810b00be206e0a98822887f054402e821d026e042c02f84b71942054c4094025843a0544012840c8817328488388a7096212dc46d4025826e0e4c07b810b071e017c02e8153087e373c0c381290dc61dac012840a887f14c402e8d6e88170e4c1c780c7018a0174205881f0af217fc711440b818e02d402e856f071a117419b81751c36100c6be402580be0e4c1c7805d004a005c1c1881f229a191440984ab096e189c411858702d6168c1be8dbc82a30874206810b071e017c02e840b1baa054c0a8841d0706108c71a881f1c62453440388131c3e0d2c40881750806360a0a8c40b00ba0874085805f02a620046ea8151055e384c61c805d043a042c02f81531baa))) (q (q (ReplayFast.packedGroup 6 0x227e21581b512e922563a082c8903b405c40e489389824492447c91d00d1221e96b88870c8623544888663018e030c4478bd11a0e328444f8515021613dc3df836911d2175c8934887a5ae191430e88d5018e030c012889311f2221c3318bd11a0e225428a84f70f7e0da446f85d72319224e96b80251116031c0618bd11a0e328428a810b0f7e0d241b492dd1126297c80f52dda02e238a96bd2d710424b6602f805d0042005c091815288c713d42598462a5af235496b805f00ba008400b81310982048448652d78c86241a96ac13105794b4e1b487be9b2f04cc6cb45c78ba2171a59ac4fd166937662f18dd898cf17446334c9f8bbe327a41bc19d106d1c1e06b8706a5a31a5c29752ab8bc24aaa952c66325494a9e33192a6a167061485947b38d361eca4bac57912ea07ca966c3a7007a01a2965c7110d7e4b26033800503e94b1e14a8293019d4b1608b82a898e331c4325512582223d7a089c4f308ce044c2489125100d4b0e58e92848a4706b427c8522a5832ebc2e98b2ea57f140c3e752bd809e01e295dcf7f055e3ca295bc0870116105295ac08b09d14a062c48e1f250238fa084c61d0c3e042204fc0e7013d4ace29f83610ac94ac62338492a55b0b9c8f352ab8a8207742b35287a50e2b627f6cfed03f238fa8b3c47322cd08ae36c822b0d194aa6286852ea54f19a43328a80a54b199c3348a62a543022487f529581164a5294fc19d05a945f617482c8a2df1b64052916f0da1282e19584e6845745f4505822b0da531560168c54a52b0cfc019490da52a3b844868d9aa52f26cc0f88b40a52b04d46d7813f1e5d04d609981351ba946a613e8224a2df45bc8d452938b8a084a948d2b501494a3e70381fd20114a368858d06a5133dbc1878f5c994b18fc652528785ce2a1a942c2e906254a0e1ed840ea5030e54714527f8256054a93ec0fd087d260e1538983194928d61758a34a4f300e403450df931a0b9c4d04df39be6437c6ee500f833a129a6f9c1f71be5385680781fd1c2925f617582f312f920ae012882a8d3f18dc34f4a3585e628d28f4cfdf03f2381a54ace0903fa402a0cfc12d033d2a365468a95155e12c45604a8da3d212dc2598a8ca4eb0b9c49c4df3a1be37ca90ac2f3144d040e57d84411661040608081030c59483e0ff82011be535266a48f589e63485427a920e8fbb1f7422149f18a2614b2493c1d91e61249649384b709762492493c9f10986249a939c5010a5d49c62558bed094949be3ed872d24db1484154500d83b24032934c0b9016e0c222e3c5370b8d48ce21b9232a4cb16642cd89a4a4c314045f4525f8c6e2e025adc6630cca2d6a92ec2eb0621496e2cd899e95c30d4c57052598a1a31ea845c69b0a65183622983c0899f076431f90bd211648a439a84cf0c19495e8768692a28f190434b9146a4ab1a5c1774ae1869e2b82227c457089e033a927c665249b11cc8c64c6b83b231aa58ac4f1162944ce89985528a8b191431685438a8615128e3c349238d492e18482810b09121e24390bca48b448490652418982252a91fc1b902a3098c0a8523981ca09a48b447878f0e124a91bc353069e2b7a919c08b25113a867508b96a45b1eac3fd8be8a2e330348b88ca0a36746cc2ea85d1142948a66a48be8a44b075c76a50f38cca43ca76ad1331da92db6333866516d917263e385370b9144de89b8b1d8eaa0aa24fbcb1d13ed134e25a84d2a4470094445475b856a1d6a90dc44115c948664698564997b43fc65e82d4a42b48545a15217822a449a90ac4fb162d484e33186651765484621a83e0a41f13dc581520d88ce1f2a1bcc01d00620de25bec66516f93dd62338f749a9335243fd51f783a642f28facb470982253a8f4d1e9154947be1438310a3d312f454451e7862635243a94ff9810e022c05980c11ff1203e012880ea3cb476c169508f8a06179c1e6908ea3c70b5416b808923b5478604482d6a3b70a8415180329f9b3f3420a51d988ea205c274843509320dbc8ebc33f07c1472e318866d054215043164a1d976217545104a1b9436174c2ea89f893f72ebc2ea8a1e8bb7176c2e985d513f5176e50e85db165947261e68538a38f119424c4f238bbe3c8a877cf5905d643ba8e2c1c303c1284e0ec8a1296fb198c3338b7ca387406415451bf83a60a9a8ddc7ab0ea60c521a0c66d00660a841a04a1b9656176c50d51b986de12621f2c33f07c946d62398f06a3672e742ec8a1a8c07449c3018f5ea3630dbc6064b0b9d1e193a276c4f709da2c2a8d6cc9b0de936a627c8da8a35713dc2768b0892e707640eb897292f707640eb897a828f01940a351a7a1fe0b5413e821ea34307f47025191962213c45b1498f8b32263a231c4630c9946363be911b22520aa28c2c475093232bc19f805906f545d610d825ca2e30d240858c6aa2d7074c4e44c6b8f7231aa8b3c64506813cc679882aca28b44fc154514381c214ea89fc10b195d44a6085849a963713e427f8b1aa23f06b446850bf85d642fa889c287217d441e30f8586a1f707648464b3589e613e459a4773a2261dca87cc2eb165134462e88d1118cd14e629c917521a143ce8798c6698ff045c63f50dd8bb2076485e50d18bce18f434850ad835a4192844c4fd2111429630786130b01426e18482d6a11b074c4da5079a1a612523d0c7a10ed1) (ReplayFast.packedGroup 6 0x78c34286831a621d2c12d52fb8d7a04c41c783bd25ea053467f8d091a06147c20e84c71fa2463c3c452f58c1e185425552f38c1e1854971c9711915301669881751809318633e85330a2e41ec318862f25c6318469885b502ea3082630c6bd026241ec1c783bf098e344c3c4814d2346365c63052e38c6218bc65183bf0b694b2e0eb8a008d7b18bc35e8141057a322a8e2c6310c662cfc0eb89b28d7b18cc08b894a8c0b183c30a84a488e31af492443358bb2181200ac33508e20052882c67d220a033a739c67d17aa0a047395193836a462613281f48e0b1e44382516f880a0dfa83ec3c5078e41f48a4c40918a13d4629a8f50a267144c29750f38ba243ca638c63b18e144162888e72a1d743ac33e852f0a66144c8545101896612ec4ab50eda5c62e2245bc62f0c66045c45b50918c2e1a1484850eb8c1e18548a45091a5421aca83dc11720f541f607580e7078d41ee318863320f62d2c31786330b362d7283dc6331371402e33e84590a65138e27e9126868b0d1427192ae8c0b07643024fd784360b62051c05101453e9e2f085669bd33e9c8758de89f4f07f40fc8fd69f1b19ec33c825722dd223e6278203111d3e263198f7d8cd61a2204fc049013d3dce948833f01493d5e2398ca1093201645f84dc59942016424c42c785e60b1a6dccf571b7237127b6c23101ae44027b1c5df0ad93d5e0ba8dc4959f15d48124a2f959e0bcc5174c69885631a27a9c18901c61b5a79fc27f04493c9e7938fe103ee402a793c1fb03fe3f3a78fd0ed11a13b7627e87aa9db73b6c83d857921213b6e2ba857320f93a162ba85791e3d39d673a817102d63a1273ace7502ea3d5a738ce711cad3b1e72e8ecd02da3b82740cec702da3b6a738cedd02da3b226e3ce551cae10ac0da8331072625d26e2ce8102d639c26dcc1711ea5367e6dc8d9f13bd36e66dc89d10b1e275a6e0c2f31a6936e62ca859b173536d602691c49b3f2e8c2c88baa98af16745d141db807e08c40ed8706989f00ec97f47278e021c9a5eed105028a04e479f478d83fa4b2a381c1c3189d0c960a58bec851f38ac26b8e248057328401592f302da17a43c6838f21161a6c18686330a5e10c4147832505ba377c17e832d0e9a101c06a85171b3e0a7c0c381b10dfe1bf43508703080e10c46db91d70bfa370462b8dc6864b1e34979816d00560c9418b8db902da3e9c899488f9a2e0a2a192c69b0a5e18cc845878d25e605b42f4802b064a1a22381c059071e00dc3818dc50742157c7b1837b0062464a381c03700ce07f47b64325880e0674218838f061602e422e429fa5f6370c09c8f28851f0c64447402b8f1a0e3c845816d25e61a6c01583250a5e10c46b6828f1b8a3dca147c0f123121172015c69b0a5e328434d863321161e341c792f302da17a42188bdd06520164170830d0a2e3e24015828f17e23c9c1578f7c851f016406a8dc50ac64c0c08e81310296367c14f8187000606c437f87030d421ca47b183a11b6e36d46dd8231051d3d8e6e18f6f25fe3d92015c059004a0e3c06a830d06f600c4015802f25ea047409882b50296367c0c381b10dfe1a847b185b51b893e2602c878d071e4bcc0b6830d06de4c1408e82b50b6a37146df8f89076a3e1a6e2cf8d07420e7c6e24f8d9b860e8c7c653058a2e4c0e07a80ff053f367c14f81390276370a14fc0d5053e367a7b1cdbf1ec63db401b92ff8406019a6cfcd9f1e520e847934bdd8642223e344840717b91e3697f86870d36328402c816d01aa4bcc186851709061e34981888f06520cb43a68d9f1e524bf4792d3050d7d223e28b830d01aa4bcc650805926061e3497f868702da223c97e86bf061a1c040d88189260e0c6c7925307a60e3de2447c69b111e0c6c6dc488f864e2fc46cf478d99424bcc18685170906061c093805902da0354981878d111d4bfe650805925e60c3428b930325fd4c1e24193058f1e131a981c16d0262047407f92fb111d4bfe34d80d525e605b465086330bd21a2402c830d0a2e120c97f92fd0d7e1c043c781b10312061c98184c722654c0e18b8f2597e23c9297fc69b01aa4bcc0b686330bd21a2418685170906370c97f81890f1b06c437f878d098d4c0619b8423070d4bfe6dd83171b714bf601b8068a5f7051409d8d9e911f03546e18f29006e061c09c888f03614be605b80cb08b9475e21791d6a5ef078c6c652f580b600cc1b081e887cf06dc11483e6a5e71a6c8a78532a5e306d40fa441581de0efc2308d3108b610bc20a52ef8a7a168c2b352ed8096440a975c04b02414ba6389838725cf0034009833ca19f433c56181a9127d433e0d681a712b12f3e13d92a3219d14ae1cc8bce8a1f143c29584eaa26705b47bc4605a3d6181489941e980b607a2972c6970f814b8e1798a64a5c311fc25552dfa3e60b2296ec6970cad448e89184dca45f017c8f149838c7e260a916c5790ae640fa61cc265187126564ca91c993b2410e2e989ac932b48b44c8899d132a47244cd4ebd8c7e3af43e74b2da0862e7c2eb8b2c87a70cdc2118085031a1b5c91d82b123ba0f4c0b2922e8d530ccc02386a88d1703bc02e819d0d154926211924887bf03ac2178403013a007c1ef52d7912a1d4a8a0c0dd00d5449664e82c8a02f18ac16a491d81b60002488c4f520dd23e68a088e9a2560aa246ac2e70591)) (q (ReplayFast.packedGroup 6 0x23c0c6890a841f399475f420b9cfa3d3c0b88ed0831b063405f80bd0b1a080410588270612022416d82d70c3e2032105c201031a20a405f80bd05860b9c18088bb021620a42c682a90e56428c4258f590bca15cc2c2883a831b0f2c05e80c1017e163404380270032022432c88010c3e213c45282b50c020474100883d109620ec40585e702223b3a0b0c42305e105768e89248812305740b09186811f1634273808f1a8a023c04880890b1a06341e5879305b20c6c429861f114a23da0c6d0b1011d024605f80b30032466c14e858d0eb6242a047c58d011e0244105818c841b11a4738420b817e02f4059801923360c243ad88f703e2211a0c6c091010e214c41d81ff1aee36dc0b68dca8123023c2c680bf017a02244278800811f08b4045808700fa02242c6808f0656133c481888110aa1ddc3598869051e0b9c6dd8ded1af6383c6fa8da7041a082c10780d708460cdc0c680fd07a602448c34855845a240c33280890b1a23dc430886905b60b5c3c9862b0c521a1c42a92b50ace175446681cb09e642f2430c575051d133e116832b099e23cc429c0bf018218042ba90ea899f030405f85fd1d690a3e0448def051e36fa195c85310fe163443388610f82030405f8087011219fc340825b0bfa3ad448782e901120cac47984cf1201219e2c6886710c3022416b87930d0e1a04430487f811e21fa430c0190052078465b4853811e214c440408f810e022432c808f0bc20b8412d4853908e18c42c6830d10c221a4173885290c3345404482db0f260ae4315861f1b6a3c9a429c30d0b1a139c47b82b9159d139e06080bf0bfa1612116c22d09ce242a427c61f18991dde2c2808905b61ddc883484d9c96153c72a44e79a2a02fc05e80b300320224014858d23361d6c184829d10c22314426861f10a60b6c52281e709ce39fa426c58d118a022c04392dd109e213432b4861818202f4045864325ba282a429c08b0c3a13ac32080870b1a197c86c884d909a19fc20992b707763fe2426c5f711e62274045890f11b2240484788ca899f179c7fe422d90a608b405f80bd0b1a35fc2ba88e111ee23f447685d10a6e36ac3158861099e0c2434c8656899f198c3c98659109a21e495a84cf1181218605f80bd061621826d5c0bf017a022440082db10c135fe30f80bf017a022440082db10c215d447648618d6602fc06080890c0235fc6d5857511fa0bcc4304dab9bda171470b4d7f8116383c1578daa90a7214c4854d73a3a20e1a473c76b1ea5231606080bd25ca1452429c58d0c82213e06080bf2211203634086568cb3022432c479381120b7c16b465985ba0b5a273c08701120954195c8531202082c433422d91ce08b4485428f858a3832116cdbf011237bc0458e250dce030405f80bd0b1a190411686590d2e17f41958e2f051e139c462422d8c8215bc044858d0b0e18a41168793101908b6014801920f602246f781fb045a477c1db422d811237bc0dc8dbf010e35fc05f80bd045a213c3fa82c31ae5239e84888e70b22210a462c5c5118943ae2b98e2ea12320ec00c802903f641ee0f38de09927177c6494e8f8b36075c747913aa017177c2b24d8186de360464f4f258cca174c27f87aa9ce717449124e2384ba097c7118d2e96cb13e427e8a50954b13e45524a4f89e613f45274a5b89e613e452d4ab389f213cc5594b1585be478a276c4ed162a2d926e7c5e106ea373a65dc25d191f03a404e4bb78a82077464f4b6b85d2495c9424b55821e0aa2571c2e925ae4a12507c67d0a6526ee91a87cc92e7185c34286830112021c950825b011d25c630b86850052022400c80872542323c04740df81be0374676496f84320b4a454c63b23d51e4602d8b6b06f91af64b9916b141d147608b851c8d6b075c3ef451d8d7a042c3c8815302b641ec4b886b50a3a185430784a50a0218bc31989bb0c622d340eb812d21220ae402f812711520b9475e8b609153185430784a50c5e18cc4dd86130d0a19f419488a91e9607c45aa48a98c6210e413d92c70e16078c65d851f1905147635e810b0f22054c848862f02b60ae483d89710d6a017c09386310c26183c342867d0c66185425e863b0c961f6c3ec872d0e6e0acc1728329054e04b425288a90a3a25bc9638431087235d47a58ae30b5a0f1a4b7c8a90c6218cc965896e8a3b19f434283290c26183c319851d13fe162c21c92c7140927fe318862f0b5922a6318863321f514765db851d19451ad602f81270c62184c30786850cfa18bc319861511522d1459f812d094a0ae431d86b505664a5c1728f4b065210e4963833513fd318619482b892e3145c318862f12e216d43c886bd026241ec6518bf51a8e00e406d83a11e4a01a24b8c6bd02161e440a990910c5e056c15c867d0a5e066c28b805f026241ec1c7900b21d6131c3c786bf12e2328c5fa803901b601a24b8c6310c261a1433e862f0b5a25c41948c4b84f63d2a4b8c6310c26183c3178e731b491e4635e907b0c1e185498186bd0f22122c3078615180a0ef44b88cfe8f231af4307861525c631843c891c50d7a41ec28f92f5029a344c68483bf180b18c431785b48f231af4098907b25e64bec6618cad029a312c6cb86e30f2230141c783bf098e147c65d52fb8d7a41ec307861525f64c0e4b88d12a5f74bfc39f92faa5ff18c402681e7037e) (q (ReplayFast.packedGroup 6 0xf8e01e8e5481871bf406141a587222f2a061c0c31cb60f8c7228e490336397c28d8e5d0a5a06941cc812d12811bf60618e5b083a0f8c7228e470102060c72480e30332394c13891d523a2032c064838f07164ae42b785ff1cc506961f18e450336397c0cc8e530186396c20e81a487c7397472480c31cb6038c3bd8844818702dc37e8d6b1c920f8c730884d1c9e030c0fd8e511c960a0c5f08e5d11ce39143b390f71089030e7248e5d01861b8c7078e45108b04ec4224e0f909a393c37e8d6b1ca2383c1f18e6103322f847298e4b04e206d43cf81f49c1f1c54061c76b0186239e1f18e610dfa35ac1c783bb1cae39542ba8c36909b0f8c7308e49030607fc13280e1109a0e3c72b85751c1e4ba2426c3e31cc207fc061c6fd1ad602dc03b801f00360a0c1f18e61229e213406180bd25f2324c4e843e38dfa35ac7248bfd17f60f8c727826501c2239a1f1c3bf019602dc064829b180211841f192f891cf1bf46b583bf016e239c6f7c13100f5239e6f78e5f067a123c37e8d6b077e060c1ee90f711ce211472248e7816e239a717c14d00f5211666a818302511bf672b86fd1ca6391c0408e4901b6067472f81991c8a33547178183019210a461e884522fe43dc727826b0d7e39349358e651c951bf60c180c904e20abc722819b1c8e397c724808101b637ac73e8e4f1d2a39c437e8e7e9ce3060c7384e95861a300273ecdeb055e391472480db0336397c0c1830f1cfa39fe0d885191cb939f61578e451c92036c72380810336397c13881830dfa39c619e87589ccb08e460c4e2f833233d2712c3ff08b9385e6f5806c9c1f10a472f8def833606746f6cda71c89313e06e8c4e92d739347258e4f04aa08a44b54a2b9456466a337c199201d0cf62148e56834b39746f58d6b1c92391c0408131016e466c0268e4b030609c40da866f1cc207ec6f681a5067937b605b8e5d1c92391c138866f1cc21e7e2ba8e568d5f1e7c3b3466f828a35ac098866f1caa01ec1df8e571cb6038c3574deb9cba05147244de98856395a6eec23905351dee460877b0dc5376e20e877923a23f422d0ce55066216826e6c7150ed630da6dfc1f925e136ee6db81b09b73107472b4db7826204e40978e449b6b03bc1418e4b03ee36ae7288e4f181e369e1578e529b3b006404580b3011e39647308077077e396c0ae8e569b0b017407680ce9acb020c13691d49a1709941358e4f1a1639320aec5c301c605743bc88c11cb925d621c84371cbe39640428e4903161f268ea91d10b8649223d2c3870aea39823d0c31b1ca117d61df807a8893039422445c3873239721ecc22907b116862b88e55109a0e543d287a10b410d1621a834485db020c2e142d1810602147268e59085e335a002c0ef000a0e3c1414005800a002e0708e48800b1cfc7308273085615e46bf8d650f9217d439280ef00ba0a14974829103060bb4729800b000a397c4ba8431066e335c1688e589aff07fc0fb81fd1cc2392c6b58d7b0e7e396a6bdc5790856039472e8e4911820e646bbcd150ef135962bc842b23a230fc1c3801303e53516072827303fa1dc61ce8c6885a3393c726826b05a235ac06e8c69072e3954345c3ff23ad0b46726826b037215e40fa87150e7e39843b592b9073e3972146c43123fd002e2168d450ee100162b981ff011e09940d9800b000a06e4726827d043e089c1468e470e4a1a840358d6b0d16397c216819105a11a2e13e868b1cb6108452292388ee315cc0ff82d1091f020472342d184ca0cf429d9169036606e472582271c9a123c3b882d1234d35160c58e489a2b47441c54075833232dc097801b1cba0e641d0839f1cb635ac03a8e60996f39440a68c819ad631361d08e5c959f06147234a9581b6392253dce47148b061472447e58fca39840fd8e4b17c239423f2c7e51cad28be07688e7945601ea3f2cc231caa03b404182730af210ac1988e491ca21f940a68e5300f60e3c1df838711ce396a515c14d1ca115fe2bc833108560e322bec57f0af91d568f78755237d282e5058e1f073a41d2505c391072e38d24f7cdb91d8526064de82e9130127ae51782e714f5278e56582e714e9265e17582f31459253e1758a2e923324644f182f313dd246617582e713d5245e0a0813b1d65243e93a893e92033ebc6e6813d1e5523f651a928691e728d4175921509660bcc51548ed827a050c0a28eac91c3045c4a748d987da3c2a1f5c3eb1e260fbc72d43eb87ea0fac72c48cba1ee1aa2462c07310d321a468648c1883a147c1cc8448917732fc28e8c28916b016c1bf48a581a6359244ec051024521fe02a86310c6621fa440c059024521fe19f916e90d31474617486797de218628e8bbc90ab462c004928a90a7214c7f081f91c11214e10081fb1bb9212e425820103fe35da425ce9503fa3612423d20f1529210e64090e51bad20f60fd82011bd520ee41d81a9034e265a41dc919035a245a414cefb03fe07f46ce480d9bd207fc6f4880d0402376a413ca5905ce2ac2406c1fb1bd1202e0768793809e01da3bbc0ed00f507a61be803103d11d6e00e803106f9139e08b912689c711cc7f5408f8b1a139c04788430b2a23ca267c1cb17fd11a608b84e28613177c18443d3916a3b1a195c369198d0c261b792b685e33c7c5f4428f86d23032116c16f23cd063627c9070811f) (ReplayFast.packedGroup 6 0x65e72c84231cad05a61408da6821315e46bf81078e264b9c1c6407580ea042497040a9830e392203ace5700ea065c73181f304fe39340dc80a9003602e413d8e4f052e07d42ba8e611c8e0a0472982c50016041416d8a7b0102041c07a802d17fa2fec4b5821702d21bb4375871d07ba1fd421482271cbe07942518bba842f006c03a80b9032e398c13d8e4f052e09fc72681f31ca206e405481f5059e35ac0058a7b1c8e020426682170d7648ec211841d0706396472d8a2f21820f8a10bc4cd00ea065c731827b0502041413f82db1c8e394c72682c5003602e4727829712d607cc72881b9015207d42ba8e61059e35ac066802f005a47743ae87f5042e089c0f292af0a92158c72c8e55066e0f341cb803d06ad0b3e0a6919a852f07f45158d6a83e701d40cb8e631c8e0a04729827f1c9a0b1413d8e4f001629ec0668081015203d4017870d187e466438891d4832f0a5c3868075032e393c72382771c9a06e453d8081015237a491d8e5703e61f943d242979c8e01d40cb8e4f04f2394c13b8e4d058a06e453d80cd015203d401791dd2332085c0b485c50ddd065e0cb8d7f1cad09f62858e52843f0ed472e41979bd2002c53d80751c8e0204054921d0e5245e40cb8e530a1639220cbc27d1c9a06e40f98e5680eb392414b8e631bd2391c0c28e47010202a401380210186087c06780d107ba1bac03a8e59032e394c07a802f06160b0c0b484cd255d01d672b82971cc615e403a4297843e17f203ac297004e0084061821f019e03440cb8e531c8e02a42118a4500ea4ba214bce57004e0084061821f019e065c72982971cc635fc7278e51063649a214bc027043e1ba47308107020a2ff45fd857d0bfd087e0cb8e531c8e020408280a9004e02ec20c82cf043e0bb472b82971cc615ec21c84370b86396a14bcd7f1c9e39445f2831b05b20a5a176ce5709ae396c167821f1c9a1064723808101520bb47318439086e170e72f8e5903221f22176c1b90832391c05481f30af21c54176876b0322170c72f8337086a396226bc2cf043e393420c80bb032e394c72380a9004e15ec2188e571cc6397c2bc819105d90b3e0cb8e53020e1bf41678e5b1cc610c42178e5709d61abc26b87a5952a35aa26bce470dfa396c2178e590862397c26b8e631c92038472787a50b4216123d2ce570af226fa357cd7f1c9e15fe6078e50843f29ec20c80bb032e394c723808101520f7490e91d50dd645e48e8821f1cc615fc2178e571cb615e42e1801303e635fc72787a10539170e20c85c3070d15fe7238081015210641ee86eb043e398c8ea91d1032e394c72c8e570af20cdc03a8386856337ac100806c843f03d40168439086e397c72c82b118f1065e723810501ea00b417281970afe1bac3578439086e397c72c8c79058a087a357c57f0dd6065c1678e4705ca041c0828027005a2ff45fd86af0ade15f472b8e610dd2087c0c780a901ea00bc16282ed0e2305a421186ef899a4abc72c46e9818607fc1008e4f1b0a35aa357c5ff032d15fe0cb82cf1c8e063c04080a907ba36e408281971c8e063c04080a9059e0f74013802101861064067833d1cbe1c44172802d1cb61c2c0778e4f1ad607f42ff856f076e087a167c021004e030c06886fd019e10cc72d41979c8e008401380c31cc60b3c06886fd019e396c218842f1cae397c72c84d7032d087e10f8e4c832f346c3578196859f398c723818f010202a46f491d523a204ac72b857f257239541c792bd1901087e1128ff5043d0ac61618224815309841398e630bfa09c4729826101860c2c1398e63086e396472b83370872397c0108d0b1cb609ac72682651c9e09c472980af015203d4017801b004e0b0c8ed82cf1c8e135c63c86e90dde474415888051caa212472581b50d4a00ec6b58c230b861e92685c2731cc6030c2198d0a8ef71dec0344be19c9a020c35c8a7b0eb11c5e35c918f071e0ee472b8e5506622f8472681b90e2e09ec7318c198856470238bcbe11c9a303c72986b90e2e30641138c038fea391a5f0c2771cc928be0fe91408fe7395c1c78e5d1bb61fca4d1ce551cae0cc420e808b071e1bf406184351346398c7248a2f00ba03b46c28d2f04f239347298579031235cc6b24a2f887a0f0a4d1c435087a030c13d8d850785239e07692428b4339241df80f1018601746ce896d1cc6308c72a873f1c9606d472b85a1145e239a2d0c5a103e525b613d9206928307dc0ff8e4b0e7e398244fce49108b036c0a280688b43473c2bf428d84de4a4a114ce5d01de10c472b8e4900ba030c1148e61011e0e7c067889f1c9e03842d0828d04fe394c7268189061e21142ba83b70e221c0460181b08b43393c73080ef1cae398c8a782831c9608142d0489f80ba10c407780c31cc2023c0678e5704f63a142c28845134508a607784311cae392402e80c30e7e392c1148e4f1a5e308c7268d9d1caa033c198839304f6398c44f87e511cf36d47224229a29e1cfc07784311cae01740618e5506620e4c4738e590116033c72882651c9203841428e4b1c5e39140c380090856398c13f8e4d04aa07dc114400980120e12473ce571caa0e4c1328e4901c203bc04284231ca238bc722818710a908a6114896c909b030c13082691b0a393a422c1fb03fe392c3a58e4e8ef70ec472e46fd81c63922061c0c31cad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2472480f11cb603440028d6b1cba0ec40a2806c8013395c7278265000a35ac0fe80090d72463c8ce80a90016018c0fa80130711002e00280f3000d00260028d6b1c9e07f400380d100ea030c0978131196e01b2003ce57001202b40034009801a396c031800904ca00146b581fd0016313435540638af20572003c06300be041c21180071cb1041e0068e5b001209940028d6b03fa002c083810902bb15d40b48e62800f003472d80051ad6030c8db8c4d001a396c0048265000a35ac0fe800b18d2398c0b4827f0aea39341db8715233a1dac35c8389000e28ba031c00d1cb6018c0ae8e6302d2163471d8d7082bb0024132800b02b9018e00482650016018c731815d88560422031c00d1cb6002413280051ad607f400581690aea0e8c4318e59180e39341db919d0d7233d4036400d801209940028d6b03fa002c0618d4503ca0e7420e8e630d5615bc0068e4d011209fc067805f1c8a018c401898680c7064c7298195148e397a006c083083a00146b5839d001209940fe800b14f6261a004ce4f001a00247308bfd17f6395c10f806302d2398c0cb822908ba08f40f983e9085600146b582771c9a057420084071cb239542e2839707aa4b3c1c3423d866e0cc472c823d1ca908a61dc8e55066200146b583b91caa00f472e838f08560e1c3b586c3113d065e0048e6100c6087c72b80051ad608a472c823d1caa0e5c72b80091cc2087c03182291cb208f472a833102d2398c215800d000a35ac1c391d10afe0a747298e4904ee036c0cb423d87723892114ce570012018c0b48e630856003419b80a9070e1d8c8ee829d053209dc1138e4d03720a32054c0051901018e10f8e57001a030c72d82291cb209b47268d2f047a017c72280051ad602a40318271049509b672b800d000a35ac72d82291cb209ac53d80628453395c72d841d000a35ac1ce86fd043e0034114823d1c9a0a7413c8e5314f634546b2423d818643846974229843e030c0458e570452398c13d80cf00be3914728831b1b4d08a620e80051ad60e7437e800d00ea030c139823d03f2392c728831b1c92394c0c482291c9a2f846b291d1070e001c6db806884971e84729423d800a35ac37e8770843f033414d8419019a00146b58227043e0a7411e824b1c9a392c04181b71ca20c6c7248e5301b60624136921d0e3a300a10fc0cd053a05765fe8bfb17ee3942057c47100d500362b78e570af217dc73140098f3e3944004800d018a490a006c05f1bd900260028d6b0402002473180051ad6030c0068d2f1c9a1e941db919d0d72385c002821f1ad5003613980051ad610640068e5707461aaa006c0050f49002604780c304f6033c061808f015e396c0028d6b086e396472b929b0ed61b0c1d986fd000a0ac46b540059cae0024730808f000a02e405d80ed01de1ba47278e5b05860032002ce57001239842ba80051cc6023c724805d0186057414b8e4e82bb001473180091cc2023c02e80c302ba033c21981e51cb505760048e6103fe395c2ba80051cc6392413f82811c9a394c0ae83b6852f02bc13d82cf053a396c0678e59061a1bf420e839b08720cdc72f83870316146c3b391d10e021de40d8844502620fb413ec04f2335057661f87250a1500160048e61000a15c472b4005801239840ae8e5b229e39740028e4b03f6371a002c15d1cb6395c21580091cc2453c72a839506620e1c3b4917901de001472782291c9a0edc3f28e511c8a0abc729827911cd08a613b8ddc82bb397472b80091cc20e6c37e842b1c9235dc460400d84ca10741cd857508921de48e88c3f1785002672b80091c9e09941148e5b0dfa392414b8e451cba10740c3813b07320574006885482bb04ec1cc827c801339246ce815d0012398a0aec2291cb6392406182cf1cae057472c4009984639540768e491b3a0bb46f78e570452396c72e83a508421bf472482971c8a061c0ae833100120b4425342ed984639541148e5b1c92395c3f9815d1cbe268c72c42d19cb210d44264229852e03bc1df8def04510b3e21b827b1b090b0e724851f1cb90a5e728807501860534097427d830e002210bc41d072228e20f2ce5704ca1bf420c8d7b12ea398a0cbce4d031235920b4c1971cba395c2b7816901de35ac0f28e4f03fa0994724800b028a085c0368c390d820cf439482911cbe0c3418789e51ca5065e0b4843307a105a672e8e611ca207947278297058635ac1328e490016051410b806d0d7e1b043808729032e0ee472a803d04fa142c72982cf159e05a2167c05f02a620220b4c4330186033c1688169232d09f6140827c832f002c21980c308c220b44158517019e0a047298189032d0b0e1df807b1c5e04c4114c229094d0a5e0fe89411ad5085e1d08e5683cb39842198bfd17f603c413d8c3503ca11740f9ce5101e230045fb85e3053507962d08d6b0ade0e3c1dc8e5d1caa00f47288c0f1c92394c42282710d721c5c8ce8dbf1c95065e18781b0815f03c44b640a79c9235ac05780a71b5502be0b480c3015e09ec38541698116065a053c1690272029c056807501860abc0fe80251ca601b44f286bf061a0c2c3808cd51c8e0b0c6dd851703c902be7248d6b1c9e05a409c80a7015a02bc03a80c3055e394c4f2830b061a0b0c66a8e4703ca145c6dd8a470e0215bc3c641e5815a2efc26687090fcd) (ReplayFast.packedGroup 6 0x2d7a3e4d19b07891e865ca84b516b91aae3558ad5176a2a0c3d08b5c8f4b035c1eb47a1822e4b0a3cfc1ad168d133621684cc8ef746b4200440594b2135c54342c3822e044449a423f880a0b7c170823f14664964161875d822e295a161ca6b215a2a1211fc2e1080a0b0c3bd8ad7047e0bcc54b8c7b022e1404031c063055108fe170877b15ae0bcc23d823f0c3638ec3d284a4847f101416f82e106061d743bd8ad705e61a0492c87a10d0e1e7c6648365057215ac2fb823f205a3fcc2dd8ad08f3f101416f82e106061dec56b82f324b211ec3cf8643094a12ac3d2c501024e3af23d0c2e10d0219147918cd90f3f0ae4546902a8f1b04ac71d477b98f6140414b850d0ef62e5a14bc29717d11dee1738c7b0a021014113873b16be1dc60d681170d611d7617082270eb91da69628a528ebb1d743b1cbb10ba22e923aec71505621cee5f487fb0ffa1ffc396873b0eae0a9c1758ca521e20c4c1548d9701c207dc38ec2650e2f4734370440588f61a0438984048e2b2b1c376c5d115a1101617082b90dda0b8416f91d90d023b141818bd108f6328424c92a90216101469486e90ba21c5438b871d0c7612f47af471d946a2eca38bcb9313963a3c5c8471595220bac57b46ed88f61c5c65784e902161a049548c0d06b21c543e091d905860b7c17086ed0e3a293451290ad14851c7616182e10e3a2a6c59192c3035a2c4238ec2a90e6a1f8c161847b0ba2407c9088f4d16491c5e8ec91851d891c5634082e105be0b0c2c6847b195e4aa408587130e221bb2389c6430f5e3d5c25547118c7646f2376ca4b153e2c643768b328e1b314412a470185d62afa377c957035a24f2355cd7d17290b0e23d84e90d560b0c1f4849906c2484463d450785c20ae21f9c61f09550b0e28382e105be174c355870114fa1c343408cc907d2116c1f982c316861bbc57543f3955a1bbc54942c385860fcc181906305d21bbc57d43f387e60282161c673243606b429387ad05862d7a386c6810a0e2d64664870d15262bac08b81ad25862bea386c6430cae168c25889cd0e1307c45c6470185be1a04380870914ae2a0c25992a914d51c2638082e10d021c245ae8ad5022e2ed496181ad25522e52384c2e10e1212cc63d85010a1a2afc5cb811711d24602384c47b05c22ab45af89b90e120ba4280850d23022d0c3ff875722591c267a6870a8e031c042e987088e1707c45a947099c362d62380c3e925811bf65a5906917451bbe1a580a08ddb06b496146eba1122d3a374c99713c51aae17085d70d5631ec28686cd958e2e945a58b850d7706b408b90648d5f221c88546ab8d024aa463d85010bae0b84657810b0d562e14657810b05c22b1c16f81ad258629c2355c5d70ce62b2c5c481ad05521ccc37c87a903020fdc29246398232046c01944e38c66138a30ec66d1f1917fe27e8c6e834b10740d2422ba32a08aa2e4c0d325f9170e0a492ec8b4311cc6e2457f81d645222bec63322cd15ee3318d24890f198c243457187221b32298c5d11da9142e2109238843b18e410e45078d024aa209ac137026913662778f7489af13f483b44cd8a0e31d21bdc0572279015602a833f080a0dea18fc0d71b450c6618c831e815b02b450583a107320e4c70e40ad815a13341d583a51c4d133683583b11c3102b6056906c864b0c943d744af8a9216b2247c641115911c609384ae889317943ee4447835a0bc2222c11b06d61272219c359093110a629e8c9e8833191423984a4880f178c63940ad815a41fa201c5a70edd100608b84fd02f50fb60b28b8287cf2eac2f38bae87c710cc23043d583ee3db21e8c11715610ede04191fa872b143460f868b0a590e3625580ff24e10e2e3dc8cca870f0c0c815433d8a6a0422192c4731942126402c837b005e129419284aa85db18ec91342d183ae42f2167c41d088d0b0e3ab9284852f1fec3ff872d0e821d5c14b82a88563140463d4297a50a0a360b5917c84ff2f44512427b8f820ae2138d23715ca0d3458140f381e6151c88c8ec084db0d947b14005884e0012125c02d00620de4649837c847b1a6c6ef42358d0214ba114c0e1061e0b141f3421f884a33ca0b0c08502c107d628884a683e73264403409d80a20272083c1d7020e0ab20f2c1e503ee07e46e541e59f2207f46e44197809a01e20b4c5d10b91057641e8fef03f2390a084c3530a61041e76c855481e700bc00f811c8187114c20b40ad94160e9c71440a981e2435a053cbdd1201028627e811720f101d611a84d9054d01b630e8c9480c744ac3e7401381d6026a006c6330d11002e443928c801310141f24007921e0bac179892e800b0ccc66e400388060282000ce510002001400182711ca60994727831b02a60ada001c0031cae00047228005083a10ac2148e5b1cc6029c72f4003800200146b58cf50006123c0008e45000e39240c380d1000a1fb46b540038002391400380d1000a35ac0fe8e4f01e2396c7248139030e123c3ac86b90012000c8c54009800e0344002877b1ad500060028d6b1c9200040a28e5c8003395c005918f000e00240788e5b01a200146b5839d083a4ae4924838b1cc639642b78c071c9a09ac000400b8d72001c0048e4901e2396c06880051ad6002c10081f91cc2392c72e83b1028a4b3472a881b1c9a09ac72b841d000329ec000400b800e)) (q (ReplayFast.packedGroup 6 0x3e747cb8fa31f760ccc21181b701ba461a0afc09102a2057c0bc816b1baa0534797417982160244340812702a60f4c0b0c83505de34c20afc131043a057c12c90f702c205e40a78d83048a09446f881b71bcd05e6000824504a23bcc0db8ef082c3057c07e808102f2053c0b041799b060f7c128857f1c62379c3548e1e82c302041e983df04a215fc78a8ef10d523c320a8c10d0122089c69f816d02a1057e0af814b029e36ba0afcebb029a366a0a8c08d07a604c40a5814f1e5e375412c86db21ee1b1c35f87cd0b920fa41c781511f760e5c7df4151a21e2202086c09105c230342bf810d1eae350c7bc410d994204340a78f79181a3284086814f0afe3a6c650814f1a7d043e06990cc821b056434084730e260ae2048c21d0d02089c0af8663012216846508c0d023a042c07a80ff021a3ca429990c1016215fc7c58dc31cf63d7401b87e702f21b6c36382b101a9043604882e10d023034299857f08e61c4c15d8d42812308743408227023e08d42898511052e017c0868ecd1e22020429983d31dc20f7c1228251049a15fc0c28f151de63bc477c8f0d08460cdc13181b7008e03840488150821b0b7c161829f02ca3e1c16f82c3053e059440a811f05c21a0429983d307be0914128824d01d6033c1308f5d1f163dbc7b58f6501c2010c0db810f034204340b0410f822e043c49d81a302c10a7e0888117128d0a5e16f82e10606047c1e9824504a2093414b92bb02d63cbc1578fb2852f3b847668f051de23bcc77c81f70451057e340852f043a0b7c1708681044e14cc0af8297053e254c0b28405181a047c3558ecc880b254c27992a5218202c42bf8f8b1b86102c1e98e7b00b2047407a80ff1e521f9c36d86c70f9a0ac61f89126853f069c0888abb02ca3b3408f847309321684058811d01fe0a7a14bc15f05be08741708f5d02ca2aec173840482bf1a04299821d05be144c1708227146e24e453181a702223d74770815f023e11cc24c90c1016215fc7e18dd51d16034c01b829705620f34540440586063eca158c86f10d629341eb8261089d0a5e2118fbe851b13cc8d6817a847f03bc2fa422fa1a620ca116c111022e253210ec681255208b410e823f0fca08ba116c21d05c20b7c11f822d051a08bc14b8645157e0bac331847b0562299c8c684ff148612648dc8349081a2992158c49505620aa4961872b02de4b7a158c17702e62b8a10ec2e105be08fc116828d045e0a5c3228635043a29bc5618b8f092a0b9c58d8bd115da164c8de817718e1087614682e105be191423d823f045a18d41178297056227ac44384f9231a224c304890f1942126408584e90232046c1a491bd252a08742c692ab0dd10ac61588a3709f219a48c642b1860606b4648818c852f0a5c5cc8ad9150e13e40d687ec852f10145368ac105620a5a202c66309f24932117c28d0c6a08b417082df047e101411784f9088e0ac434a44478cc628d44798cf8880b0b7c170822d047e08bc3318469051a191494b428d845a0b8416f823f088e153c117c539045e29bc1468b46845f101433484f90f561d4c63f8ab114b21e7c11746ab822223822a7c447045a0b8416f823f0a9e1aac8678caf02161abc3f88a6f05521ff6396875305ce0c4a3f8c4f90c0613047a489388d5f2b0c49f84f90982180a355c2e105be08fc1168ec508f6139422386850cf6328408c811b0d5e126408592951a3e070c3558ac3146e13e47a447ed8cd20b9c4f346ab85be1aac537866905520b9c893872b0e5a47cc3a982c902de0c4a355c2e109f206b48d68181011a095414291bb057232322a7cb99150e13e424ac6690d55111e23d84e5045a0b8416f823f092a153c3f687f10a02111a3f8c501052e29b23f6cac10fcb198c27c86ab8efa446c8a2454f85c20b7c11686aa892b198c170823f0d0e1f943fe87ed0efa446c3c187f11b5a16345568117092a0aac1a481cb0a9e15b456347f185c21f943fe87f109662ab23fed13f0fe213e4331823f224d1fc61708abf0fcb1fc427c847b09ca14043fe918105d21f943fd87ff0e5a1d5c154816b06251ff616f8a6a8fe311ec272823f0a020bac3f847e5a302487c8be46cd88f612a229cca8716c20a36334846881ab035404a422da4b20b8416f823f045a0a3434085390d9a296416f86810a722d9411f86630cea1d5c1708a27223e2942366c28d14661a0429c828d16ca11ec2348117235a198c5268a6f055206b4399901903021ea41fa888909c90a3634086690a723cc43f48675224e47cc3ab8469051a2ab229cc47b0e250a36117828d0f3d08be9428827062508b632186810cae0b8416f823f0d9a14e42d18c7b24b21404953822d045e2b1c4cf82d103ae45c43f6422f958a26743f28abc845b16343fe92a7045a0a5c538422d845e08b40d684f905a2279c1748988845b272c53482d103ae0ba41168db0845f08bc73989cc845f06b427c89e7045e44bc16890f305d20e944bf47fd974a4a9c23487fd1726273c5a381d722e11ff627c82d113c11f9627c82d08a731a0492c864308f61c4c25285011d8a0f2495387e50a7211a455845398fda4a9c33a87350ffa14e456847fda58a2aa23f2d2a70fc91b36340925905621f042c68cc917a21b323f9c99b134243444ce47ed89fa2a92366d2a70d9a1f944cf8e7315a11f962348a57052e) (ReplayFast.packedGroup 6 0x29ac16f818f043a012401c8a5b048a05ec2598a5682f706b40bd4245831e087416f803914b60124170906f144d063e17082df1466087416f803914b601240d6824502f738cc16f824702f63f4c31b8a8482f706b43588267040a0aa439986f90f5205ec0c08c5f0a46149c0c7841f063d091e0d686b104ce180c113864f16161f6c3f086f30f5205ec0c085230a4e063c01f80d7083e0fdc1eb4245897a01241228b1d22590916239821d05be00e452d92a5048e09148c6424785d62902122c2df17a20a3c53882df0bae2922109c4b3106507568a78414839b16fc55541a196b2174c58140619fbe07dc8044049821632840308048826f328408b8aac80c3045c17080610a422ab2030c2e700c242846f18f550fb61f8c6cb87410eae1b8484e83110e5209ac07083d91cd9018617386690c76042c01c821d044e328459a80610e5a1d043d5909d0592068463883131aa21d4409b82590db6477413581b9042616f43568485039a07ec15341cd843a05944d841a185ce01843a0816b0591058615c815480c30b9c31d87390ea61f6c91082b306260c446cb80e10e3900e610e851700c207340ea82e7007206840b082450e82091c16441618342042c65082e702c2045c3a987db244226f2123c63b216605940b5811116d60bc42668d508343042c65086810342045c5b041a185ce14bc2808be90ff61d040d082c8807301840ea82e70072073410e824705521cac39690a30e6e47cc3a9909d0592316c1f692c31eb22fa4652922b085a09bc09d927c849b49cc5f4424780c2075401c82270469091634087fb24e6460211ac63b05ce358c154872b0e6a1cb48f987e30ea60b2491083130622099485980fd0276038438b812884531cac29790a324c107360e68061043a075411489c702ca23543a1911b05524b140858ca1137908a617392e503e22e040b288d50fbe1d0c0eb911b05524b140858ca1169e168c5ab41618e5a1d0415482c902160594650816083ab073416f8a84839b1a049398061044e1cea0dbc13b1b0d06860b28117167505e618989672275058608b8b3c82a3174478e406185c20b7c0308681043a0434650810b044e05840a882a90e561cd48f987e302f2068415487350fc61cac890913b15760594297850109ba181c8de4179946e44ec4f6415185c21a0416f821d00c20434113817913da32840858161254a0aa4893872b2146054451685990bae09fc511417985c20b7c10e80611942042c340810d05521cac8f9817903432ae456c8165146a0b220bcc0611942042c34082e105be0874086816105521cac85192a5224e05440bc8bd1158e166c2eb899082f305e42cd859f151d05e64c7899882a3023c2c681510d0219ec1708061021a30346508687051e4aac2b3836110e218e41238765032e0b04271852f0a02211c3f941518d020b8410e8061021a3284085815102c305e40b084f309fe2a645e891b11516166455a416189e605820bcc4f31571058655c815fa4be46f20a8c15100c2186c606868105c20b7c10e810d194216840af816122223d5c299857f1b3e16b474e8fb102da3dea0b0c61b222a31f407f8e3a82bf0d0c01480bf0182023c42b8877110a21e443d85470c0205942f3855b1f1d054603082e105be0874650853d254a042c38a9126821b11cc389406180c208d2048c165022e1dea031d2ab2431018601c821d05be0b842808061156e047c952868100c6289c49d816509e604440488aaf09860aa48938a890e561ccc17791210df22a5c26f83f102fd0246088868125ca35b41468145027614cc6c48eab01de0efc717406380c628ca030c131043a0b7c952850100720b840a880910a0e01845148a4f144e4b1431f84670e56428c89086ad09b61a442e08a3080c3145c0304063822e0432030c64705e6018c55188731326132427981650f1601843ef846f08da07540e686a280c70bcc08b80628123140434081510606353c519809115722a8c179811711f1024627981651ee2485423384dd022e02420a8ca3715762ac41e8810d88ce13bc07ac16509ba024664d879680c3448c164404985be1d7201cc6810a6600e47bc82df012200e4024824d05c20c0c1e9814b2575012604882df00723dbc28b82e106063dfc7bc928905c21a04113806104f607f46e18b79029e01241e9406184ce04c47ae818901e900e6340852f02a200e474d8091021a00e4340816100c103d6070828b0e4e06c2030c15902b604ac44e403982a214442898081021a0244098821d02be00e40308e8b1dc20f7c1228251049a22742bf8fc31f3a3e5c7d180f51f7606dc01d8cd3189d018628b80910a2614440a8815f007204c40c280db02f201847348259235e43dc37f86bf03620684749824724d63a320d0c2df05c20c3c1818e9e80c302440af806102a2145c2898511007205e40a9810d0262087416f82e1044e021c1ef824504a2093444e857f01d6008407a80cf04c208a40d0830301023d0482f8ffb1fc6416412c8333036e00ec53b422981023fc47ea901b20263ce40db88cb04b1068606d8185061e06c444786ff1e6646bc12c417985be0b840a5830300023c141228251049a3bcc7788ef9040608a201cc061043a0b7c170810b01f200e40a9805f0d660c0c0b580811f7e3ecc0c78e8b07be0914128824d0afe03ac06782611f86))) (q (q (ReplayFast.packedGroup 6 0x39da24ac00b23c9121600592c688f3002c2be446f80164a52227c00b089d11b600591da88c3002c8f1434180160d02224c00b1925111e00588d2883f002c69744158016335a206c00b0f65102e0058bd4880b002c5ec40cf8016033a200c00b215100ce0058032841f002c23c413d8ba22bd205ac5d913e5029e2f18fc880bf0f34107405d8966333a012c66315f5008e5738ae115e1008633390b6802f0d7424c400b907e009444581f10802005c05a80a71a3a008488b81210016008c34c805f00ba451c66488ab11be04540eb8d8d1d5e04f47784401814e02d468e8820804702d4053869900450fe608591bc814f029c41f43f1a07615e482840a7814e488a182cde503ee37ea011c0170046078405a82e1060a005c0118c4922b10fbe08891bc818b363c0fc8ee4814f029c15e8e6f02160fbc4838a5f0c76192c2c6859b018a238a1f7c0a725b20af20abc84302ea212a05ac0a7016a0ada063c4f509a502d69118157115e02d405383ef018902d686d80b4818b017444b40b5818e055c06280b5053a0fc402e880d112e20c21f8c0c7014e0fbe2d482b8818f055c4578bd1018a02d402e829d07de4b6447180c706921efc41f8899118e13fc2eb866705a1031e47180a700be01740a9810b0572031c41f88ef0a6a041a063c5a7018d0fbe2c6880d107d055e24192d8814f0fe41f880a702ae1004411881317a230348a6828f10220d2440e881e82af029c1f7810b02ae20821f7c3f1014e241c683850100be38ec241805d02b2008400b8121104a3bfc1f7881f0af215d43ee40a780be0174053440180be01740ac43f980be01740ac80a7101d0fc6911865d0b4e23bc0f8883e818f031c062864122110fbe6b88f4b0b1a11220abc05d00be055a1f6ca3f088229221f3c5a906d2195c33f8cc687bf18c433691cb1ced0e063198101092e0dea107cc670702171a105c20b041d0f661ec817102da3b7a1ecc00102d63a22105c20b02ea05ac73543d19a260cce1998343a4ca2bbc2cf89d086672be462b89de859b00e412f42bb87220aea164c287143d0aee19882ba8587020447d42bb8856474a158c4b31371030e2f180c2853f13f427f8b02852f2b1c92d8ad4851b01340f3417b980203340bd427f91ea22042b5427b80a6079a137d2c51695098e3318669150d098627e811717fd09462d4865c848f13fc27c8b16848b438c2fc4235816e032c23040958a6a075c04a421d8c8616b2109c42114b9073618191db1979063e181902882ff0a64803417b81e21182086c67f0a6504261f38bb481ab13ec1a987b7021102562c88554812346e43138c9e807300e4024821d012205fc16f809514da03540e6810b02f503565b48165022e08d204ac049043a02445bf809502ca012404890e6812b025408b817f035a1dea04ac09501aa328408582df01220124109817e81ab0244024821d16fe063c0bf409580922d74048c17f0072087416f82e10d021a1c113810d166a0354122809114ae05fc06a818f048902460d68091022e119c12381ad0cce190c96287330e6a1cb437c87850cea1d4c0c084011066124c18a808d01ae12c41a4804107f2353c32b8095114a1b248d7825904a209840a5814f1b410986758814d1b15094608f89331b1608fc20b4247835a04c4088811f056e3b5a122c681021a087459c80d502fe06b410e82df14c21ff4962413789623b8206ac21d00721a0416f8137021a2cd40bf822716ce1a040868a6b252e0594233811701224b140d1872b0e6644848f986f90f0a316426e917d0bfe124c21283ef00820354284879d0d8905fe01c82e1157e05fc10e82e1156d05fe024817f05c22b520bfc68105c2091c17082df02fe28cc0b28091258a1464922872a82ff045c1174113835212d4089413785c2012409b817f15a9084e8568a86839b09145b4417f82fe00e4024821d026e089c87482a90e561ccc8f986f9039a05945bf41cda2fa36a45cc417f809204dc08b852116b905ee6508b44826f00e410e82e10d021a1c0bd81cd042604dc122810b022e32845a182e1007205ec0e6868104261a1c10e818f026f191432b85a302ca13cc41c813705521cac39991210df2201c0bf808d157e353c28c920d0f96137c23283c9155a3d5c19284a92192104a109c17b05c21a041098251026f042c09b4251845e091e0868aac842705ec0e68213048b059411ac2a90e5647cc46a421382f607340b280390d02042c08b8ca104261f042d189b305ce1ad459f421382f607340c7c165035a063a0e6c6810c8a195c2d1817b09e6199c16f898b14e20b442e88a7c831f0b9c89a88d482f70874170817b156d051e25f814682f700e434082df043a1f042d18b6716de06b453089c303ae4ab2024c17b039a01240c784bd22ca167c170899e82f701240bd8227042507360bd8049044e0734109c2a90e6a1f8c11a90a0839b063c0248039043a0b8455981cd20de2a4c556804902f600e410e82e115662f4415487330df21cac8908669224e0b8431d8f5f04262ad454d8165100e05fc28c83f109bd084e2eb8a9c839b00e410e82e11566063c0bd8049039a0a3c54941cda0de2a8c15487330f0a1be439591f3224219a4893821302ca201c31d82cd1ebe073428c84de831f00e41708abf009205ec154872b23e600e410e88d502ca2d9a0bdc2df0072) (ReplayFast.packedGroup 6 0x11a44dc454d88d22d2a24ec59311b60f7c8c644798b3627644d6853709fe1136459918c8777002c2c683bb06860a3c1c043bb801611345e8864f0c8e48241dd8d9e88ab16f42cd82b0889b16f42cd819b0d290eee2c68584870f3c8c1c0c6b70d5d066e27e84f91685012600586470b1a066c02485e308a60e043488d9e8703002c2c6838104da1b1c3a843818d6a163c2de42758a9a318a024c19b0016191c2c680491b3e17841954049833618ec323858d1b3e0ae438e85e104ea0e0414f80488703307c286868b1e6e1592024c19b0c8e367c2f0858d16fa19d439a804906923b8c2b640498016191c0cd8d9f0bc218c415c80490b1a0e041dd85651a02432c79b43818c8e066c3938b7d0fd21cdc005858d1b3e4aac2f086310572012431d822121960e0424e84a7024e32921c0c08f0b1a056c34988f50d7d09d638e86390d8e171a0cdc275011e16342398645083212ac42784310336492c65085a1181a141c08c8f7308f109d632382b900161634024834304ea11342f1845308aa180c34e8303070233f46ad42758b1a002c1a1864504ea1ba422c860924e2189c2c34275801604c432382b90ade0e3c2c6831d11b60ea4374851708b21144301830307020e1c33a90250e6a09d41dd9023186e1d9c3c784c709160aa213ac3c520fa09d44408e971dfa05c47b846e98b1a193c90485848d27056c07f81588c071634427860324ce1612301c2df011e1634925896f019d153632386fd0a9a39b2219c49b086613a2300d2c516b517e64a789ea8333066416a438787020e1a2c9c6670cca2db42c78b728a13119c42e43a98c8e0ea21bac37503c1141e32284e388e60e3465044c395420b9c526447d805e11f493841638c8a058a1d4c4fd09fe2bf21c0c3a90c060b9c1c043a992fa166c3744381931a166c53a43438c8a22b218ec6630cca3d9c2e0400b8b26130c2838647063a0ae42c6853d1f4e0d0c955808f1b9e083c2f08565256618040cb82210c8a002c650431d8686163426185072556023c29e8dcf041e17849598fa70e2a0ea42848381011e0d0c26185070bc21634955853d1f4e4acc6e7820f0a120c7433684e28a1318cc32386011aba0af40cb8220863b130c283858d0a7a3e9c0e583430e2a0ea401282a70e6a19d418e858d0986141c29e8fa703960a9c39a87e30e56428c1d4863b06864aac2f092b30a121e2c17986930bca17e2284c08f0f0d141e1d486470a0d130e1d4858d0686191c283871509861d740128473181a0e54284918c8f3b18ec8948f5e8f2f13fc56f44c387520d0c3ae858d0c8e141c38a8381004a49321d4c343011e16342cf859907521e7426189d10bc24aac9598787123d00362f1800c87bf13fc2798b0c875316642cf8343011e0ea41ef89d087534a9c3ce83af075216642cf83430b1a1e5c4d683fd12f10f7e29e864508e61684606836107bd1e761a185211bfd1e5e4e887158a7a1c52291c6330a451e1e2748ca08db713cc5844343868614f43c386db15ca0d0c29e87870b1a1b6c7d381cb0f2e2a4c4d282a70e6a1cb43f1875324420bac57d4797868614f43c3858d0db614f42f0856506920b8427e81171c364b147a187330d361e1424984671ec219ac57446db8b1a3e9c0e5859f0db639b23c3c78715ca1e1c2cf89b88f1728ec85d89308f0f1dec3ae84fd004a139a3bdc4b71c351d7657a85d513e51d460e58e6c8aff27744e589890afe27023a1c34b163d1cee1af900a8b2b26e42ca8b528e4f267c2ca8acc8e3b1c5c2ca91c88e2f2ea42e98b268e2b0dbc80547138bc2357237fc6630cca2ec2370d10124822d0a306c3650c19143e60f850f07c11b6e25b89b88ad315a431384988d8f1b1c158c2b113991abe35786948d8f16545c684b316a5018e2f080628d7f111c2b646b78b2a1ad65c684d716a51ac633289dc8d2b1a544dc46af8d5e16545a984f517191abe4e684f513711a8e84f89788d2b41dc4e6464f8172033422f45938b2626942ca8af28b27167c2c989d6863b2ec42e98b30862f0c5c18e449d893a16545bb8b5714aa258a24ec9bd124229544e3437580360dd434a858d256618c404785650c4e188430d849c845708ac05246398c72193c27a84f70b2a269a31cc6a30c7213ec2ca8b128d472d042ca89b28d2b023c2c6856d0ace0dd4264469186de33048dc464f89ea13dc57f4435902e10d4853415582aa05640258f828c7313d427d89aa84570cec1154609803609d43e4460780720972301c9a10b362b2a1b8c477041e13a41b8849e8c0313a424d427b84ae09ec12d45f58b3e16644ea449d86f61272200c4010a651726242832881eb13cc07a45c79a1e318a2e0c6630cca2e822decb4b09fa2e1432384b30df9141e19984e10fb61cb42838aee89c711b4271457f85e64afc0b288950ff515f63c382a88aab0aa428086b70e55151e17990a30a8e1f3a2a7c50322b5151e28088168a73059427985388a8b045c8de45438a1a1db229cc7e923e61f5a270c63b0c9502d605a8aee82fb05f4270452786924582291c47309b5142627984ff15b5141e8b689a4870313fc27c8adc812b3b6404a400b80160e021efc00b07bd0dee005837a89d3002c31c41cd80160732031c00b00c5092e005824a89bb002c2a144db80161512269c00b220913360058b148993002c63e44978016)) (q (ReplayFast.packedGroup 6 0x2c821a6c34d069e2c1234ac6970cb51a468318e13073a4172339c4f9160d19c60a28fb08c7312ec4ac46278f4225a2306c35316b9182e2ec8ba28c131d0c5a545698cd619e40528f730ad1044e4de898d139e248408989c68c0706142f4458f92ba0d3c4a545898b1e458a244c48913b5151694085890fa215120abc157105118061d591628bdb457c78583971e1d17ae8ae8d9887d70fac46c8f088b8f07dc6c645bd924a281c25c892c8b4317444e8459b805e0df22cac9cd088226b22c9c3e5014a46548ab90728b1f07e41054539a54a2ecc53f853916f50c2624c8309041d11e623c8af4852344e46f381fd1fa9019e132806683d3158c0f4406781ba07f41488d1700cd15a620b86de85170374132828b0e4a1a8461f92c88a970a0490241b181b606c22a2c5890d9500ae421802b1095127e38c86dd07221b9a249c0ef00f512264d783cd138911e67518afa878311045974371819a47c219ad0410aea414a18ec10908f10bb62398ca10c860e32021c4fd09e62cda00ac015009222a402181d30c7646f426c8117136d010e00a80490c76010c8de810b022e328450141798112021c861404382f2005431d804300920bb41b88ea723790bb600a826d8c76012432591bd0fb61cb426c8117093d05e631d80490c961f6c396801509b20c7496281a10c76012432587db0e5a1804176416f8c16124a00ac043091200542b491b1026201240b74015802a46cc31d80490c961f6c33282ed099e09b427e83351409005602480430262122400a8569236205be0b7863b0a8905be31d864b0fc61d5c3ec873721461f6c39688b116be0bac92e81791eb232942f68b550bd610fa00ac0150c761224024864b0fb61cb4332835d02de0bb49368d7482df18ec32587e30eae1f6c3a084cf14ae23540b7854a802b00541aec63b009215120bbc72d258900562b4848900921994021835d1aea0bb431d80490c961f8c3ab87db0e5a0aa40bb801511a22d3a1aec03908e6126c6e28c0d07820d74236821a8a970c4c46888268a570224043825c858f1fbc2dd82c6891b0e5460644898ad2012424491b10c76192c3ed872d0a951226024863b0c961f6c39684cf0a563444556858f091212346ff458f8cca18ec32592270fb61744396852a8ad318ec024864b0fb61cb433284d9053e15a41764585821618ec02491bc891319942e884891a2115a696281a08aa3191c2d9454d9a62308c12f44898912489a1c0c381244d086e16f92a1043613a22a5d2c515590dc61848bb706e246e2295d2c5154d13b616f821a89cf199429b85510543471c356421b8542086c87f44978bbe43547b141d18c761994913404380920fbc26c863b0c961f6c3968496802b18ec32587db0e5a0aa4454804322e619942e88537195634440e88edd05da1f4c5aa84f300290fbe024863b07dd136602484cf8c7649bc32544c784360f7a24fcb4922da26da24ec5df06be4a0a24bd2c51295125662f88d6891f09747c2825e890f045c088894a88f317dc8284469872e3822125c02904950fee07183fa8893115422443438b4a0d0a22ac53f0e75114e0c28c6c844719ec33c825f04460972228c66313290f5613283d483e719a40f9444d8cda125a21ac5d1090d0c963218324842709a410943fd8b46123a0b4c66502d1092e00e824a87f7107429543e18cd242f21efd1e109290f0604480bd017e426a1c3c5df0acd0e062768c67235646421b1d0a7086a0f82195c05906fd0c7e0249226856301fc18f426d9dba2d2a0e7c04905d905ae4198cb102d61362086c8ff19562392024c10d0b1a09b40058049039e002c31d83df25a619c43398450852f13fc36d410d801609b4024858d021a073e1b183c0821b191c02481cf001609b4845858d021a0a5c37f863b11b611e43d589d10ea61f6c158410d821a0caa136c26d070213f42ca438184da073c00586470b1a367c2ca92c50e6a0e04306871c87031bfc33a4375822e30c4234426d84da0dd433986710a9a166c27e89b886eb0dd42cd89d9137219942e884e686eb073c005864716962e744e892c50cca11a439a872d11b61f8c3a98247052e0ac65d282eb244109d623d850d1e99091e34d82ee839f073c1238275051e002a13ac381039e091c136c58d0685073e00581cf0335091e005824717a2236c123826d0dfe18ec3be911b054e152c226426d848e493c5ce42478b7a166c34a41cf97a2091a024c2750016073c1b2858d2016150413685df00920dd413a800b039e114c1c341cf84ea002c0e782b125a60f7a1d4c4ff09e626a218ec4fd09fe2c02158c29f039f09d40e7804914361bfc00583690b1a329c2b4810b099d073e0058049056210f450d86ff0cea1cd43ea87750a2e0e3c67c9127054e04449628b55140a22c458184c7039e0ff4049878f0d520fea158c6ff143633e433a8735258a28148df82b084eb18ec18e800b04ea2f4418e863b04ea01248d983a908a311e427f8b1e87530c7431d8275009246cc21e9127021646cc24f847906922c7c1fe8a1484eb01248d982750a9a0ea42cd90dd12f109d6005845308aa066c13a43bb8cc61ac2024c00b00920eec2c685e10656114c37f83430e3a11a42ca40498776002c228845300921a6c170808f0b0a11cc89992a9090a0cb47ab8e790939161618e800b0776114c46d854d0b36) (q (ReplayFast.packedGroup 6 0x158c61280cb016e032495b866d0a6602ac2568bf90ad217a436986d90b721c8438c86cf061e1b522b4c0b7025a466a256c4ad0157186431180aa8aaf158c2f084170e7e1a342f4816d0d9d153e23381171479152e0d487e48a6f18fc179854e876f13e40888ed303521f52155c2ab0f721ccc2ab816f8f0a05ba178c5ad1b3e414a160c663217d0a86318856b0cf218b20c6c691031a2012139d01d03fa38d20f9c2c11e0507663c784ca837306e40ec8dd3073237520ecc39d07423f120dccfbd1ba20ec47df418d87620e8482d413d92f6274c0e98a16803f009400f813d0cda00bc01881b90a96063405241b9804a007c09e802f006206e40c6833a8373007c09e872304e6009433680310db20764052870f2352109c369861d0d9e47b40dc85c522a2180c11383b683b3007c0178031031b11bc37386dd07261c7a09ec66d1a6201dc05d80ef22aa15a205ac6470e2a0742012c02515f207440128af9016a2b9408b813d1e8e2bea09ec02500922be205ac0b523622bba05ac02502a22be2012c0250d9a2bbc0ec82a115d602d4549813d031902d634c853705e2250c1508aeb0d9a2bbc31781a9022202d43f3840715d228fc09e81f2816b0bc44a1811105422bac27c86cd15de00944f980b5207914de178894305422bac56f84f70d9a2bbc2eb8025242e209489342f185422bac0ec82f115ca34743b88a9285e30a845758afb1a3a2a4c85681ad02160bc4657850315d10a86972858d0d9a2bbc57a8e731349076657a86cd15de2bec1758a930f2e27cc0ec82f3147e0b7431f888d004a209c575882115ca0a840888943056a1032150c53703b20aac63582a10e55208608b82ab0e621d3c410919e904f1b34577879713e6076405a802509f242f23cbcafb05d62a4c4d286cd15de45b439a81d705e628fc33682dd0d32009409e82610cea2b9400687968ffb168c3b747e5896a1f92366c6cd0ffa2bca412c52115c91ff60f889a48d9b19042d186570c822bec33f86990d2e4bbc5498aeb039648a44c185010a06049c3668ae88ebf168c9724387870e0742364c7fd158d077e0ef81dd00650c561888315035a0b9a16dc46d05b512be70a820103fe37d210bc391042d0d5e316855d1889085e364875f23a20cc410b83570ade12ba411c67f082d20862c692e487ab06d41ea81f72311207e25584a708f643f240ec25d04be09dc42f481b877a4af20d3c1a9034e2afa20fc6810cfe0a64928841f04b920562d18fa688ef11dc5634813a11a2802408c0491b65025604a916c901f19141c644a38942128c0e14809823e3b5a167c391059d06de404880f124504d648688ed036e04d40a08da0836f23b40db8d8a901f0a1c4954809850e24f2403c97d21bd201670683991c21033606692a2847f08fc453480383fe37f22cdc01b0b350dbe1b78f628fff36040e844398872162a3fec9d1050e28523f9c1b904d60eda1ecc3d91eb60f646a68eca8fe31b2c1e9839304191fbe955803303be11222a0c5e10a8207742b547e9838619ca3f3c66b014d1f96658913110651f8e1b784968fbf045c5a747d5a23a06023e9c5d914251f460eb90008f9b07640eb89788bdb07640eb89148bd717b42f5432d8cfe1a1c19647cb972a13dc59747c98972454a3c5c53514190f065ca83c115f119ce68f82568c7313fc27986728ba334c414180c381de105a04cc09906ce030a107c20f0865151e027837c89cf18e48fa448f82e60dea0f7c5b51ac105ce0188e2c82a3005402481511152075c4f04151a2761f6c3e484e703a2178c396817303de18cc11e8151228a123a0f7c7c90ba244ec3ed85370e5a18dc0f7878a82e718dc3e48d110692139c89d81d10ba21f6c3a0872d0fb2198c78e8edd09f205cc3e58547091d1f2e170869b215e12620b9ca570fae05cc15447c9a2761f6c396916d13b1139e2a491b3201a1f2489d87db0e5a1ec43ec863709ce1e7a3e4d00d22761f6c396916d12ed123e27984f916cd11de0d68b8485c700e4171405180a2123a184c36f0611005e23b801680db01b41f345a58b4a22b20bec4f302f91efe25b829e8f6f074c50a47b38fb61cb413747a191b6489a238c50108e11d4635e82a680a301443a847618d4212dc23c471d8ec21c746f046498246056a1b1cec50f7e0cfc1b143f9820209fa1aec63b00920fe4657429f822e241452f864883a3136414f804906ba2d640d081d08afb045c2be479fa58a28123c5d2c51371151e5358547172d043e4dd810e81b309cc06c47759fb207dc801475d83a622a231cc4b30c711d4612b809d017208923a1c98113251cee34d8f7c8a1f1a6c28747279b2607e477342c98592277a2d0c5a113b1021e0448087016602fc863428990b20a2412d47258c9e300238ec76103ee37e2164c2c915a90f365908b71079a2e7a38ac35f092d1c060e18c168dfb07c437e46df8dbe274237ecb270bae2e6a374c4ff09e62c3a200c29308011b7e2eb89ac8db713cc27e89b0869b2ebc2e88ba283e713cc0f94023869a008a306c60d165d1b2e73a8e8100011b1e1de84988d7f13f427989fc8d6f29c42ec89e885cf1c041734199833232f235acc6521fd182e3058a1e8d630ee429946af85e60bac51246a196be3a445ac42e794de0b9c56142579976095a1a6c34d0d422d32354c82705d64852350c34b069e) (ReplayFast.packedGroup 6 0x267c4dc8111139a1aec4f041278222273448f81a9024e009209bc5cf224d049e48f89b9022a044409b89cc822306ac12689c30222267c4ef884113c2049c0d1810b048906ae4f08111133e09344e1863f05d61a5c42081a313723284297810b0aa9068e31f82eb0cc6119c2a792c5022e1cac3969065214606ec3a981a303561cbc7ac83110a0a15dc86242fd89e21422130c69704c1000e075800282530eac09442fb8a7a205217ac4ef25610bbe1a6853885d30c8c20042d78cd6164a169c47b0a1d0b3e1de854c858b13f42be428b83fa0a2a159c38f0b7907a602d81e8849b2784088899f056626e4962811704990ace4f08111133e32bc08582a9049b049c39589df21461a5c1264245994226e2093c2a90e221cac851873717d23d642c685010bca18fc17582b3024e15cc12289d682230b141dd8111137232842a1810b138613cc893411189060b3c4ef8d1d0222247a167c4fd058a0eec40889e085930d2c0124111823e0442162c5a1058a077435142c593b21a8c002904285770fbc4ef4111994226e408882a90e621ccc3a7878525ca16342a189c3106612e40129147013e49544eb89d1067a26b2002c67700090a860cd87bf168508ce1ad8232836f06dc48f429f88aa1fba061c95d09722d2a03dcf6900f64af406142819686066c1a787c884fb348c12e42618d320b9a120cbb505d22b5204fc5a9013d08ee47b89130bce240a11cc6bf0eba1b6a115c53f0ad5084e3188ffe833b17b40ce42118d12185c16941eb89fa0a7a0eec6310e25076616e821905fa0b5a0d3c43d093906960b287d6833b24a40e9891a8243067409081a513a21d7450a41a5833a04843e688a8833b0124090c2990592078c09e82b91f9d02ce05980151755044e84c85792105031e2ba9084816748b419a409f8f8219743218699013e084c970409f8c860f9c32e87c10d0219fc34c8343018e044c0598e3b0956159c2b282110c560d9404f87eb060634d4403830303ba34d2059c65d0f8219fc063814d016601348cd80b7025d02ce2b6856706da09f405984c88227012c0a78120818f1f0433b867f0c860f9c32e92e5034e3cdc2538567018e052c67540c7878e4b941e283650c861f0433f8677034e3c1c23d86990d023cdc1088567039618ac392843d07ce06743f5813114362df40cd81a503d620ec08989e705d21d0c0638984834f0f141b68365078e18c4218845f0166207c22384c90942070c2b3419d8f821a0433f86991e6e3c1c2538567042218ac23d81cb0fd61f0434c83c7078a0d9497287250c860f9c0d383c706864b941e283650c9e43043e0869906da32e432183e703361c941ad867f0cba04b41858157100e07640ce421f900638fa109c12b056d08460bc806283b3191c95285f7071e0adc2bf81311a763f948339061010a10940ec90430b7e0d947e6923d1ff907660cd86750eae07ac4f3831501c2062c28c826503b20f720f5c261132507760f885f8834f247c0d2c4871051067622889e080230e8403480110d7106461c8841d187a1b8c3b58bca825300f44224011a31e468c1c28011025106161d58024830710441e7920082cf42ac24740e38766009206cc6e10c4d033e0828bec81570b3c3bc91d10349025e6218c410d1101762a092ab0b520de2007c9e11372247c4e6854b138500260d386ee800b18846ec85e1000a11542b283650012102469887190b0600941d7871e801319ec0048077101602e4108825a801319ac31086190b0608ac1ff92af0dce1c6421b839b0b0211e439140058cda0fa42f08227000a00240ee82390ac609048d48f3f082e0bec39f86e70dba17a436c868d0e4610ac02086a70f490026336800509aa19ec33586250c42186431183e90bc2089c150836506be15342f486d10012097c346833b007e0ffc7a2800f0e321c8c0c880d8801319b4044866b07d2089c0048097081208ec052870f0e321b6420d80e503ee099402e872308161b9c3908337043e064494c405d8a16270c0b3898a800b18846ec867b0cd61784002825d0f4e13440048c230675001633d86210c3217842b192b7000a017412d8c2b082e452c21780f10e7e1c8c37380cf0bd21b4c13c858b0b7215e416291a480bb025c61280050cf6178411380ab00ba0ca4071819d1a623c8c2d48185002a0422071c67b184a17840028097044e02ac02e832901c606140c186d8830b19b46988f230b5200542fb88fd1a55060e2f486d30b721c6419786e7058a107491f40e3984a0c1c2b184d5030617946738cef1912338c5ba8cdf06620e447a9876b183101762b1840f184a13540c281eb0f7a01746738cef1912114c671857901c60aea02ec1eb0cd6163431086190cc2188c2c5818305ea47f42dd819d1a621b1c2d482ef166a1a84084805d1d41067630186ce830b19ac14092328307158c26a86210c32188c1f485e50b160bd40c18d310d8e0e3c2d482ef0d42084c0848ea1096635620c1c49f04261c62055cc2522f61cfc05285e90da61b64367870f2416061407087230b8a109c3f940058bc2158c26a866b07d2032c0c180ab005e3f3494892af184a0674207873f24161b7436986d90d9e1c8438787230f7a00140709253253102ae06485e10ac64adc3108dd90cf6186431181df0aae309418780ab0652480c8bb430f8c42188c8bd83468157))))) (q (q (q (ReplayFast.packedGroup 6 0x126c60683e5014a0dc48ab80c3013a19bc71140c38cd60f94052866d05ae19bc96d405180a2007433940a98b5e1972053c545004901966178c330d11004e4b0859112b9000e03680030d32190432b85a71a7a0ad406d802501ea004c3bb92bd1aaa065c249831503ee3be477a83a51ded004e3208013222203d434c86410cae168c2d380251a7a0ad408f80a700ca030c6cd40a79a7a0ad434c86410cae168c4ae401381ea1a6432086570b4634f415a8105023e1a3c08380a9014e078c299852f17da006c0098588815334f415a86990c82195c07a81050b46169c08f802502222fb4622859b0bd602a40624111823e009463d8f4d022211fc0978235037235bc28c851f1e3104464aa8b4316c6044411741078b46169c0128377020e116c304816e820f168c2d3810717da14442f58c4508ba03c406241078a5a4be4097847f1e0d04167ab8d3c81eb1a6432086570b4634f415a810b1942252206dc00301ea34f415a86410d32195c2d185a709c6075c69e82b5023e121c06d827106ee36540cb8ee881b734f415a8487023e041406d867900f61a3a082c58d004a0d3c7398b5881b734f415a858d004a121c06d811f0b1a34f42ac81d7105e1b9415a862f028e0ab439887330e9e1e1445e8281047e357497b40f583ae1a6432086570b4e163469e82b5004a0194298896481b7252c2c784fd020d03260eb85910715000e69e82b50c86138c001409b83ae074c4fa40038192026c34c8cc90f8234f415a811f0006216440d83bf067a026c34c87c100060efc69e82b51036216408f80c903b1000e69e82b50006047c064809b0d323324321862f0d1e036c0f180c524c604bc016802f08fe041460b40db9a7a0ad400180c9023e049434c809b199200e406d831b01ea3094393824503e20bcc5d640f5848a34f415a811f0d32332401c80db063607c46e08bac81b70ca40d491f8802307c45cd40039a7a049415a811f01921a6404d8cc90c860e3c323830d048604d449b8003044e004400081350956129c111846508f614048b188a5055603d44a340119a7a0ad408f868f0d3218bc129868f018a093c7e44003826a0e3c0f1819d1b1a3bc47688eaf01b6061c10580031dde147c26587050361000e00980031dd600d477684230021090e69e82b5023e032434c809b0f82332442c881b077e000419081d98002089c1a341a9988a0312092c0c9013607c469e82b5023e049469e82dd0d3233243e08643056a18bc23e81d904860c6c17f8f3b0352031419a885910360efc8fc927105360d14253424385ba190c69e82b50c5e090a1a3c20d0d9615c41ec41259a7a0ad408f869919921f040f181250636031442c881b077e0cf6000832183c6083410583d30d960f641aa819c8537000420883eb128a08341e986cb06aa0f62121c65908fa0cd480b9270835331148fc866d24e2129c315847b221a200466881e7048601341e1843121962822092cd3d05ba190c15a82d50c560a8c938409b8136032669e82b502163284243409b8d32190c32b8d3d056a18bc0d4834b0d1e0d1c04d835b019249c4255810506ad03260298d3d056a190c0d4868f0d32195c317862b08e60d4c09282e100260322092cd3d056a190c0d4868f024903262f5802481370d1c69e82b50c8606a41a580c506420c6c04d927108ca18ac23d80c9094e04d428082d5126e03d419e40c9818a34f4190868f0d32195c15a812f019203a42d78f610535026e0748d3d056a190c0d4868f0d3218bc00d8c8f0136178c60843479a7a0ad432181a90696162469e86990c86195c15a81a906c6158c1a343638d32190c69b435b8ac216ba1a3c34700490d5e1ab927086a7158c5e3434ba57a3da43f88024868f1b2c30083d2867b07c44a8433b8762009219bc3a1004906a6126811e828f06a40a342ab89f6075c2eb835305550cd6016801b22321132197cc4519d50c567748ef1074a3bba187d07f0af2425a184c40b0651007e00f9290818b03140fe85c68183030426e8438860f203403642bb850e2842126c473071909160f88a78844707c44ad41bb837607ec0fb8fa483773e440ff8f98835748a40fb90f083473a845c5418188ea1cf41b1416f9b2a3c2c1d88f0c824f13f408b810783ae0ab4083816f0e65024604881d0822312fc25c8b4281ab37cc03640938396042c3ff406d811a045468e8115011a1a640368979001e04444e6891f023e3b4c1db8731012611cc3e0874f135a46c424c858d0a4e2742036c1150222273403681a9123e3474046c9df0b0a003a036c00f02160aa408a800f021604444e6806d1372035408f406d801e042c08889cd09f21ccc37c8181011a04540d5806d024e007408d8223123e029c15d406d8e6a1ccc08889cd09f207444ef806d0dbe068a036c1150d3204444e687a905c217840368f89004a270c2ca8c7713c106ae007810b0222273427c87330df206043d48057024e26b40d583f70a4a140440b89c30a0627820d5c7350222273427c81a3877619d2093c111139a13e4007810b13c2198c89385a1176e0c2208ac9e102222734007810b215a267a06ac9111a3a277a007cca11372044400789df09ae2732007c1a31a3a049c0d1869913c204440cd89b9139a247c08a84b5013e1f0441c89d10b1a275c29a80d50fa626b44bc87e7001d049e0938d1d0347) (ReplayFast.packedGroup 6 0x62c0884087810e087a09ac00503b9049631883f8823b12f45a14017802e450a08ac01724ed044600b853a821b005c21f4107802e462a082c0170dad040600b923a81eb005c3ac40f3802e1a9206dd0310ac63f72062c3ed14d5030e81a8469207d02ce24284391e9902966b8878d09b90276077914f08ba0a0c24b4095822e057a043c1fd04024082041d03f010603bc825904f010b0e640124083a07e1e4c81a904f01030e4c012407f8722009203ec05f051901d625c8024802f005c03a863b0c96012400b407580ea005c0a888e480eb1f6c39686f3002e020403f82a70552072c08581d11b0217fc4584017810e21f403a801710a101d603a8087022901d603f8083050e074c03a4017802e0204042807f012a233c03e88b918b21e6c37d85fe80fb242403e809511ba1a5c26a800c812b01f446b89090d2e005c0428083012a1f143e187490f32029404e80b309e63fa2059c017121218bc0438081010a020c43a88bf0596172c42d84ff080e224204ec5e112121a5c04a87c50e9218bc0438c73013902960408085118613cc93984de812b043447f8909010a020c2e6875f11e101f627c8087002e2424040808500fe01f4467888318be06b4378817d2242119c26f88b90a0246d203ec081010a01f462f86f122421fe44648017802e24240438883014a237434b8094814b317c37a911b05524b140858caf1171025604a801710da0b7c484862f09aa3e04203823709fe228a04ac0a5195e042c04a40a5802e020403f88b918b61d1c37c85fe802f005c47f409d8102020c43282cb10f9005e04e801718b6219204ec017010a020c3a287b519561734478886511ca242404080830bc24bbc0e58e20802f01f400b88ff05be027444d8909014a1354042808309fe172c7b088e4814b1a5c46b409d8cc613e444d85d31932317a03ec08710f9005e043887d08f6027400b82df010e0a8c94f8cbc802f0274280890909aa0b7c2f18f81014a066c00b807c814b021404188d711fe125403e81ad0df6172c3d688e5034e149204ec90909aa0b7c2f18f81090213ac1ed807d921201f4042808311ae23fc24a84f90dee172c3da88e50b9a077c17d88f0812b327462d408780062422028c57907a900ae0c68024801b00e400680271ec20c92013c0270a0e00ac0288151181a0da401381090bee0af41784051805630341b48181174630341b4863b0b8201240288bd111b60d2432587db0f620e0202fd24704bd01465e88c0d06d2236c2e0805100560dac1ac8027013a18cc65082d3023a03cc14b810100be18d418f8baa80bf0f942fb85ad1db607441e6405180a200ac01382bf181a2f442418517071e005418e81090bee13143c4918f072a0f9482292492081014600a8051005630341b4834924262f445968bab0f96367c7a840518056009c606836906d60d645e8847300a22cb45648b2112be2e1c0d784f70fda29cc894913705ca1332028cb8512ba13043ce402b85da009e606803917a200ac0e880510006242c013876d0d36144c28885c8804f2f44239805f06d207440288003165a060495286e90692009c7ab8086804f2f442398445004e017c1b4802b03a201440018b2d0302242c107802d0dd2027404a8209038a148c05282ef021205a204ac03904ae19fc19340879cf22eac6cf8f510149017e015835908e61114266405180560d6423984450072017c263818117a2014431c83e500be4a94013802b06d20d242398445013a00e431980871a3e095c2e7924c810f07443218645010d014601580b300a2191404a40519942052c6b68bd1004e07442398149013a00e431980510cfe1ac442989de816700ac2398e79095602565e8818107ca07441b483490c86021e04a8baa80bf009c1ac80870f0d009e015835906d211cc2228039004e35e41ef4027813a0da423984450c662b4c32286430c6a2f440c083e5254a00e404e802b004e072c1b4834900be1ba45968bab012a030c0598513033d025647e82b9204e122404a83cc818719143218bab17a21ba41b48349007202cc206869b05d20ca2059c78b014b2e1c5b88ba70a6e29ca02fd2a502a2012414b87a0804f0d641b4834917a211cc0148027103247843598e79014a017c1e58014814b11cc31980a480bf023c321823b114223ac466805f120502961528700811300cc2368fd680572f44337802b01120dc405240898cde00ac6508bd103a2030c04480b30006242a061c35909da13a2059d26918261c32015c35906d211cc222809d0c6600ac3228e79038604ac01980c50d6500ae65080b300560ee4337836908e6111406180c506e20c0c8458514818b13b40f340c3823200ac1ac8369013a11cc3198819043a0dea059c02b06d246d42d6402b994200ac32e866f06b20da42398445013a2f4401c86330232059c30f81e7037e030c038883500e6129c52380c504f2096c19680b2818b086c18540c386d211cc08c8633013a059c30f802b078e05641b48473088a079c0df90ab0cde0d6404e8bd1007218cc25181cd10021db4327402b88e632845f983f306b20da404e863308e61c0432186350cde11145e88039029e2fcc1e38e8320fa129c21880c3080a06fc15c825b0b9e06046cf8b7d0a2a00ac1d4922713bd030e2398432814b455496d8c51082a095204ecbd1007211cc33686790cd6)) (q (ReplayFast.packedGroup 6 0x18c403581e304f6007412d8c45008e15bc01d862f0c6633b45e98cdb01be06e467b85b5071e016c6708ce510fe33c4674803d2536048c3b58c2d0d8649e202dc56f016618bc672841d25aa311a01ec0b30c6218cc0988143065e30b201ac03b016618c405781e3037e48f41138c4900b6015c01a8ced17a6302c6708c2d07ea0e9c452814319e100d601e81fd007602bc91e803d037e312402d80350c62078c113862f17d62ee45ef81b918360fd45fa821717c502be317808d00d701ac0fb81fd179901ae0598bd303f232a2023c0b30c6218bc2d68d9f17ea33dc0fe808c807f01b43e687b6807b18bc046403b82c6043c01e86310c5e00ec6b08cbf036a16b201dc03f021e00f4057803b0772011c1c780dd0d72463c8ce806b071e02cc08a8ce519c20cc40fc80d6822b080c8c940dd816621146438c8304064502035c38f196a30dc659403b871e02cc67b8cc3078a351c10180dd007601ac35c918f26021a2c6a940af807e043c1c7803d01661a1433e8683022a33dc66183c51a8e080c06e803b0a3a02bc04b8d5300b2073a08ac56f13fd00fe01f862f0c622fd42d6861510ce39e43a68bd6821f00f4318862f0b6a2fd4661810f1ac100fe094856f007a00fc1c78115179a330c65a83b9008e32cc0e280b319520374317806902620af46564115816604545e981f7022a00fc5fa83b917be04a45f180b317a60e3c2b78dcd2325045601f838f016618c4342867d0c5e00ec08a8ce51a32080c06e806b0d821ca4194819d192d045601f8189077204546934189807604a401f81b5071e15bc059818919c2080c06e806b0d7246748c941898662070c0fc803b071e15bc0c4838f0166211464341c3866200ec1c7856f0406037403586b9231e0e220dac38f0ade02cc6b08bef19e235041dc803b04060374699806b0662062635c918f233a035e0da8f9a807f00f4318862f004a070c0f78025007a02cc3188633021e2f4c5ed8be304ce0e4c5ef837707fe10241f48be71772108c01f80d704620f5c0c48bc8821f009405986310d0a18bc319868307560e846968ce506ee102410183e904be3054118810f02620aca0e1cbcd196a0e8465f41a98a3a025a094c0b313fe33dc5fa803d1986080c06e8d27038634e402386310d0a19f43178ca3065204a43608729033b112c1138120825301ac09481a8808f06745ef80471799070e318862f03860ee42d541c3807a330c6938d47022b2fd401d80b319ee080c13386310d0a19f431986831946062408a84231aa621fc19f83ff18420cac0ba8096822b2fd40598cf701ba080408a403d838600f2100c3a11ac106e6059820103fe2f4a01ec03d037216341e241d38aea2eaa01ec1b903a60f143188c450c6623d43178631007a16b42b781e3044e02cc1038c2d05720af418681310515081e317803d057a18bc318803d0b5a15bc098863103c6089c059862f05720c3428e828b19e1074e0dc838f007a18c43178be317be2fd419885ad17de15bc0e98bc110c218c4319814b065d074e31886330a3a0e245de8767065e43dc0988259178906e6602802503a62fd40dc81a883a718c43178332839f18c4319833f07fe0dfa01ec03d19fe070e02d80b30c621a14319868303c605cc624837f0812017a01ec0b30c6218bc66d8bd7007a070c68985b50b5a0e3c2b78d03145e071635c918f186d070e0598cdb040e01b20dcc3b5075634e20d4cd33075a35820cec03d007632ca09fcc5d055e348209cc5871b3d02ce0dc81a90c2625c40599263042a04e46258d84827304e409886310166078c0e281b9035218bc319861502c6067409e81d102a218dc89d88130fb204fc851838f1e9a091c280819b0d7a1f3c22184b308c61dcc17b82f90842350448e8bee833b070c6564163839e06a209fc6310c5e00942da8333096e358209cc6310166078c3178633057a32b409e819d02a2204c25d8d0c816706e40d4862f0c660a5405980cb057a047c43440cb8c2a39e40a688c4816706e44b880b302c6032c0e9862f057a25a45eb8c8b0d0a19f4341813f0272019450c8c5282c7074c0dc8295052625c40d486850cfa18bc30a848502c60af44b48bd7064e322c5fc813918a50766309860f0b0d074e0d486310c26183c31781d30b6a161a0e9c1b903521a1433e862f0c2a074c0b182bd0cde0c9a0e9c1b9052a25c40d4829309a6054402481c50c62185c31986151e9a14043fb82e51fea43b45a584b302cd073e309858d1ae107160e281510c622e920e2c62f176902ce0dc81a90c26183c30a81630165070e30a8e79029622ea0dcc1b90352184c30a8f4b13ca3d320dcc0cd035218bc15c8cfb0c261a14308867d0d06005447e821124f63d2a0d4c6310c5e16b4318862f1b3e06a431785f70212359a0d8cb9d0bce2e920d4c0490bee359c0d4863102a22e6a0d4c6310352179c0d7c151174906a6318826c834f04f4614419f9a6227ba0a3c7ab0cea1fec0a341338bb2444a07dc6750e6a1eac3fd87390c7a14d485a8f5905520bac65289e7058203ec2f885ef02660432049c8a901261c420c6c19b039d047625b811c83034684803411383e201b2063c0c7022505f625b81ea82df1a4c324416980e20af20b3c1eb1695057e2ea879e818f15cc0634159981248ba0a3cf5917d210b417587570e6a0c4418982a701c2) (q (ReplayFast.packedGroup 6 0x167401241b986a200920dac3b5004906c62588024801f139400741af8a1a003a0d4c47b001d069e34b8324834b3b1428a40c3849e030a0cec19d09e6003a0cec1a5091a06720d2c4fd01fd067627c8114832f43cc07b419188820092005c00b1745063600589688313002c120417d80162eaa0bbc00b1b7905ae00583c082d3002c306416780162cb20b1c00b0c15057e005826282bb002c1164109801604220a8c00b2425050e00589fa827f002c2ed413d80160d3209cc00b121504d60058ad48253002c582411d80162cba08ac00b1729043e0058bb4820b002c54140ff80162d7207dc00b258103de0058bae81bf002c50f407d8bbe0d7c115404983622e6a021c2a319790056698874b00f9002e021800b051e0052005c04300920d0c00581cb01ed012602484e10fb61cb496280de81ef012445440df8e1601b2021c1d101be2f4402140df8092054406f80f709fa3c745d240f782a22d2a06fd1b3035e012489d87db01be03dc0a88177169103de013804281bf010c024913b0fb605443968f2504de2f4458f40dd84ea003a06cc6af0985035e5ab81f11379008e02180228197045c89240918bc60242056c0ad0786009201ac0350fd1030e01a8c10816b00d425140b3806a136a057c0350899027601a8702812f00d41a04093806a2fda048c0351ab9023601a90ca810700d4344407b806a18b202dc0c30049005602480930085002e02181d1001610a42a8836e8017002c024817d0049002e03680350086012401280b50c8e07442ef8fab06e6002c02d86650c76192c3ed87410e5a460c00a8b5f237e281409a82e1059e00140c682c714ae133418c83171be5016e3bd8b588017012402d800b03d626dc0f88b508017191c2d985f70086009425b8761001605744db405b80b6010c0e886470b66005417085df026a009408e80491f560e1c310806d00f6097c4058fec80f70b84698880d10a60c8c7b0405b809218ec32587db0e5a19940af87ab0336496411c4043802a010c1ae8043004a016c2a1811c80b718ec0a887b30c99010e012815109b2010c3758637023a01ec007864d0fb61f843c087950f5205ac5a5404382a2136402d80250eda140402184b71695010e01a8151008637fc3ef8d050b9e333411e86b680f7386c5a1405b82a2016c012807b011a020c4ea408d804a023402d807b004a12f49378c84811b009402d807b02a22724041c59f099d01ee0a8807b1392167c150407b823a054426b89b50b3e059a02dc69b05c20544024807b0c7646f408587df00b6074203dc03500921a6c170815103a2178c03290af0e76003c89d87110fb61cb43a081a50216126c3b4400b804a01ec08e8091032e002c041814f194101ee0058647002a020c15e814d03ea0274845406b8cc601ea023c2eb23cd003e0238b7f00d61a5c0468b81012e08a415482a7021607dc0074097970201ac34b808d24e643c204ac34f0049011e0238014811b011c55b407b81f6051a035cb671702011c55b90ad0216045c6508b3880cb00d4203405ba15e126a023c003008e2dfc0a88b6e808f000c5bf80490126025459c403d8f76041201ad2f50c2600f401a860f0c5e18c46d24035808e00f431886850cfa18bc3198683006a047c8528d9f035100d601e80350c62184c307862f029a344c2c08d9e808f00f431886130c1e18bc6d2862f1ac218c40ec8d9e807b00d43418685007a016c31881e3009a312430a80b300be10ec30784a9006a00f4341868500b618c40f1804d189206fc144814f012e011a02dc05b0a3a0194035805b116e011c01e8035016618c4342862f0d0632fc6b083bf077a355c6a08d33027a097c0738859087604c462e80f70322357c205813e80cb01ac2c680650a3a016a032cd610c26183c3178d410b0e074a02dc63300ca047c34180b30d0a016c12f806b0c6218bc0d3405b80ca216401a4047806a00f402d806b007a00d405986310d0a18bc3198683032e3da412f822d008e069a035c6330bca1814280806b011a1f74355860500d6042c03d8097806a01c401e814d01661a1433e862f02c225cc184408d80f6181401e803501661a1433e862f011e05a42058c6080f701ac30285010bca18c4012851d00f61a7c2fa407b80d6147401a80b30c6218bc6788d610b6234c497f856f183a0f5465f406b807a00d431886850cfa18bc341806b004a01ec0a78c3b096e02342da8096811b18c43198599169501ee01a868300f60742035c6050a0218cc01e85e5006a1a1433e8683008e30ec0328049012e1f741df853309cd019601e803500b7053497a4047806a18cc0a7811e807b00f4023805b00ca00d40388d130c6218bc0658d9e80cb3434317863301b1016e01a860f0c66185402d84ab10d203fc975405b806a0ef467f8d0d077e342430786850cfa18cc34186151916147c5a1848b03da0192023c03d006a011c6818d09004a016c1c88cfe80b700d431886330d06013c1bb837d067e34c4209404781de0f8a01eca0f006a18c4309860f0c5e00f41df81391a2500f6318862f0b6a18bc31883d080770e9401240358c5e023401a80470ade00ec05986310d0a18bc341806b03c6096c01e81fd17d606e45fa85b500b60d241e1405b871e18c40b9863317be21fc45a8be317de2f9c1f4930123a21de41fd8bc8807b00d434180b30d0a) (ReplayFast.packedGroup 6 0x413200dc0fd01f23cf40398f008027000c11380511eee019c70291a1200e494412492311d3240a406980370fea4a74034400780160144036800700d60b7c00985a90036075c7ee910d03ce00d602980570069006e033895c8027006c03d80132096001c03682df03fe07ec80388491fb9004e825808f00ce01b4028862900b2018c009407b8016100c028401b8006001c151801b00ce01b402c8ff505b249a410c829d23360602003c00300ce001c0c740518016000c02886410ffa196c33f868100f634c400a881d0016000c02887fd00f6190432d867f0d0200547ee8d310d2a411c14c86bd03ea06c40068a04802b00540f1407ba08e381419b903880a3411c81c83371c0a34c482381cf066e381404090311d321e4c82590311846401c79a85af209a014406d4075801a1e42035c05900cf01ac0338e0480d73eb409890470276050479e92ed1e01019e7d68145208d016600181b702fd01560e28bac807f00fc0cd84f300b500fe01f80431695012e042871c808701b45af8003155a010c6a481f721dd010e2f286a11d6a002a01fc03f168601b400592e50b1a1f445ac403f96be000c55681ad0a9215ec6ba8b588013000c2438008807335b400540038006002a013c191142100260048808804707ec02340218042008c706818520b9008e04081d91c25008682c8e0b066e415200cd08121260cdc71b400f9c0e40cc0ec903a801700340878663003203ec09e802101fe003c005810502ca0624065400b82860084005400f828600e400280211ec206a4007869c8043050c002809102ee0c3407f85cf004614f4791864500420494050834903723eac2e88f03057a024c0988ef900ce366a011c11302f900860fc8114803306740bb91268017006409e819d001604d4035810e803301ec33682df1ec21a7402a82b900aa006401f8039008632f433782d4803300fc01c800d0a0206bc3338467003203dc85c80270a52008200cc0fb007e00e42e781390a26006402a8075001a026401181610256022409e807d0466072c08481351a92043a00cc0750032067c0ad402188ce42e4333819d0efa00843c183c9023a060c1a4817705e9009e0ce866d1ec2019409e8027224d010e315816680330064006803f0072015403a808b0046012c02c80ac8047010c091401980ea022c0aa810b007e01d40ce8039001a04ac44e812311ea00640a8808d0a5e19fc12e8219089e3cdc07d827f0046470a046c03f033a00e433681370119022e4f8812d02a901d6006805502ba047c0c6808b00ea07ca045c00d00aa057408f82bf1e0606340458d91028a3b5a045c2bf1862063401f819d0072022c8cd809901f6485a045cf0308b214b476b8917019e066202ac03f01ee19b40ee800b03a20244006876d0a0206bc0b482f50efe015408e407b801a03fa02dc1a9001f06bc0074055a2420bf201fc00d02ee06740a881ea804f045c094401f82ae08348b181e903b21b2a006c00d004e007c199800d181a0d240ce8027032e002a013c027194100d674c8f7702e23c02013d1b1001a00fc0c6803500ae007c23987652206355415e8221042605f42d981ef00b602c4013403f806a003408c8c0d06c200fc09c81de807f003401a91b10396042c0a880de806b007c00687e3001a067408580fb02a2449a013c45b02d63cf4823813b1f59007e006801f051e00d40648027024100d600f828f1942042c0138bd1001a0374333803f01bd007e00f86450b4a3284239801f101e39e42e181190236009c01f81e30da200d42c6808f109e02ca01ac473003e1914650880f0236046420c8027001a00fc060800b003e00340138ca108e6203c08c811b033a10643228bd1027e3034045834906b2025c0af90f4803f00340138bd1027e05f4147800b0b5a367c29a800d001600fc0f18553198a1d3c0ce87c6801b3284321824d00f600d400180a300aa1a5c0d3852f00ca00342888303003d015605180390232046c239807b006a190c0548f4d1cf22fc40968d4f0cfe19dc04e80c1181a0694237805504f902a608d847300f600d432184ab17e202a205ed063061e17e2051c0a300d9022e04580bc8147028c00182988147190c23981ed006a078c3218473017e37ca03dc64300f611cc05187af017f052c25540a3981a009c01a81e300060a64051865d077a0352051c027006a01ec0f18003053219540a7830680f7190c126403585da11cc8d88643181a32846e28361023212ac5f88d4f0cba19fc33b86810ac600d40018c0d06c211cc6508dc50c8612ac5f8812d1a9e1a0432e855b0cee01ec05f8563029246c414c80a31be6073205fcca102321e1c15280bf02b1073601491cb039a201c69440358a5600d401941fd953a174c56840bd817a06920fcc1b101fd059e30f84a482c706a400740df827e06745ff40c9819216b46cf80df012204242fb8d6881bf367c0be800b03a2058c06f40c98016059c036817d03a2032206fc535124e037a0f5c143224d060e0c180ac83a31484001817681c7038c7de8fc703a2374a071c0e303a607ac6eb40e39ba2038c7e041f59d32401c1188fdc83df071403640b18cbe06340f780b11c1219c482741efa096413c042903e80d30e3c0344025870600920f5c39b004907661cb802483a70e7401241d1874600920e7c39f004907162cb80248387)))) (q (q (ReplayFast.packedGroup 6 0x400e8077011600ac06e801b00321d6c000801d00ee022c0158115003e4aac02c8086803f007c00c401b8362006c07d401f8eb6158c0458001003a01dc1bc85df004a028c00f8719005a384482d833720c5007e0458001003a1d6c03b83790bbe0d24025801f01420372025c08b067602143738e0d005b0454025807d04ee01640618606804b001c010808b23d2045400fce1303a6417200cc001003a01dc0564001803e003400c80ed01de06cc0188001005a00947e28fbd1f4202047dc854706f2158c2a483e9011a3e52012c01901de003404c8001004a05d4016c01901de00040738e89001a02646a58024800302dc00c80e701de01740068099005a006c03d8079000201fc28f8117168500b6018801d005211b4016812f012e0534029868100050266016801d024501ee03c807f010a05b40ba8ec880f301ec00c80ef0132033c03c409980fe00b400c8031003a007c00680e701da034405d80b90366151c1bc85630a92019c1f485fb0246027404c8ea5011a3f9a04ecef902ea3a4a04cc41d01323aa47468e690af2061c0884099811a05d4778407f803e003400c80e701da06cc01880991f7e3e8c745807f1f76151c1bc85630a920fa40468f96813306cc018803b010a3edc7cf8e870a8e0de42b1854907d23e4c046c1f703b501ee046807b003e003400c80e701da03440188fbf1f463cbc745807f083a099c0c98fbb01ea151c1bc85630d8a0fa43838f96811b00b4006801d0032048c073809901ce023204cc085005a007409182af1cce05d475b408d855e3aec0ba8e6880f702141578f2c80f301e482e906300fe416203cc07b20b6020482b405d8032007403c805d029a007c04e80ef0036207a03dc03b010a415202ec0b3003e003400c80e701da03bc018867f0d02027c051805f0336001c02e810d0a8e208c4fb80c50cd219d439a8751032201b404689f901b204cc58f405d803203bc00f80a3000e003404f819b01da1a04073867f00be02dc05c807b0b5e0174028806d00c204a43ba405d803a00a401684c9013e19fc2b588230396031450d83e0803f004c00c801d00f20534022809f0132207a00cc00d003e04f42d7805d003a00a401684c9014e15ac09f8018814f00c400e8019037e00a406782da80bb017400f856301e600b400e801906f2029c22b8123003e158c1a4802909920174018846d017604f40ad8153013a472c23284a10392030419c806d03ca0a4438e8337036214643508e40814f007c2b1805d026d020e0b7800880bb007c00c80f101d202b4006875b0ac6157c02c82df22e9008619d80851c05007e053801f001a0de200fc045005a007c00e8019255600a405c8449006211b434086b4803f031c0534019806202ec0109155252204f405380b9005a00a400e800d012e00d440f824b0eb602a405a81c1037e077c2fe8681024600640758059003e01b200cc05901c6006405e851b00da03ec2574021828202ec018805d015a157c010801d005a02dc05c807b2522003404b881f025e042409c405d8282008400e802d016e003404b881f025e0174051816e80bb0504010845b0bbe00c405d80b7017201ec948810901050086006809f0a6602dc05c807b01e2115c02e83790042045406e80df01b20b2409d82870259050609e85ae827f033c343801d0062118209ec029005a007426e8c271e9504ee6fb9011066e404a09cc16f0146020a094c12903620372081c103172d04de025806c81e7015c06a4019803203cc71580851c7903ce19d81d3210d031e006875a809704dc025829081830b145a140bd818e030487f80bd01e604e40da8e108273420c19b8e38826f09cc38e83370609000e0018cbc826b000c0fe40bd800602f206cc00301b1002e3af800a825b000c0de412984c2002a090c0031825047e17d800a80bb0174005411d8006107a08dc0030d9104660018476819b000c06641158006201a087c00324a104363fe800a8217000c0bd410980060b8a082c0030dd903fe001817881fb000c39240fb80060b9a07cc251001503de1fe800a81e7000c2fc40df8006246206ec0030d51036e0018bce81a74b7400540cf800649a2065d147001503263d1800a8183000c60440bfa5a2002a059cd4f001502c63b7800a8153195c00540a38caa002a04fc69700150276329800a8133194400540978c86002a049c641001502460018aac811b000c54e408b80060c0a044c003158d01f6001829c80f7000c180406b80062b42034c0031599019e2d1800a80c7169c005405980060a6202bc003056d014e32d800a8093000c55f40458f82002a012c00d000e011478d8f171e1e0cdc6cc80491036053475c8edf030e34c40008c231dee09940288eef03ee0f5401282b080a3158c3c840499e2e3c2c0408f0e808b3c3c0e78f168083027c00540378cc607c40a34035a5ca002a00dc8a70015004e32e800a800f002c32e806d0016001c7ee80510b52100c2fb904d03ae0122003c00b00a216a48558173188a078c01a8089006606cc0df8ff7000e004c03640078006002c02885a9215631140b98035006606fc7fb81b303c6022411380071eee01c41de903120720cc400d803701e61c6c3fa818e806f3ddc028800700e2006c13580670082011474c8f01049205248038f3d1f5a038415782c3021a40a4824842b106e) (ReplayFast.packedGroup 5 0x140038f991f96075c0d8804105d60222003c06d1f6a001c0dd40058dfe003401a819b000a01b45d281d70ec642f2002c03500da03dc00f8041004a03dc0148005012e009407b800900521784054868101fe0a7c3c68026805300345cb810308b642540d880d6804f00340128fa703961784004819b024a0a9c39a8675004e00342f080a90d0203fc5cb829f0206116c84a81b10341009e93f82830006207a012c00d00da00d40cd8a21143a47da00fc04100a9005e17582a90e561cb485187370ea63d645f48ca506220c4c089842d04d206540708017007a10d42f9401d812e32942388be88037075c6a4811303ae06ac02390f9085a062c13480e1007a07fc73985f2803304c40044003829a000a00ac467013e00545d282292589005604a82c4802706ac28080be801f06ac280850302c5002602b800280030a0c790915118aa01340008032800f043c0904003801e000c0068039001201bc038806d00260efc00383bd01f200b400c819b012e009401f80150dfa0fa4384801d003601cc9708122803b4024819903b01ca02aa00dc51f1f52122c76b401580da198c16880370111003e001801900da37cc01c800d001203e4622800d11ea056a001c0290006006c00740038052006405986810cfe004c04b800d1a62000c07f82cd00be096c00a8283009a157405c8225015e00bc13f89ee800702cc33f801300720754006801d009a000c0f0401d801a00e4059867f00260754003801f0322009c00e804900da0a1c802401f807202cc33f801303aa001c6988823003e04340368061013600ec7ed401f807202cc33f801303aa001c69888230bee00c400f402981661a0433f8039001a004c04b8051005234c40ea8793257a0b3c0278001103e170c095846f08260ddc0218a1b06e900a6009800d0032014406a4019816600e4015810b000e006406680288057044c03680f9005a2e6c0168285004a01a40eb90f8804b01b4012802d03e22eb2012c06d009600345af8025021a2e940eb80951fbe01d48194025804a012c06d83f11759009602e80b100c6024c029809f001a1a0433f810d00da0094015928e80bb044c5d6404b801a00e4012403196562cc42f38b26805b018c058402ba01234c400a8fdf04be1f3408d402981da1d2c698811c804b2e5c0d88b5e80430bac024401fa0a200ec81b401d859206445a1401b8036380c0c2902e8037020419b8e008033008470381d32075000e00c875b06f2006c00180450ac6019402c8001003a01dc09b4003803600643ad83790bbe1a0400f8031003a00a4236866f0005007e000801d00ee00c4340809f07be071c05180828037)) (q (ReplayFast.packedGroup 4 0x2403680050006006c048400380060004004806d000a006c01a80488007000400484f5000a01b4331801b000d0006006800300b201b401f80350016078c02080010362021a005c06d0006072c002802100920aec59440098012024c06980f7001d00260068009007e13f408b80030396002c0028663026a2ffa005c06d000a00dc0f8871680130034004803f0bc6004408b84fd002e03240058f23069201240d89078802f01b40f880688023003401f800307d2089c03681cb000a0064331863f0356352415390f91306011c280818b085a09a4395911b01c20094080877d0bba16dc356846b020d002603680030396001404481ab008e140405f811880070044001808f00da070c00b80cb0011005e0368591000a006c03440118022005c008809301a6003e03680050112003c5c2401180da00440018023003e01a2011c00500da000c01181ab0a02009401b85cf0ace186c069802721de08146a44027822606b40d14025801a02fc0cd401f808207ba00bd1830cfe0112004c009014a01bc1e29015101a0d9c07e4003806a000a003c10505a1000e006800500062d0c010806d0092045c3aa801714221c2408f8b848007003401f800900da066c022867f000e000c08c87d1035a01aa001c567008238ec0d880031fd9001e006806d007e) (q (ReplayFast.packedGroup 2 0x2c001800100ce044c03480050d762e32005c0030002019c02e4003801a002c01f8009001e06c40018b84801f003401f92c50e661e1439587372146045c27e849108ca00745d2400b800216340368005012a049a004c08900da00042c68e7300d5001e0318000800b003401f4003802a016a000c00d0002) (ReplayFast.packedGroup 1 0x80070006044c02e8009000601b400d8b9a80070104000c113000600040368067000a01a40098bac800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32423 : (runProg 6 (evenMask 217) (s32423,get4 s32423 0) p32423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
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
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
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
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h19 h26 h27 h28 h30 h56 h64 h77 h80 h84 h90 h91 h99 h107 h108 h110 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u19 := posOk (f:=f) (i:=19) ((cell (p:=z) (x:=18) (s:=0) (by decide) (by decide)).mpr h19)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u83 := (R u19 Z917 19)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u19 (R u7 (R u1 Z100 1) 7) 19)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s32423 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3895,(R Z7663 u108 108),(R u1 Z4 1)⟩,⟨(R u19 Z980 19),Z5271,(R u19 Z980 19),(R u19 Z980 19)⟩,⟨Z1953,(R Z6040 u77 77),Z1953,Z1953⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6840 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4464,(R Z7824 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5583 u117 117) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),(R Z6292 u77 77),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3203 126),(R (R Z6936 u28 28) u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1600 u91 91),(R Z5713 u117 117),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2401,(R Z6540 u28 28),Z2401,Z2401⟩,⟨Z3472,(R Z7132 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R Z5105 u84 84),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨Z1764,(R (R (R Z5836 u56 56) u120 120) u127 127),Z1764,Z1764⟩,⟨(R Z2660 u99 99),Z6725,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3708,(R (R Z7370 u77 77) u99 99),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4038 u56 56) u120 120),(R Z7728 u108 108),(R u65 Z25 65)⟩,⟨(R Z1073 u117 117),(R (R (R Z5311 u56 56) u120 120) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1987 7),Z6094,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2958 121),Z6861,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z297 u78 78),Z4548,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u121 Z1279 121),(R Z5607 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2228 107),(R Z6340 u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3318,(R Z7009 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4767 u84 84) u127 127),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1643,Z5741,Z1643,Z1643⟩,⟨(R Z2475 u64 64),(R Z6586 u108 108),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3545,(R (R Z7173 u77 77) u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u14 Z759 14),(R (R Z5126 u84 84) u127 127),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨Z1827,(R (R Z5859 u117 117) u127 127),Z1827,Z1827⟩,⟨(R Z2689 u56 56),(R Z6749 u80 80),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3756,(R Z7439 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4179 u56 56) u84 84) u120 120),(R (R Z7753 u28 28) u99 99),(R u1 Z42 1)⟩,⟨Z1108,(R Z5531 u127 127),Z1108,Z1108⟩,⟨Z2041,Z6162,Z2041,Z2041⟩,⟨(R u121 Z3046 121),Z6882,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4632,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5636,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2261,Z6392,Z2261,Z2261⟩,⟨Z3357,(R Z7056 u77 77),Z3357,Z3357⟩⟩,⟨⟨Z559,Z4842,Z559,Z559⟩,⟨(R u65 Z1694 65),Z5769,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),(R (R Z6638 u99 99) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,(R Z7261 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5168 u84 84) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1865 u99 99) u108 108),Z5962,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2731,(R Z6773 u77 77),Z2731,Z2731⟩,⟨Z3806,(R (R Z7472 u80 80) u99 99),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z141,Z4404,Z7786,Z141⟩,⟨Z1129,(R (R Z5563 u56 56) u120 120),Z1129,Z1129⟩,⟨(R Z2081 u120 120),Z6226,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3124,Z6899,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z342 7),Z4676,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u126 Z1541 126),Z5661,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2320,Z6502,Z2320,Z2320⟩,⟨Z3428,(R (R Z7078 u80 80) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u14 Z605 14),(R (R Z4895 u56 56) u120 120),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1746,(R Z5788 u127 127),Z1746,Z1746⟩,⟨Z2599,(R Z6694 u108 108),Z2599,Z2599⟩,⟨Z3642,(R Z7309 u77 77),Z3642,Z3642⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),Z6000,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2816 126),(R Z6799 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3863,(R Z7529 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3978 u84 84),(R (R Z7693 u28 28) u108 108),(R u1 Z12 1)⟩,⟨Z1023,Z5287,Z1023,Z1023⟩,⟨Z1963,Z6056,Z1963,Z1963⟩,⟨(R u57 Z2943 57),(R Z6846 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4500 u117 117),(R (R Z7828 u99 99) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1199,Z5588,Z1199,Z1199⟩,⟨Z2147,(R Z6308 u80 80),Z2147,Z2147⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6941 u80 80),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z4723 u56 56) u120 120),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5726,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2426 u43 43),(R Z6550 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3491,Z7146,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5111 u84 84) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z5842 u127 127),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨(R (R Z2664 u83 83) u99 99),(R Z6732 u77 77),(R (R Z2664 u83 83) u99 99),(R (R Z2664 u83 83) u99 99)⟩,⟨Z3725,(R (R Z7381 u77 77) u99 99),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4140 u84 84),(R Z7736 u28 28),(R u65 Z29 65)⟩,⟨Z1077,Z5513,Z1077,Z1077⟩,⟨(R u7 Z1995 7),Z6114,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),(R (R Z6865 u99 99) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4564,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z5612,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6358,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3323,(R Z7033 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z4778,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨(R Z1656 u80 80),(R Z5746 u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2488,Z6596,Z2488,Z2488⟩,⟨Z3550,(R (R Z7184 u77 77) u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u14 Z771 14),(R Z5140 u84 84),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1832,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1832,Z1832⟩,⟨Z2706,Z6756,Z2706,Z2706⟩,⟨Z3762,(R (R Z7445 u28 28) u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4186 u84 84) u127 127),(R Z7760 u28 28),(R u65 Z62 65)⟩,⟨Z1114,(R (R Z5539 u56 56) u120 120),Z1114,Z1114⟩,⟨(R Z2055 u56 56),(R Z6176 u80 80),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6886 u80 80),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4639 u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1470 u25 25) u30 30),Z5641,(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨(R Z2265 u43 43),Z6452,(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3375,(R (R Z7061 u77 77) u99 99),Z3375,Z3375⟩⟩,⟨⟨Z574,Z4862,Z574,Z574⟩,⟨Z1712,(R Z5775 u117 117),Z1712,Z1712⟩,⟨Z2560,(R Z6648 u99 99),Z2560,Z2560⟩,⟨Z3596,(R Z7283 u108 108),Z3596,Z3596⟩⟩,⟨⟨(R Z859 u83 83),(R Z5172 u84 84),(R Z859 u83 83),(R Z859 u83 83)⟩,⟨Z1871,(R Z5970 u80 80),Z1871,Z1871⟩,⟨Z2741,(R Z6779 u80 80),Z2741,Z2741⟩,⟨Z3821,(R (R Z7483 u80 80) u108 108),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4416,(R Z7797 u99 99),(R Z163 u3 3)⟩,⟨(R u7 Z1139 7),(R Z5568 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2091 57),(R Z6240 u77 77),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6913 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4686,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1557,(R (R Z5684 u56 56) u120 120),Z1557,Z1557⟩,⟨(R (R Z2346 u77 77) u110 110),Z6510,(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3445,Z7087,Z3445,Z3445⟩⟩,⟨⟨Z625,(R (R Z4901 u56 56) u120 120),Z625,Z625⟩,⟨Z1752,Z5821,Z1752,Z1752⟩,⟨Z2610,Z6712,Z2610,Z2610⟩,⟨Z3649,(R (R Z7333 u28 28) u77 77),Z3649,Z3649⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5232 u56 56) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1924,Z6008,Z1924,Z1924⟩,⟨Z2837,Z6804,Z2837,Z2837⟩,⟨Z3873,(R Z7557 u108 108),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4006,(R Z7705 u99 99),(R u1 Z16 1)⟩,⟨Z1044,(R (R Z5295 u56 56) u120 120),Z1044,Z1044⟩,⟨(R Z1972 u110 110),Z6068,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2950 121),Z6851,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u14 Z265 14),Z4523,Z7842,(R u14 Z265 14)⟩,⟨(R Z1207 u56 56),(R Z5594 u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2159 u58 58),(R Z6315 u80 80),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z3232 u64 64),(R Z6985 u99 99),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R Z4730 u127 127),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5732,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2432 107),(R Z6560 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3503,(R (R Z7154 u99 99) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z720 7),(R Z5116 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1819,(R Z5848 u117 117),Z1819,Z1819⟩,⟨Z2670,(R Z6738 u28 28),Z2670,Z2670⟩,⟨Z3732,(R Z7400 u80 80),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4150 u84 84),(R Z7743 u28 28),(R u65 Z33 65)⟩,⟨Z1088,(R Z5517 u117 117),Z1088,Z1088⟩,⟨(R u71 Z2012 71),(R Z6131 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6870 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z4579 u56 56) u120 120),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u27 (R u19 Z1359 19) 27),(R Z5616 u127 127),(R u27 (R u19 Z1359 19) 27),(R u27 (R u19 Z1359 19) 27)⟩,⟨Z2253,Z6368,Z2253,Z2253⟩,⟨Z3333,Z7041,Z3333,Z3333⟩⟩,⟨⟨Z546,Z4814,Z546,Z546⟩,⟨(R u1 Z1663 1),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6612,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3568,Z7203,Z3568,Z3568⟩⟩,⟨⟨Z783,(R Z5149 u84 84),Z783,Z783⟩,⟨Z1836,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z1836,Z1836⟩,⟨(R Z2716 u84 84),Z6762,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3776,(R (R Z7451 u28 28) u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4243 u56 56) u120 120),(R (R Z7765 u28 28) u108 108),(R u65 Z66 65)⟩,⟨Z1119,Z5544,Z1119,Z1119⟩,⟨Z2061,Z6192,Z2061,Z2061⟩,⟨Z3104,(R Z6891 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z334,(R Z4648 u127 127),Z334,Z334⟩,⟨Z1484,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1484,Z1484⟩,⟨Z2299,Z6472,Z2299,Z2299⟩,⟨Z3385,(R Z7068 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R Z593 u80 80),Z4878,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1727,(R Z5779 u117 117),Z1727,Z1727⟩,⟨(R Z2581 u58 58),Z6664,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3614,(R (R Z7295 u77 77) u80 80),Z3614,Z3614⟩⟩,⟨⟨(R u26 Z873 26),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1888,Z5984,Z1888,Z1888⟩,⟨(R u62 Z2777 62),(R (R Z6786 u80 80) u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3833,Z7513,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z185,Z4422,(R Z7802 u99 99),Z185⟩,⟨(R u19 (R u7 Z1146 7) 19),(R (R Z5574 u56 56) u120 120),(R u19 (R u7 Z1146 7) 19),(R u19 (R u7 Z1146 7) 19)⟩,⟨(R Z2105 u43 43),(R Z6260 u77 77),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u62 Z3182 62),(R (R Z6922 u28 28) u77 77),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4699 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u27 Z1565 27),Z5696,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u62 Z2356 62),(R Z6518 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3451,(R Z7091 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u14 Z657 14),(R Z5065 u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1756,Z5826,Z1756,Z1756⟩,⟨Z2619,(R Z6716 u80 80),Z2619,Z2619⟩,⟨Z3670,(R (R Z7353 u28 28) u77 77),Z3670,Z3670⟩⟩,⟨⟨(R u27 (R u19 Z926 19) 27),Z5248,(R u27 (R u19 Z926 19) 27),(R u27 (R u19 Z926 19) 27)⟩,⟨Z1934,(R Z6016 u108 108),Z1934,Z1934⟩,⟨Z2843,(R Z6825 u108 108),Z2843,Z2843⟩,⟨Z3877,(R Z7639 u108 108),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4020,(R Z7715 u99 99),(R u65 Z20 65)⟩,⟨Z1051,(R (R Z5304 u56 56) u120 120),Z1051,Z1051⟩,⟨Z1977,Z6080,Z1977,Z1977⟩,⟨(R u121 Z2954 121),(R Z6856 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z292,(R (R Z4542 u56 56) u120 120),Z7848,Z292⟩,⟨(R (R Z1230 u84 84) u120 120),Z5600,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2183 u108 108) u110 110),(R (R Z6324 u80 80) u99 99),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u126 Z3303 126),(R Z6996 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z470,(R Z4761 u84 84),Z470,Z470⟩,⟨Z1634,Z5736,Z1634,Z1634⟩,⟨Z2461,(R Z6574 u99 99),Z2461,Z2461⟩,⟨Z3519,Z7164,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z748 71),(R Z5121 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1823,(R Z5852 u127 127),Z1823,Z1823⟩,⟨Z2680,Z6743,Z2680,Z2680⟩,⟨Z3739,(R Z7409 u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4171 u84 84),(R (R Z7749 u28 28) u99 99),(R u1 Z37 1)⟩,⟨Z1103,Z5524,Z1103,Z1103⟩,⟨(R u71 Z2023 71),Z6152,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),Z6876,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4587 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5630,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2257,Z6380,Z2257,Z2257⟩,⟨Z3351,Z7048,Z3351,Z3351⟩⟩,⟨⟨Z551,(R Z4825 u127 127),Z551,Z551⟩,⟨(R u1 Z1674 1),(R (R Z5765 u56 56) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2518 57),Z6622,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3574,(R Z7244 u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u19 (R u1 Z823 1) 19),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u19 (R u1 Z823 1) 19),(R u19 (R u1 Z823 1) 19)⟩,⟨Z1856,Z5954,Z1856,Z1856⟩,⟨Z2722,(R (R Z6769 u28 28) u77 77),Z2722,Z2722⟩,⟨Z3783,(R Z7463 u80 80),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4390,(R Z7772 u108 108),(R u65 Z70 65)⟩,⟨Z1125,(R Z5550 u127 127),Z1125,Z1125⟩,⟨Z2074,Z6212,Z2074,Z2074⟩,⟨Z3119,Z6895,Z3119,Z3119⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4664 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1498 u77 77),(R Z5652 u127 127),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2313,Z6492,Z2313,Z2313⟩,⟨Z3422,(R Z7073 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4888 u127 127),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1740,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1740,Z1740⟩,⟨(R Z2586 u58 58),(R Z6676 u108 108),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3620,(R (R (R Z7300 u77 77) u80 80) u99 99),Z3620,Z3620⟩⟩,⟨⟨(R u26 Z882 26),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1897,(R Z5992 u28 28),Z1897,Z1897⟩,⟨(R u62 Z2790 62),Z6794,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3858,(R Z7522 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4452,(R Z7813 u108 108),(R Z191 u84 84)⟩,⟨(R u71 Z1163 71),(R (R Z5578 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),(R Z6272 u77 77),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3197 126),(R Z6927 u77 77),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4706 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u27 Z1572 27),(R (R Z5705 u56 56) u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6532,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3456,(R Z7124 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u14 Z667 14),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1760,(R (R (R Z5832 u56 56) u117 117) u120 120),Z1760,Z1760⟩,⟨(R u19 Z2632 19),(R Z6721 u28 28),(R u19 Z2632 19),(R u19 Z2632 19)⟩,⟨Z3691,(R (R (R Z7358 u28 28) u77 77) u108 108),Z3691,Z3691⟩⟩,⟨⟨(R u19 Z973 19),(R (R Z5265 u56 56) u120 120),(R u19 Z973 19),(R u19 Z973 19)⟩,⟨Z1943,Z6028,Z1943,Z1943⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6832 u99 99),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z3881,(R (R Z7648 u28 28) u108 108),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3903 u84 84),(R Z7688 u28 28),(R u1 Z5 1)⟩,⟨Z982,(R Z5273 u117 117),Z982,Z982⟩,⟨Z1954,(R Z6044 u80 80),Z1954,Z1954⟩,⟨(R u57 Z2938 57),(R (R Z6841 u28 28) u99 99),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4467 u127 127),(R Z7825 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1177 u83 83),(R (R Z5584 u56 56) u120 120),(R Z1177 u83 83),(R Z1177 u83 83)⟩,⟨Z2136,(R Z6294 u80 80),Z2136,Z2136⟩,⟨(R u126 Z3204 126),(R Z6937 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4716 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5714 u56 56) u120 120),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2404,(R (R Z6542 u28 28) u99 99),Z2404,Z2404⟩,⟨Z3473,(R (R Z7133 u28 28) u108 108),Z3473,Z3473⟩⟩,⟨⟨Z705,(R Z5107 u84 84),Z705,Z705⟩,⟨Z1771,(R Z5837 u127 127),Z1771,Z1771⟩,⟨(R Z2661 u83 83),(R Z6727 u108 108),(R Z2661 u83 83),(R Z2661 u83 83)⟩,⟨Z3710,(R (R Z7377 u77 77) u99 99),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4042,(R Z7733 u28 28),(R u65 Z26 65)⟩,⟨(R Z1074 u117 117),Z5509,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1990 7),Z6100,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2959 121),Z6862,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4551 u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u121 Z1280 121),Z5609,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2234 107),(R Z6342 u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3319,(R Z7012 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4771,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1650,(R Z5742 u127 127),Z1650,Z1650⟩,⟨(R Z2477 u64 64),(R Z6588 u108 108),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3546,(R (R Z7178 u28 28) u77 77),Z3546,Z3546⟩⟩,⟨⟨(R u14 Z761 14),(R Z5133 u84 84),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1828,(R (R Z5860 u56 56) u120 120),Z1828,Z1828⟩,⟨Z2694,Z6750,Z2694,Z2694⟩,⟨Z3757,(R (R Z7440 u80 80) u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4180 u56 56) u84 84) u120 120),(R (R Z7755 u28 28) u108 108),(R u1 Z43 1)⟩,⟨Z1109,Z5535,Z1109,Z1109⟩,⟨Z2048,Z6164,Z2048,Z2048⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6883,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4635 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1447,(R Z5637 u127 127),Z1447,Z1447⟩,⟨Z2262,Z6394,Z2262,Z2262⟩,⟨Z3359,(R (R Z7058 u28 28) u77 77),Z3359,Z3359⟩⟩,⟨⟨Z561,(R (R Z4846 u56 56) u120 120),Z561,Z561⟩,⟨(R u65 Z1695 65),(R (R Z5771 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),(R (R Z6640 u99 99) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3593,(R Z7265 u99 99),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1866 u99 99) u108 108),Z5964,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2732,(R (R Z6775 u77 77) u108 108),Z2732,Z2732⟩,⟨Z3808,(R (R Z7475 u80 80) u108 108),Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z160,(R Z4406 u117 117),(R Z7787 u108 108),Z160⟩,⟨(R u7 Z1132 7),(R Z5565 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2082 u120 120),Z6228,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6900,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4682 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5668 u117 117),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2332,Z6504,Z2332,Z2332⟩,⟨Z3430,(R Z7081 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R u14 Z606 14),(R Z4897 u127 127),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1749,Z5817,Z1749,Z1749⟩,⟨Z2602,(R Z6700 u108 108),Z2602,Z2602⟩,⟨Z3644,(R (R Z7313 u77 77) u99 99),Z3644,Z3644⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5222,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),(R Z6002 u99 99),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z2818 126),Z6800,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3864,(R Z7535 u108 108),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3980 u84 84),(R Z7695 u28 28),(R u1 Z13 1)⟩,⟨Z1032,(R Z5288 u117 117),Z1032,Z1032⟩,⟨Z1966,Z6058,Z1966,Z1966⟩,⟨(R u57 Z2945 57),Z6848,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4502 u56 56) u120 120),(R (R Z7829 u99 99) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1203,Z5590,Z1203,Z1203⟩,⟨Z2151,(R (R Z6310 u28 28) u80 80),Z2151,Z2151⟩,⟨Z3228,(R (R Z6942 u80 80) u108 108),Z3228,Z3228⟩⟩,⟨⟨Z440,(R (R Z4724 u56 56) u120 120),Z440,Z440⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5728 u117 117),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R Z2427 u43 43),(R Z6552 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3498,Z7147,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z5843 u117 117),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨(R (R Z2665 u83 83) u99 99),(R Z6733 u80 80),(R (R Z2665 u83 83) u99 99),(R (R Z2665 u83 83) u99 99)⟩,⟨Z3726,(R (R Z7384 u77 77) u108 108),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4142 u84 84),(R (R Z7737 u28 28) u108 108),(R u65 Z30 65)⟩,⟨Z1079,Z5514,Z1079,Z1079⟩,⟨(R u7 Z1996 7),Z6124,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),(R Z6866 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4570,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5613 u117 117),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),Z6360,(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,⟨Z3326,(R Z7037 u77 77),Z3326,Z3326⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4781 u56 56) u120 120),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1657 u80 80),(R (R (R Z5747 u56 56) u117 117) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6600,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3563,(R (R Z7192 u28 28) u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u14 Z772 14),(R Z5141 u84 84),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1833,(R (R Z5866 u56 56) u120 120),Z1833,Z1833⟩,⟨(R Z2713 u120 120),Z6758,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3763,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4188 u84 84) u127 127),(R Z7761 u28 28),(R u65 Z63 65)⟩,⟨Z1115,Z5540,Z1115,Z1115⟩,⟨(R Z2056 u56 56),Z6178,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6887,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4640 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1471 u30 30),(R Z5642 u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2267 u43 43),Z6460,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3378,(R Z7063 u77 77),Z3378,Z3378⟩⟩,⟨⟨Z575,(R (R Z4865 u56 56) u120 120),Z575,Z575⟩,⟨Z1723,(R (R Z5776 u56 56) u120 120),Z1723,Z1723⟩,⟨Z2564,(R Z6652 u99 99),Z2564,Z2564⟩,⟨Z3609,(R Z7287 u108 108),Z3609,Z3609⟩⟩,⟨⟨Z864,(R (R Z5174 u84 84) u117 117),Z864,Z864⟩,⟨Z1876,(R Z5972 u80 80),Z1876,Z1876⟩,⟨Z2744,(R Z6782 u80 80),Z2744,Z2744⟩,⟨Z3823,(R (R Z7484 u80 80) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z4418 u127 127),(R Z7798 u99 99),(R Z164 u3 3)⟩,⟨(R u19 (R u7 Z1141 7) 19),(R (R Z5569 u56 56) u120 120),(R u19 (R u7 Z1141 7) 19),(R u19 (R u7 Z1141 7) 19)⟩,⟨(R u57 Z2093 57),(R Z6248 u77 77),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6918 u77 77),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4688,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u27 Z1560 27),(R (R Z5690 u56 56) u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2347 u77 77),Z6512,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3446,(R Z7088 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R u14 Z653 14),(R Z5059 u84 84),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1753,(R Z5822 u127 127),Z1753,Z1753⟩,⟨Z2611,Z6713,Z2611,Z2611⟩,⟨Z3651,(R (R Z7339 u77 77) u108 108),Z3651,Z3651⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5234 u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1925,Z6010,Z1925,Z1925⟩,⟨Z2839,Z6805,Z2839,Z2839⟩,⟨Z3874,(R Z7561 u108 108),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4010,(R Z7708 u108 108),(R u1 Z17 1)⟩,⟨Z1046,(R Z5299 u117 117),Z1046,Z1046⟩,⟨(R Z1974 u110 110),Z6072,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2951 121),(R Z6852 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u14 Z267 14),Z4530,(R Z7843 u108 108),(R u14 Z267 14)⟩,⟨Z1210,(R (R Z5595 u56 56) u120 120),Z1210,Z1210⟩,⟨(R Z2161 u58 58),(R Z6316 u80 80),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R Z3233 u64 64),(R Z6988 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4732 u127 127),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5733,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2434 107),(R Z6562 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3505,Z7158,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z722 7),(R Z5117 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1820,(R (R Z5849 u117 117) u127 127),Z1820,Z1820⟩,⟨Z2674,Z6739,Z2674,Z2674⟩,⟨Z3733,(R (R Z7404 u80 80) u99 99),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4152 u84 84),(R (R Z7744 u28 28) u108 108),(R u65 Z34 65)⟩,⟨Z1095,(R (R Z5518 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u71 Z2013 71),(R Z6132 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6872,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4580 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),Z5625,(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,⟨Z2254,Z6370,Z2254,Z2254⟩,⟨Z3337,(R Z7043 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z547,Z4815,Z547,Z547⟩,⟨(R u1 Z1666 1),(R Z5752 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z6614 u108 108),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3569,(R Z7211 u108 108),Z3569,Z3569⟩⟩,⟨⟨Z811,(R Z5150 u84 84),Z811,Z811⟩,⟨Z1837,(R (R Z5871 u117 117) u127 127),Z1837,Z1837⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6764 u77 77) u80 80),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3778,(R (R Z7457 u80 80) u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4244 u56 56) u120 120),(R Z7768 u28 28),(R u65 Z67 65)⟩,⟨Z1121,Z5545,Z1121,Z1121⟩,⟨Z2067,(R Z6194 u28 28),Z2067,Z2067⟩,⟨Z3106,Z6892,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z335 7),(R Z4660 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1495,(R (R Z5649 u117 117) u127 127),Z1495,Z1495⟩,⟨Z2304,Z6476,Z2304,Z2304⟩,⟨Z3386,(R Z7070 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4882 u127 127),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1729,(R (R Z5780 u56 56) u120 120),Z1729,Z1729⟩,⟨(R Z2582 u58 58),Z6666,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3615,(R (R (R Z7297 u28 28) u77 77) u80 80),Z3615,Z3615⟩⟩,⟨⟨(R u26 Z875 26),(R Z5181 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1893,Z5986,Z1893,Z1893⟩,⟨(R u62 Z2780 62),(R Z6788 u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3835,(R Z7515 u99 99),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4431,(R Z7804 u108 108),(R Z188 u84 84)⟩,⟨(R u19 (R u7 Z1148 7) 19),Z5575,(R u19 (R u7 Z1148 7) 19),(R u19 (R u7 Z1148 7) 19)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6264 u77 77),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 Z3191 62),(R Z6923 u77 77),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4700 u56 56) u120 120),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u27 Z1566 27),(R (R Z5699 u56 56) u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6520 u108 108),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3452,(R Z7114 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u14 Z659 14),(R Z5066 u84 84),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1757,(R Z5828 u117 117),Z1757,Z1757⟩,⟨(R u19 Z2620 19),Z6717,(R u19 Z2620 19),(R u19 Z2620 19)⟩,⟨Z3675,(R (R (R Z7355 u28 28) u77 77) u99 99),Z3675,Z3675⟩⟩,⟨⟨(R u27 (R u19 Z928 19) 27),(R (R Z5255 u56 56) u120 120),(R u27 (R u19 Z928 19) 27),(R u27 (R u19 Z928 19) 27)⟩,⟨Z1936,Z6020,Z1936,Z1936⟩,⟨(R Z2848 u56 56),(R Z6829 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3878,(R Z7643 u28 28),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4022,(R Z7719 u108 108),(R u65 Z21 65)⟩,⟨Z1054,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1054,Z1054⟩,⟨(R u7 Z1981 7),Z6084,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),Z6857,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4543 u56 56) u120 120),(R Z7849 u108 108),(R Z294 u78 78)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5602,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z6328 u80 80),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R u126 Z3306 126),(R (R Z6997 u28 28) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z481,(R Z4762 u84 84),Z481,Z481⟩,⟨Z1637,(R Z5737 u127 127),Z1637,Z1637⟩,⟨Z2463,(R Z6576 u99 99),Z2463,Z2463⟩,⟨Z3521,Z7165,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z749 71),(R Z5122 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1824,(R (R Z5854 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2681,(R Z6744 u108 108),Z2681,Z2681⟩,⟨Z3741,(R (R Z7424 u28 28) u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4172 u84 84),(R (R (R Z7750 u28 28) u99 99) u108 108),(R u1 Z38 1)⟩,⟨Z1105,Z5525,Z1105,Z1105⟩,⟨(R Z2024 u99 99),(R Z6154 u108 108),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 (R u27 Z3022 27) 57),Z6877,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4588 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5631 u127 127),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2258,Z6382,Z2258,Z2258⟩,⟨Z3352,(R Z7049 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z553,Z4828,Z553,Z553⟩,⟨(R u1 Z1677 1),Z5766,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2522 57),Z6628,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3575,(R Z7251 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u19 (R u1 Z827 1) 19),(R Z5155 u84 84),(R u19 (R u1 Z827 1) 19),(R u19 (R u1 Z827 1) 19)⟩,⟨Z1857,Z5956,Z1857,Z1857⟩,⟨Z2723,(R Z6770 u77 77),Z2723,Z2723⟩,⟨Z3799,(R (R Z7464 u80 80) u108 108),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4391,(R Z7777 u99 99),(R u65 Z71 65)⟩,⟨Z1126,Z5559,Z1126,Z1126⟩,⟨(R Z2077 u120 120),Z6216,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z3120 u108 108),Z6896,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z339 7),Z4666,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1499 u77 77),Z5655,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2316,(R Z6494 u28 28),Z2316,Z2316⟩,⟨Z3424,(R Z7074 u80 80),Z3424,Z3424⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4889,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1741,(R (R Z5785 u117 117) u127 127),Z1741,Z1741⟩,⟨Z2589,Z6680,Z2589,Z2589⟩,⟨Z3632,(R (R Z7302 u77 77) u80 80),Z3632,Z3632⟩⟩,⟨⟨Z887,(R (R Z5188 u84 84) u117 117),Z887,Z887⟩,⟨Z1902,Z5994,Z1902,Z1902⟩,⟨(R u62 Z2792 62),Z6795,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3859,(R Z7523 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4456 u117 117),(R Z7821 u99 99),(R Z192 u84 84)⟩,⟨(R u71 Z1165 71),(R Z5580 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6276 u77 77),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3199 126),(R (R Z6928 u77 77) u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4707 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1577,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1577,Z1577⟩,⟨(R u62 Z2365 62),(R Z6534 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3458,Z7126,Z3458,Z3458⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R Z5071 u84 84),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1761,(R Z5833 u117 117),Z1761,Z1761⟩,⟨(R u19 Z2633 19),Z6722,(R u19 Z2633 19),(R u19 Z2633 19)⟩,⟨Z3696,(R (R Z7360 u28 28) u77 77),Z3696,Z3696⟩⟩,⟨⟨(R u19 Z974 19),Z5266,(R u19 Z974 19),(R u19 Z974 19)⟩,⟨Z1948,Z6030,Z1948,Z1948⟩,⟨(R (R Z2874 u117 117) u120 120),Z6834,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3882,(R Z7656 u108 108),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3907,(R Z7689 u28 28),(R u1 Z6 1)⟩,⟨Z983,(R (R Z5274 u56 56) u120 120),Z983,Z983⟩,⟨Z1957,Z6046,Z1957,Z1957⟩,⟨(R u57 Z2939 57),(R Z6843 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4468 u127 127),(R Z7826 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1182,Z1182⟩,⟨Z2140,(R Z6304 u80 80),Z2140,Z2140⟩,⟨(R u126 Z3206 126),(R Z6938 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4720 u117 117) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1602 u91 91) u127 127),Z5715,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2415,(R (R Z6544 u28 28) u99 99),Z2415,Z2415⟩,⟨Z3475,(R Z7141 u108 108),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z707 7),(R Z5108 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1787 u3 3) u43 43),(R (R Z5840 u56 56) u120 120),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨(R (R Z2662 u83 83) u99 99),Z6729,(R (R Z2662 u83 83) u99 99),(R (R Z2662 u83 83) u99 99)⟩,⟨Z3713,(R (R Z7378 u77 77) u99 99),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4046 u127 127),(R (R Z7734 u28 28) u99 99),(R u65 Z27 65)⟩,⟨(R Z1075 u117 117),Z5510,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1992 7),(R Z6108 u77 77),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2960 121),(R Z6863 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4560,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5610,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),(R Z6348 u80 80),(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,⟨Z3321,(R (R Z7018 u99 99) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4772,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1653 u80 80),(R Z5743 u117 117),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2478 u64 64),Z6592,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3547,(R Z7179 u77 77),Z3547,Z3547⟩⟩,⟨⟨(R u14 Z769 14),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u14 Z769 14),(R u14 Z769 14)⟩,⟨Z1829,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1829,Z1829⟩,⟨Z2695,(R Z6754 u28 28),Z2695,Z2695⟩,⟨Z3759,(R Z7442 u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4182 u84 84),(R Z7758 u28 28),(R u1 Z44 1)⟩,⟨Z1110,Z5537,Z1110,Z1110⟩,⟨Z2052,Z6168,Z2052,Z2052⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6884,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4636 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1461,(R Z5639 u117 117),Z1461,Z1461⟩,⟨(R Z2263 u43 43),Z6395,(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3372,(R Z7059 u77 77),Z3372,Z3372⟩⟩,⟨⟨Z564,Z4854,Z564,Z564⟩,⟨(R u65 Z1703 65),Z5772,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),(R Z6644 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3594,(R Z7268 u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z854 65),(R Z5170 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5966 u77 77),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2735,(R Z6777 u77 77),Z2735,Z2735⟩,⟨Z3809,(R (R Z7479 u80 80) u108 108),Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4411 u56 56) u120 120),(R Z7792 u108 108),Z161⟩,⟨(R u19 (R u7 Z1135 7) 19),Z5566,(R u19 (R u7 Z1135 7) 19),(R u19 (R u7 Z1135 7) 19)⟩,⟨Z2083,Z6232,Z2083,Z2083⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6901 u77 77),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4683 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1553,(R (R Z5669 u56 56) u120 120),Z1553,Z1553⟩,⟨(R (R Z2344 u77 77) u110 110),(R Z6506 u99 99),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3433,Z7084,Z3433,Z3433⟩⟩,⟨⟨(R u14 Z609 14),(R (R (R Z4898 u56 56) u117 117) u120 120),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1750,(R Z5819 u117 117),Z1750,Z1750⟩,⟨Z2607,Z6708,Z2607,Z2607⟩,⟨Z3645,(R (R Z7316 u77 77) u108 108),Z3645,Z3645⟩⟩,⟨⟨(R Z913 u84 84),Z5227,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1922 u117 117),(R Z6004 u99 99),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2825,Z6801,Z2825,Z2825⟩,⟨Z3866,Z7538,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3996,(R Z7698 u99 99),(R u1 Z14 1)⟩,⟨Z1038,(R (R Z5289 u56 56) u120 120),Z1038,Z1038⟩,⟨Z1969,Z6060,Z1969,Z1969⟩,⟨(R (R u57 (R Z2948 u25 25) 57) u58 58),(R Z6849 u99 99),(R (R u57 (R Z2948 u25 25) 57) u58 58),(R (R u57 (R Z2948 u25 25) 57) u58 58)⟩⟩,⟨⟨Z247,(R (R Z4504 u56 56) u120 120),(R Z7837 u108 108),Z247⟩,⟨(R Z1205 u56 56),Z5591,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2154,(R (R Z6311 u28 28) u80 80),Z2154,Z2154⟩,⟨Z3229,(R Z6955 u108 108),Z3229,Z3229⟩⟩,⟨⟨(R u14 Z441 14),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u14 Z441 14),(R u14 Z441 14)⟩,⟨Z1606,(R (R Z5729 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u107 Z2428 107),(R (R Z6554 u28 28) u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3500,(R Z7148 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5114 u84 84) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1791 u3 3) u43 43),(R (R Z5844 u56 56) u120 120),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2666,Z6734,Z2666,Z2666⟩,⟨Z3727,(R (R Z7393 u77 77) u108 108),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4144 u84 84),(R Z7740 u28 28),(R u65 Z31 65)⟩,⟨Z1082,Z5515,Z1082,Z1082⟩,⟨(R u7 Z1997 7),Z6126,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2964 121),(R Z6867 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4576 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5614 u56 56) u120 120),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),(R Z6362 u28 28),(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,⟨Z3327,(R Z7038 u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u107 Z526 107),Z4782,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1658 u80 80),(R Z5748 u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R Z6602 u99 99),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3564,(R (R Z7195 u80 80) u99 99),Z3564,Z3564⟩⟩,⟨⟨(R u14 Z774 14),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1834,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1834,Z1834⟩,⟨(R (R Z2714 u84 84) u120 120),Z6759,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3764,(R (R Z7448 u28 28) u80 80),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4236,(R Z7762 u28 28),(R u65 Z64 65)⟩,⟨Z1116,(R Z5541 u127 127),Z1116,Z1116⟩,⟨Z2057,Z6180,Z2057,Z2057⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6889,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4644,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1472 u25 25) u30 30),(R (R Z5644 u56 56) u120 120),(R (R Z1472 u25 25) u30 30),(R (R Z1472 u25 25) u30 30)⟩,⟨Z2295,Z6464,Z2295,Z2295⟩,⟨Z3382,(R (R Z7064 u77 77) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z580,Z4866,Z580,Z580⟩,⟨Z1724,Z5777,Z1724,Z1724⟩,⟨Z2573,Z6656,Z2573,Z2573⟩,⟨Z3610,(R Z7288 u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u26 Z866 26),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1879,Z5974,Z1879,Z1879⟩,⟨Z2745,(R (R Z6783 u28 28) u80 80),Z2745,Z2745⟩,⟨Z3825,Z7503,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),(R Z4419 u127 127),(R (R Z7799 u99 99) u108 108),(R Z166 u3 3)⟩,⟨(R u7 Z1143 7),Z5570,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2100 57),(R Z6252 u77 77),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6920 u77 77),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4696 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1563,(R Z5692 u127 127),Z1563,Z1563⟩,⟨(R u62 Z2351 62),Z6514,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3447,Z7089,Z3447,Z3447⟩⟩,⟨⟨(R u14 Z654 14),(R Z5061 u84 84),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1754,(R Z5824 u117 117),Z1754,Z1754⟩,⟨Z2612,Z6714,Z2612,Z2612⟩,⟨Z3653,(R (R Z7346 u77 77) u99 99),Z3653,Z3653⟩⟩,⟨⟨(R u27 (R u19 Z919 19) 27),Z5245,(R u27 (R u19 Z919 19) 27),(R u27 (R u19 Z919 19) 27)⟩,⟨Z1928,Z6012,Z1928,Z1928⟩,⟨Z2840,Z6820,Z2840,Z2840⟩,⟨Z3875,(R Z7562 u108 108),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4012,(R Z7713 u99 99),(R (R u1 Z18 1) u3 3)⟩,⟨Z1047,(R (R Z5300 u56 56) u120 120),Z1047,Z1047⟩,⟨(R Z1975 u110 110),(R Z6074 u99 99),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2952 121),Z6854,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z270,Z4534,(R Z7844 u108 108),Z270⟩,⟨Z1222,Z5596,Z1222,Z1222⟩,⟨(R Z2162 u58 58),(R Z6320 u80 80),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3234 u64 64),Z6990,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4751 u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5734 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2451 u127 127),(R Z6568 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3506,(R Z7159 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z723 7),(R Z5119 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1821,(R (R Z5850 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2675,Z6740,Z2675,Z2675⟩,⟨Z3735,(R Z7406 u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z35,(R Z4160 u84 84),(R Z7746 u28 28),Z35⟩,⟨(R Z1097 u30 30),Z5519,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2018 71),Z6136,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,(R Z6874 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z319 71),Z4582,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1439,Z5626,Z1439,Z1439⟩,⟨Z2255,(R Z6374 u99 99),Z2255,Z2255⟩,⟨Z3339,Z7044,Z3339,Z3339⟩⟩,⟨⟨Z548,Z4816,Z548,Z548⟩,⟨(R u1 Z1668 1),Z5761,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2509 57),(R Z6616 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,(R Z7228 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u19 (R u1 Z814 1) 19),(R Z5151 u84 84),(R u19 (R u1 Z814 1) 19),(R u19 (R u1 Z814 1) 19)⟩,⟨Z1838,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1838,Z1838⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6765 u77 77),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3780,(R Z7459 u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4248,(R Z7769 u99 99),(R u65 Z68 65)⟩,⟨Z1123,(R Z5547 u117 117),Z1123,Z1123⟩,⟨Z2069,Z6200,Z2069,Z2069⟩,⟨Z3115,Z6893,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4662 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1496 u77 77),(R (R Z5650 u56 56) u120 120),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2308,(R Z6480 u108 108),Z2308,Z2308⟩,⟨Z3388,(R Z7071 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4883,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1734,Z5781,Z1734,Z1734⟩,⟨(R Z2584 u58 58),Z6672,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3616,(R (R Z7298 u77 77) u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u26 Z878 26),(R (R Z5182 u84 84) u127 127),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1894,Z5988,Z1894,Z1894⟩,⟨(R u62 Z2781 62),(R (R Z6789 u80 80) u108 108),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3841,(R Z7518 u108 108),Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z189,Z4439,(R Z7808 u108 108),Z189⟩,⟨(R u7 Z1149 7),(R Z5576 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),(R (R Z6266 u77 77) u99 99),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6924 u77 77),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z387,Z4702,Z387,Z387⟩,⟨Z1569,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1569,Z1569⟩,⟨(R u62 Z2360 62),Z6524,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3454,Z7120,Z3454,Z3454⟩⟩,⟨⟨(R u14 Z663 14),(R Z5068 u84 84),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1758,(R (R Z5829 u56 56) u120 120),Z1758,Z1758⟩,⟨(R u19 Z2623 19),Z6719,(R u19 Z2623 19),(R u19 Z2623 19)⟩,⟨Z3677,(R (R Z7356 u28 28) u77 77),Z3677,Z3677⟩⟩,⟨⟨(R u19 (R Z940 u3 3) 19),Z5262,(R u19 (R Z940 u3 3) 19),(R u19 (R Z940 u3 3) 19)⟩,⟨Z1937,Z6022,Z1937,Z1937⟩,⟨(R Z2850 u56 56),Z6830,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3879,(R Z7646 u28 28),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4026,(R Z7723 u108 108),(R u65 Z22 65)⟩,⟨Z1070,(R Z5308 u117 117),Z1070,Z1070⟩,⟨(R u7 Z1984 7),(R Z6086 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),Z6858,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4544 u56 56) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5605 u56 56) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2187 u110 110),(R Z6332 u80 80),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6999 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4764 u84 84) u117 117),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1639,(R Z5739 u117 117),Z1639,Z1639⟩,⟨Z2467,Z6580,Z2467,Z2467⟩,⟨Z3524,(R Z7167 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5123 u84 84) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1825,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1825,Z1825⟩,⟨Z2682,Z6746,Z2682,Z2682⟩,⟨Z3750,(R (R Z7430 u80 80) u108 108),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4176 u84 84) u117 117),(R (R Z7751 u28 28) u99 99),(R u1 Z39 1)⟩,⟨Z1106,Z5527,Z1106,Z1106⟩,⟨Z2030,(R Z6156 u108 108),Z2030,Z2030⟩,⟨(R u57 Z3029 57),(R Z6878 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4624,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5634 u117 117),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2259,Z6384,Z2259,Z2259⟩,⟨Z3353,(R (R Z7053 u77 77) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z555,(R (R Z4835 u56 56) u120 120),Z555,Z555⟩,⟨(R u1 Z1678 1),(R Z5767 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2535 121),(R Z6632 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3579,(R Z7252 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5156 u84 84) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1860,Z5958,Z1860,Z1860⟩,⟨Z2726,(R Z6771 u77 77),Z2726,Z2726⟩,⟨Z3803,(R (R Z7469 u80 80) u99 99),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4392,(R (R Z7778 u99 99) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1127,Z5561,Z1127,Z1127⟩,⟨(R Z2079 u120 120),(R Z6218 u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3121 u108 108),(R Z6897 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4671 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 Z1530 126),Z5656,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2318,(R Z6496 u28 28),Z2318,Z2318⟩,⟨Z3425,(R (R Z7075 u80 80) u99 99),Z3425,Z3425⟩⟩,⟨⟨(R u14 Z602 14),(R (R Z4891 u56 56) u120 120),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1743,(R (R Z5786 u56 56) u120 120),Z1743,Z1743⟩,⟨Z2590,Z6688,Z2590,Z2590⟩,⟨Z3633,(R (R (R Z7303 u77 77) u80 80) u108 108),Z3633,Z3633⟩⟩,⟨⟨Z897,(R (R (R Z5189 u84 84) u117 117) u127 127),Z897,Z897⟩,⟨(R Z1918 u117 117),Z5996,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R Z2795 u56 56),(R Z6796 u28 28),(R Z2795 u56 56),(R Z2795 u56 56)⟩,⟨Z3860,(R Z7526 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4459 u56 56) u120 120),(R Z7822 u99 99),Z194⟩,⟨(R u71 Z1169 71),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z6280 u77 77) u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3200 126),(R Z6932 u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4708 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1581,Z5711,Z1581,Z1581⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6536 u28 28),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3469,(R Z7128 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z5102 u84 84),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1762,(R (R Z5834 u117 117) u127 127),Z1762,Z1762⟩,⟨Z2640,Z6723,Z2640,Z2640⟩,⟨Z3706,(R (R Z7363 u77 77) u99 99),Z3706,Z3706⟩⟩,⟨⟨(R u19 Z976 19),Z5269,(R u19 Z976 19),(R u19 Z976 19)⟩,⟨Z1950,Z6032,Z1950,Z1950⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6835 u108 108),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z3883,Z7659,Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3963 u56 56) u120 120),(R Z7692 u28 28),(R u1 Z7 1)⟩,⟨Z989,Z5275,Z989,Z989⟩,⟨Z1962,Z6048,Z1962,Z1962⟩,⟨(R u57 Z2940 57),(R (R Z6844 u28 28) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4494,(R (R Z7827 u99 99) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1193,(R Z5586 u127 127),Z1193,Z1193⟩,⟨Z2141,(R Z6306 u80 80),Z2141,Z2141⟩,⟨(R u126 Z3208 126),(R (R Z6939 u80 80) u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4722 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1603 u127 127),Z5725,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2423 u43 43),(R Z6548 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3489,(R Z7145 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z710 7),(R Z5110 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1788 u3 3),Z5841,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R Z2663 u83 83) u99 99),Z6731,(R (R Z2663 u83 83) u99 99),(R (R Z2663 u83 83) u99 99)⟩,⟨Z3715,(R (R (R Z7379 u77 77) u99 99) u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4136 u84 84),(R Z7735 u28 28),(R u65 Z28 65)⟩,⟨Z1076,Z5511,Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R Z6112 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),(R Z6864 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4562,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5611,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),Z6356,(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,⟨Z3322,(R Z7031 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z493,Z4774,Z493,Z493⟩,⟨(R Z1655 u80 80),(R (R Z5744 u56 56) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2480 u64 64),Z6594,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3548,(R (R Z7181 u77 77) u99 99),Z3548,Z3548⟩⟩,⟨⟨(R u14 Z770 14),(R Z5138 u84 84),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1831,(R Z5862 u127 127),Z1831,Z1831⟩,⟨Z2700,Z6755,Z2700,Z2700⟩,⟨Z3760,(R (R Z7444 u28 28) u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4184 u84 84),(R (R Z7759 u28 28) u108 108),(R u1 Z45 1)⟩,⟨Z1113,(R Z5538 u117 117),Z1113,Z1113⟩,⟨(R Z2053 u56 56),(R Z6172 u77 77),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3071,(R Z6885 u77 77),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4638 u56 56) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1469 u25 25) u30 30),(R (R Z5640 u56 56) u120 120),(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,⟨(R Z2264 u43 43),Z6400,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3373,(R Z7060 u77 77),Z3373,Z3373⟩⟩,⟨⟨(R Z572 u28 28),Z4860,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1706 u99 99),(R Z5773 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2556 u117 117),(R Z6646 u99 99),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3595,(R (R Z7274 u99 99) u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5171 u84 84) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5968 u77 77),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2740,(R Z6778 u77 77),Z2740,Z2740⟩,⟨Z3811,(R Z7481 u80 80),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),(R (R Z4412 u56 56) u120 120),(R Z7793 u108 108),(R Z162 u3 3)⟩,⟨(R u7 Z1137 7),Z5567,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),(R (R Z6236 u77 77) u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6910 u99 99),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4684 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u27 Z1554 27),Z5670,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2345 u77 77) u110 110),(R Z6508 u99 99),(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z3443,Z7086,Z3443,Z3443⟩⟩,⟨⟨Z615,(R (R Z4900 u117 117) u127 127),Z615,Z615⟩,⟨Z1751,(R (R Z5820 u56 56) u120 120),Z1751,Z1751⟩,⟨Z2608,Z6710,Z2608,Z2608⟩,⟨Z3647,(R Z7332 u77 77),Z3647,Z3647⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5231 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),Z6006,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2836,(R Z6802 u108 108),Z2836,Z2836⟩,⟨Z3868,(R (R Z7548 u99 99) u108 108),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4002,Z7703,(R u1 Z15 1)⟩,⟨Z1041,Z5292,Z1041,Z1041⟩,⟨(R Z1971 u110 110),(R Z6064 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2949 121),Z6850,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u14 Z261 14),Z4506,Z7841,(R u14 Z261 14)⟩,⟨(R Z1206 u56 56),Z5592,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2157 u58 58),(R (R Z6312 u28 28) u80 80),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3231,(R Z6972 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R (R (R Z4728 u56 56) u120 120) u127 127),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1614,Z5730,Z1614,Z1614⟩,⟨Z2429,(R (R Z6555 u28 28) u108 108),Z2429,Z2429⟩,⟨Z3501,(R Z7153 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z719 7),(R Z5115 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1818,(R Z5846 u127 127),Z1818,Z1818⟩,⟨Z2668,Z6737,Z2668,Z2668⟩,⟨Z3729,(R Z7397 u77 77),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4146 u84 84),(R (R Z7741 u28 28) u99 99),(R u65 Z32 65)⟩,⟨Z1086,Z5516,Z1086,Z1086⟩,⟨(R u71 Z2007 71),(R Z6130 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6868 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4578 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u27 (R u19 Z1358 19) 27),Z5615,(R u27 (R u19 Z1358 19) 27),(R u27 (R u19 Z1358 19) 27)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z6364 u28 28),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3328,Z7039,Z3328,Z3328⟩⟩,⟨⟨(R Z540 u91 91),Z4813,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1659,(R (R Z5750 u56 56) u120 120),Z1659,Z1659⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z6604 u99 99),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3566,(R (R Z7198 u80 80) u108 108),Z3566,Z3566⟩⟩,⟨⟨Z777,(R Z5146 u84 84),Z777,Z777⟩,⟨Z1835,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1835,Z1835⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6760 u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3775,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4242 u56 56) u120 120),(R (R Z7764 u28 28) u108 108),(R u65 Z65 65)⟩,⟨Z1118,Z5543,Z1118,Z1118⟩,⟨Z2058,Z6188,Z2058,Z2058⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6890,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4647 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1475,(R Z5646 u127 127),Z1475,Z1475⟩,⟨Z2296,(R Z6468 u99 99),Z2296,Z2296⟩,⟨Z3384,(R Z7067 u77 77),Z3384,Z3384⟩⟩,⟨⟨Z586,(R Z4867 u127 127),Z586,Z586⟩,⟨Z1726,(R Z5778 u127 127),Z1726,Z1726⟩,⟨Z2576,(R Z6660 u108 108),Z2576,Z2576⟩,⟨Z3613,(R (R Z7293 u77 77) u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u26 Z869 26),(R (R Z5177 u84 84) u127 127),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1885,Z5976,Z1885,Z1885⟩,⟨Z2772,(R Z6785 u80 80),Z2772,Z2772⟩,⟨Z3830,(R Z7512 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z182,(R Z4420 u127 127),(R Z7801 u99 99),Z182⟩,⟨(R u7 Z1145 7),(R Z5571 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2102 57),(R (R Z6256 u28 28) u77 77),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 Z3181 62),(R Z6921 u77 77),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4698 u56 56) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u27 Z1564 27),(R (R Z5695 u56 56) u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u62 Z2354 62),Z6516,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3449,Z7090,Z3449,Z3449⟩⟩,⟨⟨(R u14 Z656 14),(R Z5063 u84 84),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1755,(R (R Z5825 u56 56) u120 120),Z1755,Z1755⟩,⟨Z2613,(R Z6715 u77 77),Z2613,Z2613⟩,⟨Z3663,(R (R Z7349 u77 77) u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u27 (R u19 Z922 19) 27),(R Z5246 u127 127),(R u27 (R u19 Z922 19) 27),(R u27 (R u19 Z922 19) 27)⟩,⟨Z1931,(R Z6014 u108 108),Z1931,Z1931⟩,⟨Z2842,(R Z6822 u99 99),Z2842,Z2842⟩,⟨Z3876,Z7566,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4018,(R (R Z7714 u99 99) u108 108),(R u65 Z19 65)⟩,⟨Z1049,Z5301,Z1049,Z1049⟩,⟨(R Z1976 u110 110),(R Z6076 u99 99),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2953 121),Z6855,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z289,(R Z4540 u117 117),(R Z7845 u108 108),Z289⟩,⟨(R Z1229 u84 84),Z5598,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2171,(R (R Z6322 u80 80) u99 99),Z2171,Z2171⟩,⟨(R u126 Z3302 126),(R Z6992 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R Z4755 u84 84),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1633,(R (R Z5735 u56 56) u120 120),Z1633,Z1633⟩,⟨Z2454,Z6572,Z2454,Z2454⟩,⟨Z3517,(R Z7163 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z725 7),(R Z5120 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1822,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1822,Z1822⟩,⟨Z2676,(R Z6741 u99 99),Z2676,Z2676⟩,⟨Z3737,(R (R Z7407 u80 80) u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4162 u84 84),(R Z7747 u28 28),(R u1 Z36 1)⟩,⟨(R Z1101 u30 30),(R Z5520 u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2019 71),Z6148,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3019 57),Z6875,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4584,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5629 u56 56) u120 120),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2256,(R Z6376 u99 99),Z2256,Z2256⟩,⟨Z3341,(R Z7046 u99 99),Z3341,Z3341⟩⟩,⟨⟨Z550,(R (R Z4823 u56 56) u120 120),Z550,Z550⟩,⟨(R u1 Z1672 1),Z5762,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),Z6620,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,(R Z7241 u99 99),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5153 u84 84) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1839,Z5947,Z1839,Z1839⟩,⟨Z2720,(R Z6768 u77 77),Z2720,Z2720⟩,⟨Z3782,(R (R Z7461 u80 80) u99 99),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4372,Z7771,(R u65 Z69 65)⟩,⟨Z1124,(R (R Z5548 u56 56) u120 120),Z1124,Z1124⟩,⟨Z2071,(R Z6208 u99 99),Z2071,Z2071⟩,⟨(R Z3118 u108 108),(R Z6894 u99 99),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4663 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1497 u77 77),(R (R (R Z5651 u56 56) u120 120) u127 127),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2310,Z6484,Z2310,Z2310⟩,⟨Z3390,(R (R Z7072 u28 28) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4886 u56 56) u120 120),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1735,(R Z5782 u127 127),Z1735,Z1735⟩,⟨(R Z2585 u58 58),(R Z6674 u108 108),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3619,(R (R Z7299 u77 77) u80 80),Z3619,Z3619⟩⟩,⟨⟨(R u26 Z879 26),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1895,(R Z5990 u28 28),Z1895,Z1895⟩,⟨(R u62 Z2789 62),(R Z6791 u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3854,Z7520,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4440,(R Z7812 u108 108),(R Z190 u84 84)⟩,⟨(R u71 Z1158 71),(R Z5577 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),(R (R Z6268 u77 77) u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3195 126),(R (R Z6925 u77 77) u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4704,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u27 Z1571 27),(R (R Z5704 u117 117) u127 127),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u62 Z2362 62),Z6526,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3455,Z7123,Z3455,Z3455⟩⟩,⟨⟨(R u14 Z665 14),(R (R Z5069 u84 84) u117 117),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1759,(R Z5831 u127 127),Z1759,Z1759⟩,⟨(R u19 Z2626 19),Z6720,(R u19 Z2626 19),(R u19 Z2626 19)⟩,⟨Z3689,(R (R Z7357 u28 28) u77 77),Z3689,Z3689⟩⟩,⟨⟨(R u19 Z971 19),(R Z5264 u117 117),(R u19 Z971 19),(R u19 Z971 19)⟩,⟨Z1940,Z6024,Z1940,Z1940⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6831,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3880,(R Z7647 u28 28),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4030,(R Z7727 u108 108),(R u65 Z23 65)⟩,⟨(R Z1072 u117 117),(R (R Z5310 u56 56) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1986 7),Z6092,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),(R Z6859 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z296,Z4546,Z296,Z296⟩,⟨(R (R Z1234 u84 84) u120 120),Z5606,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2188 u108 108) u110 110),(R (R Z6336 u80 80) u108 108),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3317,(R Z7005 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R (R Z4765 u56 56) u84 84) u120 120),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1641,(R (R Z5740 u56 56) u120 120),Z1641,Z1641⟩,⟨Z2472,Z6584,Z2472,Z2472⟩,⟨Z3531,Z7172,Z3531,Z3531⟩⟩,⟨⟨(R (R Z754 u77 77) u80 80),(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R Z754 u77 77) u80 80),(R (R Z754 u77 77) u80 80)⟩,⟨Z1826,(R Z5858 u117 117),Z1826,Z1826⟩,⟨Z2686,(R Z6748 u77 77),Z2686,Z2686⟩,⟨Z3754,(R (R Z7437 u80 80) u99 99),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4178 u56 56) u84 84) u120 120),(R (R Z7752 u28 28) u99 99),(R u1 Z41 1)⟩,⟨Z1107,(R (R Z5529 u56 56) u120 120),Z1107,Z1107⟩,⟨Z2035,Z6160,Z2035,Z2035⟩,⟨(R u57 (R u27 Z3031 27) 57),(R Z6879 u108 108),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4627,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z5635 u56 56) u120 120),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2260,(R Z6386 u108 108),Z2260,Z2260⟩,⟨Z3355,(R Z7054 u77 77),Z3355,Z3355⟩⟩,⟨⟨Z557,(R Z4837 u127 127),Z557,Z557⟩,⟨(R u65 Z1692 65),Z5768,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),(R Z6636 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,(R (R Z7253 u28 28) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z843 65),(R Z5167 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1863,Z5960,Z1863,Z1863⟩,⟨Z2729,(R (R Z6772 u77 77) u99 99),Z2729,Z2729⟩,⟨Z3805,(R (R (R Z7470 u80 80) u99 99) u108 108),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4396,(R Z7783 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1128,(R Z5562 u117 117),Z1128,Z1128⟩,⟨(R Z2080 u120 120),Z6224,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3123 u108 108),Z6898,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u7 Z341 7),Z4674,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1535 126),(R (R Z5660 u56 56) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2319,Z6500,Z2319,Z2319⟩,⟨Z3427,(R Z7077 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u14 Z603 14),Z4892,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1744,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1744,Z1744⟩,⟨Z2598,(R Z6690 u108 108),Z2598,Z2598⟩,⟨Z3635,(R Z7308 u77 77),Z3635,Z3635⟩⟩,⟨⟨Z909,(R (R (R Z5190 u56 56) u84 84) u120 120),Z909,Z909⟩,⟨Z1919,Z5998,Z1919,Z1919⟩,⟨(R u126 Z2815 126),Z6797,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3861,(R (R Z7527 u28 28) u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4460 u56 56) u120 120),(R (R Z7823 u99 99) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5582 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6284 u77 77),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3201 126),(R Z6934 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1582,Z5712,Z1582,Z1582⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6538 u28 28),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3471,(R (R Z7130 u28 28) u99 99),Z3471,Z3471⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5103 u84 84),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1763,(R (R Z5835 u56 56) u120 120),Z1763,Z1763⟩,⟨Z2644,(R Z6724 u99 99),Z2644,Z2644⟩,⟨Z3707,(R (R Z7366 u77 77) u108 108),Z3707,Z3707⟩⟩,⟨⟨(R u19 Z977 19),Z5270,(R u19 Z977 19),(R u19 Z977 19)⟩,⟨Z1951,Z6036,Z1951,Z1951⟩,⟨(R (R Z2876 u120 120) u127 127),Z6837,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3886,(R Z7660 u99 99),Z3886,Z3886⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32423 ok32423)
