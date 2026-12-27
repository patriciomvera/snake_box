import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s13347 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7674737322161552801800) (lf 155653) (lf 155653)) (lf 12886417560) (lf 2023651) (lf 109961632350236)) (node (node (lf 81605370723245044590002182) (lf 1071978767440396314) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1035937878814244998) (lf 3522845) (lf 15301640246)) (node (lf 101165338624136) (lf 5704818709) (lf 3539307) (lf 981879282806997036)) (node (lf 95668720124038) (lf 1044961022799544484) (lf 94567060111404) (lf 1144040757645852756))) (node (node (node (lf 7158066364012550996100) (lf 7305793435686459179020) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1581229) (lf 17114800375) (lf 85767544553500)) (node (node (lf 11879456905) (lf 8191210146121038413866) (lf 11879456905) (lf 11879456905)) (lf 7047028745) (lf 3309867) (lf 119859653066816)) (node (lf 1279038238836817932) (lf 991305) (lf 3441021) (lf 125351036895284)) (node (lf 26941055082509) (lf 8121032807) (lf 5637570571) (lf 6493884492663606050824))) (node (node (node (lf 13221798021) (lf 7305604289999667413014) (lf 13221798021) (lf 13221798021)) (lf 1144019871287591070) (lf 1720444884831944766) (lf 11543150636)) (node (node (lf 29139004465171) (lf 8560181067388035842110) (lf 29139004465171) (lf 29139004465171)) (lf 1679437) (lf 3473723) (lf 13691076684)) (node (lf 12819095703) (lf 105785658228184424664121374) (lf 864774695634010123) (lf 102260219002934)) (node (lf 11745452199) (lf 893035) (lf 105558753935371) (lf 8559964864919107715080))) (node (node (node (lf 614411) (lf 855768595756744730) (lf 614411) (lf 614411)) (lf 13624729795) (lf 3260681) (lf 13422362676)) (node (lf 1253401) (lf 5436448841) (lf 3490139) (lf 126458870415456)) (node (lf 12013854883) (lf 6913040483) (lf 1105974) (lf 1116994970223018042)) (node (lf 3959857203) (lf 202317388120144) (lf 109961363914776) (lf 7231889363602151653384)))) (node (node (node (node (lf 1106053) (lf 6272586616372495335436) (lf 1106053) (lf 1106053)) (lf 11585104751532957909034) (lf 958565) (lf 125354795368476)) (node (node (lf 1302663) (lf 1044943972181000224) (lf 1302663) (lf 1302663)) (lf 1646665) (lf 3277089) (lf 17046683702)) (node (lf 120407060603027) (lf 778263) (lf 3457393) (lf 8412634126500250615852)) (node (lf 58827831877675) (lf 56631493189671) (lf 864785690750451723) (lf 675621316220600340))) (node (node (node (lf 2483134469) (lf 8560199054298754662412) (lf 2483134469) (lf 2483134469)) (lf 1564735) (lf 16712122600) (lf 1116978477548355612)) (node (node (lf 1204243) (lf 7453340386469849055280) (lf 1204243) (lf 1204243)) (lf 114912455598217) (lf 3211569) (lf 12885770304)) (node (lf 86321998758028) (lf 1794139) (lf 3359103) (lf 1144016568389681204)) (node (lf 97318390243469) (lf 8121032777) (lf 105557411676171) (lf 5534689829625983565832))) (node (node (node (lf 319495) (lf 7305649325995941199894) (lf 319495) (lf 319495)) (lf 175926223028272) (lf 140204243140798) (lf 112161729380396)) (node (node (lf 46732801187861) (lf 1071965576119238724) (lf 46732801187861) (lf 46732801187861)) (lf 12249124497688531386436) (lf 3375425) (lf 15033172052)) (node (lf 87045020344130017658339344) (lf 140202699612319) (lf 864776894657298443) (lf 1026926274868150326)) (node (lf 16040452263) (lf 893029) (lf 1144019866924613643) (lf 101164196823048))) (node (node (node (lf 1663115) (lf 7305658335394219212826) (lf 1663115) (lf 1663115)) (lf 15235375299) (lf 3162383) (lf 15033172020)) (node (lf 18143619768329) (lf 123709085556881) (lf 3514795) (lf 126459138850916)) (node (lf 8338730055520019054755) (lf 15504023779) (lf 13422878792) (lf 9150503900445091135552)) (node (lf 12550824099) (lf 974965) (lf 125354526933016) (lf 8560081958509419560968)))) (node (node (node (node (lf 1597573) (lf 7305649320498383061004) (lf 1597573) (lf 1597573)) (lf 12819325107) (lf 991351) (lf 139648446742556)) (node (node (lf 2214731789) (lf 7305793448880598712356) (lf 2214731789) (lf 2214731789)) (lf 4899528713) (lf 3227941) (lf 119859250413626)) (node (lf 8043618172539944263818) (lf 12618104422855913029654) (lf 3252619) (lf 1116987273641623596)) (node (lf 837765199746654346) (lf 131407277777063) (lf 1008900880973791243) (lf 101166881873968))) (node (node (node (lf 10000343173) (lf 7305586274501646270484) (lf 10000343173) (lf 10000343173)) (lf 69823350956087) (lf 1007723) (lf 9371783744745506291740)) (node (node (lf 10403094675) (lf 1071965574777061424) (lf 10403094675) (lf 10403094675)) (lf 8560226109437932765320) (lf 3424565) (lf 119860189937736)) (node (lf 6375612447) (lf 122610245066907) (lf 3473791) (lf 1117004865827602484)) (node (lf 3288719403) (lf 136904835899593) (lf 139646432886795) (lf 7305577260705321746440))) (node (node (node (lf 1630343) (lf 891813891356016662) (lf 1630343) (lf 1630343)) (lf 106115691389105) (lf 3293443) (lf 125355869110316)) (node (lf 85771907383428) (lf 112713566560397) (lf 3522881) (lf 16643981396)) (node (lf 2617548835) (lf 1843297) (lf 85769020735499) (lf 139646433132598)) (node (lf 11215908654132681342992) (lf 7315693613) (lf 139646433132555) (lf 6493992579054663139336))) (node (node (node (lf 81000834017446539126980612) (lf 7453250302382673575962) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 55531042086981) (lf 3227927) (lf 16643981364)) (node (lf 2214797333) (lf 123159329734800) (lf 3457381) (lf 15435907174)) (node (lf 10773132750418740527108) (lf 1876069) (lf 14630838362) (lf 1035937872303784008)) (node (lf 1387172460461703188) (lf 974899) (lf 139648178307096) (lf 130854232850440)))) (node (node (node (node (lf 1335435) (lf 7453250294686092181516) (lf 1335435) (lf 1335435)) (lf 855786745484361882) (lf 8523800631) (lf 837755296490635292)) (node (node (lf 3288604689) (lf 7674737338654227218470) (lf 3288604689) (lf 3288604689)) (lf 4899512329) (lf 3309863) (lf 136351925076026)) (node (lf 18143888236557) (lf 696345) (lf 3219847) (lf 1026915280154820652)) (node (lf 26941055131685) (lf 9076870067985174806694) (lf 1144008871808172043) (lf 5534653800828964536328))) (node (node (node (lf 11074117765) (lf 8560145015501272629268) (lf 11074117765) (lf 11074117765)) (lf 864796144299262110) (lf 2089087) (lf 1035913683047972892)) (node (node (lf 12013723795) (lf 130855172767814) (lf 12013723795) (lf 12013723795)) (lf 58829979639883) (lf 3359031) (lf 13422641224)) (node (lf 4228112407) (lf 122060489179290) (lf 10201653272) (lf 1117015860944044084)) (node (lf 4228243495) (lf 13355992207901063921738) (lf 102261695397899) (lf 828744803935240200))) (node (node (node (lf 1138699) (lf 7674737329858134196246) (lf 1138699) (lf 1138699)) (lf 5033746499) (lf 3383707) (lf 139649520484396)) (node (lf 84022336846697872777953286) (lf 114362968211596) (lf 3490133) (lf 14630600794)) (node (lf 11476967587) (lf 1843422) (lf 11543085067) (lf 1144040757645852726)) (node (lf 105564995960976) (lf 16040902830) (lf 94568200896536) (lf 6272640657369000624136))) (node (node (node (lf 7527046280383705464964) (lf 7305703371390492999706) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1026930679425286276) (lf 3375389) (lf 13422362678)) (node (lf 101715094446217) (lf 745555) (lf 3424615) (lf 17046683754)) (node (lf 125355399856260) (lf 128108474425541) (lf 16644104312) (lf 9371981927318366765128)) (node (lf 11437512784544503578662) (lf 811091) (lf 10469408796) (lf 7453367386077380771848))))) (node (node (node (node (node (lf 286725) (lf 8560181037701221892104) (lf 286725) (lf 286725)) (lf 16644571321) (lf 1728691) (lf 10469670940)) (node (node (lf 1187975) (lf 891809487940616224) (lf 1187975) (lf 1187975)) (lf 1035937878814244998) (lf 3178785) (lf 15435874358)) (node (lf 1269787) (lf 12544308434414017740820) (lf 3285391) (lf 1116987273641377836)) (node (lf 126455045701766) (lf 125909249589412) (lf 94561624227851) (lf 1035951066711900256))) (node (node (node (lf 872488965) (lf 7453376395475658784780) (lf 872488965) (lf 872488965)) (lf 1581213) (lf 16712130791) (lf 1008892084880850972)) (node (node (lf 14026940553) (lf 7305793452179133595690) (lf 14026940553) (lf 14026940553)) (lf 128107132035271) (lf 3375405) (lf 123158187999296)) (node (lf 10537361557) (lf 598041) (lf 3473789) (lf 139646432886836)) (node (lf 11068532859376786292748) (lf 7047274569) (lf 119852807651339) (lf 7231754255613330292744))) (node (node (node (lf 1105927) (lf 101165136347158) (lf 1105927) (lf 1105927)) (lf 1144019321196232862) (lf 140203773386943) (lf 11543167020)) (node (node (lf 29139004497941) (lf 1071984267414536254) (lf 29139004497941) (lf 29139004497941)) (lf 44535388921925) (lf 3506491) (lf 136353133035596)) (node (lf 14966579351) (lf 140202833862875) (lf 83571944095768) (lf 1026922976333217846)) (node (lf 12819226795) (lf 7315742821) (lf 1008911876090232843) (lf 7231817306008113594376))) (node (node (node (lf 1155211) (lf 891797393312579610) (lf 1155211) (lf 1155211)) (lf 14161600707) (lf 3293449) (lf 13690830900)) (node (lf 18143619768341) (lf 5436448785) (lf 3539291) (lf 15033253984)) (node (lf 15235080355) (lf 7181475939) (lf 12482723851) (lf 1144016568389894202)) (node (lf 3557187619) (lf 202317388120112) (lf 112160387203096) (lf 7305676339897124077576)))) (node (node (node (node (lf 1138821) (lf 7305604284502109274124) (lf 1138821) (lf 1138821)) (lf 11585104751532957909018) (lf 958549) (lf 126454307012636)) (node (node (lf 1433735) (lf 7305676355290286866468) (lf 1433735) (lf 1433735)) (lf 4899528773) (lf 3326241) (lf 105565599039546)) (node (lf 120409073885339) (lf 581655) (lf 3482023) (lf 918828889097732140)) (node (lf 90067113590792198824411146) (lf 13208400238713586335814) (lf 94567060373548) (lf 765696606900404250))) (node (node (node (lf 2483200005) (lf 1071978766500872204) (lf 2483200005) (lf 2483200005)) (lf 35738356244535) (lf 16712122552) (lf 1144000075715231772)) (node (node (lf 1543675923) (lf 8560145030894435418160) (lf 1543675923) (lf 1543675923)) (lf 128106595131529) (lf 3260721) (lf 136352327729216)) (node (lf 2214846491) (lf 52232909840411) (lf 3383707) (lf 105558753935412)) (node (lf 11611185293) (lf 136904835916005) (lf 5637586955) (lf 666607513789169672))) (node (node (node (lf 1122439) (lf 7305658333195195957270) (lf 1122439) (lf 1122439)) (lf 175926223028256) (lf 3195139) (lf 11543412780)) (node (lf 702645114753925252) (lf 12249124497688531386380) (lf 3408193) (lf 15301640276)) (node (lf 87046200935750735069642768) (lf 123160269373598) (lf 85767544340491) (lf 105560230330422)) (node (lf 16040583343) (lf 893005) (lf 1117004865827602439) (lf 882780298318970888))) (node (node (node (lf 1155085) (lf 6494019610548032061466) (lf 1155085) (lf 1155085)) (lf 1613893) (lf 3211535) (lf 15301640244)) (node (lf 2214797335) (lf 123709085524113) (lf 3375461) (lf 15301689444)) (node (lf 1351717) (lf 15369789635) (lf 13691314252) (lf 1144019866924777536)) (node (lf 12550824083) (lf 958563) (lf 126454038577176) (lf 882806691161735176)))) (node (node (node (node (lf 1204359) (lf 6272640659568023879692) (lf 1204359) (lf 1204359)) (lf 12819325083) (lf 8121147447) (lf 774704901438930972)) (node (node (lf 3288473613) (lf 7674737337554715590692) (lf 3288473613) (lf 3288473613)) (lf 5436416069) (lf 3309861) (lf 123157785346106)) (node (lf 8043618172539877081226) (lf 794709) (lf 3408249) (lf 8412697176895033917484)) (node (lf 837764100167843978) (lf 9076870068535266394310) (lf 1026915279751708683) (lf 101166881923120))) (node (node (node (lf 11074084997) (lf 101165002129428) (lf 11074084997) (lf 11074084997)) (lf 69823350956079) (lf 1007707) (lf 9150449837458353291292)) (node (node (lf 12013707411) (lf 130854635896894) (lf 12013707411) (lf 12013707411)) (lf 1044945627757707400) (lf 3473717) (lf 123158724870216)) (node (lf 2080595991) (lf 122610245001371) (lf 3539327) (lf 125351037141044)) (node (lf 3288719399) (lf 128108541542600) (lf 864793387331960843) (lf 675614713043927048))) (node (node (node (lf 9739988966106397196292) (lf 7305766419586253045782) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12953526449) (lf 3318163) (lf 126455380754476)) (node (lf 85772108734596) (lf 114912724033677) (lf 3547567) (lf 17046683732)) (node (lf 2885984291) (lf 6510338081) (lf 1116978477548142599) (lf 1117015860944044086)) (node (lf 864788446912544912) (lf 7315497005) (lf 123152416636939) (lf 7231862342004387381256))) (node (node (node (lf 112710479126669) (lf 7674611231267590848538) (lf 112710479126669) (lf 112710479126669)) (lf 125907840311491) (lf 3277079) (lf 17046683700)) (node (lf 1677893641) (lf 123159329702032) (lf 3539301) (lf 136354877866086)) (node (lf 10773348923200854310916) (lf 107598678076773038304280644) (lf 15033491552) (lf 1144024264971288648)) (node (lf 11363716796102272647188) (lf 1007715) (lf 8486276976612030644248) (lf 7231979435594699227144)))) (node (node (node (node (lf 1335443) (lf 7305703363693911605260) (lf 1335443) (lf 1335443)) (lf 1581243) (lf 974951) (lf 864776894657511452)) (node (node (lf 9731940489) (lf 8560181054193896308774) (lf 9731940489) (lf 9731940489)) (lf 7047094345) (lf 3162411) (lf 139650460008506)) (node (lf 15944730714125) (lf 794697) (lf 3375485) (lf 102258474139700)) (node (lf 26941055131661) (lf 1908841) (lf 3624304651) (lf 630578716770140168))) (node (node (node (lf 13221601413) (lf 7305793440084505690132) (lf 13221601413) (lf 13221601413)) (lf 1144019871287689390) (lf 1720444884832141406) (lf 1144000075715477532)) (node (node (lf 14161207443) (lf 7305793463174249873470) (lf 14161207443) (lf 14161207443)) (lf 981896882577490058) (lf 3424567) (lf 136352864600136)) (node (lf 10671579287) (lf 1826911) (lf 774702707851493400) (lf 136347495776308)) (node (lf 11879702699) (lf 13355992207901063921706) (lf 1116994970222804999) (lf 7231799291609604079624))) (node (node (node (lf 106507) (lf 8191246163922941165590) (lf 106507) (lf 106507)) (lf 13356277955) (lf 3178761) (lf 442420)) (node (lf 711652314142883974) (lf 5302214727) (lf 3359063) (lf 136354072559706)) (node (lf 12013838499) (lf 15101313232) (lf 11543863340) (lf 1144050653250650166)) (node (lf 105564995944592) (lf 17047609518) (lf 10200973336) (lf 7231871349203642138632))) (node (node (node (lf 139275) (lf 7305793443383040573466) (lf 139275) (lf 139275)) (lf 6912811079) (lf 3440925) (lf 688182)) (node (lf 84122707067016) (lf 14698569923) (lf 3457383) (lf 139654620758136)) (node (lf 125355869642884) (lf 128108474179749) (lf 16643981323) (lf 1117004865827668044)) (node (lf 11437512784544503578646) (lf 811059) (lf 10469425180) (lf 7674728314962298044424))))) (node (node (node (node (node (lf 286739) (lf 1071965572092706824) (lf 286739) (lf 286739)) (lf 1531963) (lf 135255098540210) (lf 119857237147676)) (node (node (lf 1302673) (lf 108863999754272) (lf 1302673) (lf 1302673)) (lf 126457260597382) (lf 3211553) (lf 868406)) (node (lf 50031738724379) (lf 680007) (lf 3375473) (lf 837764095804915756)) (node (lf 126455515504774) (lf 127558718357668) (lf 837764097751072812) (lf 9371981942711529554020))) (node (node (node (lf 1409359877) (lf 7674737324360576057356) (lf 1409359877) (lf 1409359877)) (lf 1417373) (lf 17114783975) (lf 1026906483658768412)) (node (node (lf 14027202705) (lf 7674737340853250474026) (lf 14027202705) (lf 14027202705)) (lf 114912455614601) (lf 3457325) (lf 125357211287616)) (node (lf 10537361549) (lf 6510256201) (lf 3506557) (lf 864793387331960884)) (node (lf 97318390292621) (lf 8121032805) (lf 139646432870411) (lf 7305541231908302716936))) (node (node (node (lf 73735) (lf 855766396733489174) (lf 73735) (lf 73735)) (lf 1581121) (lf 140204243271902) (lf 105564659515436)) (node (node (lf 46731190542357) (lf 7674737355146901635140) (lf 46731190542357) (lf 46731190542357)) (lf 44535388921869) (lf 3522875) (lf 139651667968076)) (node (lf 14966841503) (lf 123710025195679) (lf 1116976279532273688) (lf 102261695397942)) (node (lf 16040452267) (lf 7315742797) (lf 1026926274868150283) (lf 7305604282303086018568))) (node (node (node (lf 1269899) (lf 7305649328194964455450) (lf 1269899) (lf 1269899)) (lf 15235342531) (lf 3178765) (lf 688180)) (node (lf 13745439023113) (lf 6510223433) (lf 3318163) (lf 136354475212896)) (node (lf 12013887651) (lf 7181492323) (lf 12886007872) (lf 9371972912422530613306)) (node (lf 3557187603) (lf 202317387923504) (lf 10201235480) (lf 7231916385199915925512)))) (node (node (node (node (lf 1204357) (lf 1071941383104970764) (lf 1204357) (lf 1204357)) (lf 11585104751532957843482) (lf 958517) (lf 10469851164)) (node (node (lf 1433759) (lf 828759099465662500) (lf 1433759) (lf 1433759)) (lf 5436416071) (lf 3178789) (lf 109963645616186)) (node (lf 6862900449933387776138) (lf 6376022087) (lf 3359091) (lf 9150503889449974857772)) (node (lf 90068884478223274941366282) (lf 13208400238713586335782) (lf 94563637493771) (lf 792723702625468452))) (node (node (node (lf 4630814725) (lf 675621310113693716) (lf 4630814725) (lf 4630814725)) (lf 35738356244527) (lf 16712007864) (lf 7084387479601361141788)) (node (node (lf 1812127763) (lf 7305793455477668479024) (lf 1812127763) (lf 1812127763)) (lf 128107132035209) (lf 3375413) (lf 139650862661696)) (node (lf 2214846487) (lf 12765696389844703002698) (lf 3408255) (lf 1116998268757737524)) (node (lf 792728653582860428) (lf 128108608659657) (lf 119852807667723) (lf 828743704423596040))) (node (node (node (lf 1237127) (lf 7305703369191469744150) (lf 1237127) (lf 1237127)) (lf 175926222913568) (lf 3227907) (lf 119858310889516)) (node (lf 85772108734610) (lf 114912724082885) (lf 3440961) (lf 15435874388)) (node (lf 87046201075363972919787536) (lf 139653010940062) (lf 981870486713761803) (lf 1035937872303685686)) (node (lf 8781505959783715651750) (lf 892973) (lf 119852807913483) (lf 891787497707929608))) (node (node (node (lf 42333143932933) (lf 7010528444612839030810) (lf 42333143932933) (lf 42333143932933)) (lf 46734412128323) (lf 3293455) (lf 15435874356)) (node (lf 1677910025) (lf 123159329734856) (lf 3391845) (lf 136354743648356)) (node (lf 29140078338053) (lf 15504007363) (lf 1106004) (lf 1008911876761583680)) (node (lf 102266595197074) (lf 958547) (lf 10201415704) (lf 891813890416492552)))) (node (node (node (node (lf 1335431) (lf 7453232280287582666764) (lf 1335431) (lf 1335431)) (lf 12550758555) (lf 8523800679) (lf 9150359765465805717532)) (node (node (lf 2214731785) (lf 7305703377987562766374) (lf 2214731785) (lf 2214731785)) (lf 44535120437257) (lf 3162407) (lf 126456320278586)) (node (lf 1286173) (lf 696393) (lf 3449251) (lf 8486484153190006341676)) (node (lf 837765199679471754) (lf 9076870068535266394278) (lf 94567060553772) (lf 882802292242808880))) (node (node (node (lf 13221568645) (lf 891794094777696276) (lf 13221568645) (lf 13221568645)) (lf 69823350956063) (lf 1007675) (lf 9371810766343270563868)) (node (node (lf 14161191059) (lf 891820490707484740) (lf 14161191059) (lf 14161191059)) (lf 1663051) (lf 3506485) (lf 125357748158536)) (node (lf 4228112411) (lf 120410684874907) (lf 94567060045835) (lf 126450682986548)) (node (lf 4228259887) (lf 136355080093896) (lf 900822184887795723) (lf 6051207670890045292552))) (node (node (node (lf 900799099506311300) (lf 8191210135125922136086) (lf 900799099506311300) (lf 900799099506311300)) (lf 106115624272048) (lf 3449251) (lf 11543593004)) (node (lf 1237015) (lf 114362968260804) (lf 3457357) (lf 125358956118106)) (node (lf 2886000675) (lf 53332689952801) (lf 1144000075715018763) (lf 1035953265466703926)) (node (lf 105564995961004) (lf 140203773452463) (lf 1144037459110920203) (lf 7305649318299359805448))) (node (node (node (lf 6346382602072256233604) (lf 8191120065332397817882) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 125907840344261) (lf 3293463) (lf 12482723894)) (node (lf 2214797321) (lf 696403) (lf 3359079) (lf 139653412798566)) (node (lf 94569074278532) (lf 107598678076773038304280612) (lf 15435874315) (lf 981894677043822664)) (node (lf 1387172460461588500) (lf 1007699) (lf 9371846792941266337816) (lf 7305766411889671651336)))) (node (node (node (node (lf 1597587) (lf 7305766414088694906892) (lf 1597587) (lf 1597587)) (lf 1532077) (lf 7986798647) (lf 900805692213346332)) (node (node (lf 11879456909) (lf 7305703380186586021930) (lf 11879456909) (lf 11879456909)) (lf 5436416009) (lf 3195179) (lf 109964048269376)) (node (lf 18143888187405) (lf 991329) (lf 3391869) (lf 105557411676212)) (node (lf 24741897609229) (lf 7047274597) (lf 102258474123275) (lf 6051162634893771505672))) (node (node (node (lf 11074183301) (lf 693636808134836246) (lf 11074183301) (lf 11074183301)) (lf 1144019871287689374) (lf 1720444884832141374) (lf 9150593952646429409308)) (node (node (lf 14161240211) (lf 7674737351848366751806) (lf 14161240211) (lf 14161240211)) (lf 112163810721930) (lf 3359035) (lf 139651399532616)) (node (lf 12819095707) (lf 8523620447) (lf 774702701744422923) (lf 1144050653250650164)) (node (lf 12819243183) (lf 13355992207901063725098) (lf 1144016568389681163) (lf 7305586267904576503816))) (node (node (node (lf 221195) (lf 8560181045397803286550) (lf 221195) (lf 221195)) (lf 14161584323) (lf 3211529) (lf 12482723892)) (node (lf 86871620378758) (lf 1712209) (lf 3359067) (lf 139652607492186)) (node (lf 15235063971) (lf 1843408) (lf 1105972) (lf 864793388674187322)) (node (lf 1466419) (lf 139654017630382) (lf 10200989720) (lf 7305658325498614562824))) (node (node (node (lf 253963) (lf 7453376403172240179226) (lf 253963) (lf 253963)) (lf 6912794691) (lf 3473693) (lf 14630469686)) (node (lf 101165338640532) (lf 119860928987282) (lf 3359083) (lf 1116987273641361452)) (node (lf 10846928735012479320070) (lf 127558718603460) (lf 17046757502) (lf 1026932872340865100)) (node (lf 11437512780695877238806) (lf 679987) (lf 102265050841116) (lf 8560172030501967134728))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1071939184081682444) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 34638576050203) (lf 991349) (lf 123155772080156)) (node (node (lf 1433745) (lf 891820483057057824) (lf 1433745) (lf 1433745)) (lf 126457193447558) (lf 3244321) (lf 16643981366)) (node (lf 85232590957989897410068490) (lf 778311) (lf 3408241) (lf 8043645201829859950636)) (node (lf 1400875) (lf 57731273252903) (lf 837764092583575563) (lf 792708309462679560))) (node (node (node (lf 2483101701) (lf 1071965572361142284) (lf 2483101701) (lf 2483101701)) (lf 105565599924380) (lf 1693419988264583272) (lf 1035913683047727132)) (node (node (lf 936845489248239752) (lf 7305766433879904206896) (lf 936845489248239752) (lf 936845489248239752)) (lf 128107132035269) (lf 3178801) (lf 126456722931776)) (node (lf 10537312397) (lf 8120868889) (lf 3539325) (lf 1116994970222805044)) (node (lf 11611234445) (lf 7047258185) (lf 102258474139659) (lf 7453115184498247565320))) (node (node (node (lf 188423) (lf 891795194289324054) (lf 188423) (lf 188423)) (lf 35738356162593) (lf 140204243271870) (lf 109962706092076)) (node (node (lf 46732801155093) (lf 8560181070686570725444) (lf 46732801155093) (lf 46732801155093)) (lf 59928820162629) (lf 3350935) (lf 14630469716)) (node (lf 53330676293661) (lf 140202833862815) (lf 10469212171) (lf 105558753935414)) (node (lf 12819226791) (lf 7315742765) (lf 105560230330379) (lf 738665108095631368))) (node (node (node (lf 1400971) (lf 6272640667264605274138) (lf 1400971) (lf 1400971)) (lf 14161633475) (lf 3195149) (lf 14630469684)) (node (lf 1677910037) (lf 123709085556937) (lf 3342687) (lf 139653010145376)) (node (lf 15235113123) (lf 6913024067) (lf 12885426187) (lf 9372062984415078187066)) (node (lf 3959873587) (lf 1657384043480219696) (lf 123155503644696) (lf 7305703361494888349704)))) (node (node (node (node (lf 1335429) (lf 891789696731185164) (lf 1335429) (lf 1335429)) (lf 11585104749883086422042) (lf 2023543) (lf 136349911810076)) (node (node (lf 783713206245867654) (lf 7305703376888051138596) (lf 783713206245867654) (lf 783713206245867654)) (lf 7047028807) (lf 3195173) (lf 12482936890)) (node (lf 8043492070650799079562) (lf 6375923735) (lf 3473779) (lf 1035922479140995116)) (node (lf 6862972516324592599178) (lf 131407277777095) (lf 981879282806915083) (lf 101166076616740))) (node (node (node (lf 9463472261) (lf 828744804740546580) (lf 9463472261) (lf 9463472261)) (lf 69823350956091) (lf 1040507) (lf 9150422815860589019164)) (node (node (lf 10134659219) (lf 7674737344151785357360) (lf 10134659219) (lf 10134659219)) (lf 936859236700815496) (lf 3391797) (lf 13422461000)) (node (lf 4228128799) (lf 12765696388194831515674) (lf 3441023) (lf 1144019866924613684)) (node (lf 1433647) (lf 136904835915977) (lf 123151745204235) (lf 7231790284410349322248))) (node (node (node (lf 1368199) (lf 1071953478404145174) (lf 1368199) (lf 1368199)) (lf 12953575609) (lf 3260675) (lf 123156845821996)) (node (lf 83572884127876) (lf 114912724082829) (lf 3473729) (lf 868436)) (node (lf 87046201075363972785569808) (lf 139652943790238) (lf 1008892084880637963) (lf 126450682986550)) (node (lf 4362477613) (lf 7315693645) (lf 7114227723) (lf 6272631650169745866760))) (node (node (node (lf 81000833945388945089052676) (lf 7305676349792728727578) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 55531042054213) (lf 3162391) (lf 868404)) (node (lf 18143619751945) (lf 114912656949392) (lf 3424613) (lf 139653278580836)) (node (lf 55528894341157) (lf 15504007331) (lf 688139) (lf 9371972915721065496640)) (node (lf 1387172460461703204) (lf 974947) (lf 136349643374616) (lf 936849886690279432)))) (node (node (node (node (lf 1597575) (lf 7305676342096147333132) (lf 1597575) (lf 1597575)) (lf 105015911211163) (lf 1040503) (lf 1116978477548339228)) (node (node (lf 3288473609) (lf 7305793449980110340134) (lf 3288473609) (lf 3288473609)) (lf 7047028805) (lf 3260711) (lf 12483117114)) (node (lf 18143888236565) (lf 991317) (lf 3187075) (lf 9150566939844758159404)) (node (lf 1417261) (lf 9076843046387410583718) (lf 1116987273641295879) (lf 1044939575007182910))) (node (node (node (lf 10000375941) (lf 891813891221798932) (lf 10000375941) (lf 10000375941)) (lf 69823216705591) (lf 208915397509228) (lf 9150503880653881835548)) (node (node (lf 10403111059) (lf 936857586492899398) (lf 10403111059) (lf 10403111059)) (lf 58829979623499) (lf 3522869) (lf 126457259802696)) (node (lf 6375596059) (lf 122060489244826) (lf 702645113813434392) (lf 136347495596084)) (node (lf 3154468903) (lf 136355080077512) (lf 102260219002891) (lf 6493929528659879837704))) (node (node (node (lf 900803497552822404) (lf 7305793441184017317910) (lf 900803497552822404) (lf 900803497552822404)) (lf 5033730115) (lf 3482023) (lf 136350985551916)) (node (lf 3691192343) (lf 112713499443340) (lf 3424597) (lf 126458467762266)) (node (lf 11208532131) (lf 15101313232) (lf 11543830572) (lf 1144039658134208566)) (node (lf 97318457409680) (lf 17047609574) (lf 125351439925259) (lf 7453223270889304653832))) (node (node (node (lf 7526974222789667537028) (lf 1071950180137648154) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 918844288368394372) (lf 3277083) (lf 12885426230)) (node (lf 101715094462613) (lf 6107603027) (lf 3408231) (lf 16643981418)) (node (lf 125355869642914) (lf 107598678076773038304034852) (lf 868363) (lf 9371954905720602493000)) (node (lf 34638307581975) (lf 1007667) (lf 1143997876692221976) (lf 7305793433487435923464)))) (node (node (node (node (lf 1597603) (lf 7453340366678639755276) (lf 1597603) (lf 1597603)) (lf 1532061) (lf 974903) (lf 918820090991263772)) (node (node (lf 14026940557) (lf 7453340383171314171946) (lf 14026940557) (lf 14026940557)) (lf 57729796874249) (lf 3244331) (lf 12885590080)) (node (lf 1279039888305635340) (lf 794649) (lf 3416479) (lf 5637586996)) (node (lf 59926403964965) (lf 57731273498697) (lf 105557411659787) (lf 6272523563778688778248))) (node (node (node (lf 13221666949) (lf 7010456384819777716246) (lf 13221666949) (lf 13221666949)) (lf 9371810785588751483038) (lf 14093884496544902398014) (lf 9372062967922403770396)) (node (node (lf 1220629) (lf 8191246185913173721150) (lf 1220629) (lf 1220629)) (lf 119860392116362) (lf 3391803) (lf 13690896460)) (node (lf 14966579355) (lf 8523604047) (lf 837753097467133963) (lf 864793387331960886)) (node (lf 16040468655) (lf 109412288167125515646877738) (lf 900825483422728203) (lf 7674521149379438624776))) (node (node (node (lf 352267) (lf 765696601867157530) (lf 352267) (lf 352267)) (lf 15235326147) (lf 3227913) (lf 12885426228)) (node (lf 86871553228934) (lf 5436465229) (lf 3473755) (lf 125359358771296)) (node (lf 11476983971) (lf 1859683) (lf 425995) (lf 8412580091001303466042)) (node (lf 3691421747) (lf 7315726385) (lf 105563317338136) (lf 6494019600652427411464))) (node (node (node (lf 647179) (lf 7674737332057157451802) (lf 647179) (lf 647179)) (lf 109964519030918) (lf 3490077) (lf 15033172022)) (node (lf 101165338640520) (lf 5704933397) (lf 3457387) (lf 837764092583657516)) (node (lf 10847144907794593103878) (lf 127558718603428) (lf 17046683659) (lf 1117015860944044116)) (node (lf 136902151184537) (lf 111830139851395718072385586) (lf 105563585773596) (lf 1071964472581062664))))))
set_option maxRecDepth 524288 in
private def p13347 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x24a60aa818a893b054c0ce818a83b706c40e8849d031504ee09d80b7816e036a0eac1db010e0752493c36106e9034e27284ea816302c408640cd81a60034066492588161432178c09f05e1248e0ff842a92431204090491f813e01e248ec42908020dfa28ec4d90a39246e117820c922710bc1e584be89cf0f1c11d84e7077907ee0ef823103f50efe28684fb077d128e27384a285970f2c165491187820ef2487c1cf0345242e064812091fb13ec28648ed897a11e2107c23b03c212f410748e983c2083a08fc05d00b6051c08f48e785ee0cba46ec00d02e90ffe27a83fe915b00ec03b4829807a05e2411c291053222b2295c02f00ed0cc6198806481430284132c03511b9098e13282630809149e0de82510a4b02940ec4515807a145427c4523837e074a248c145047106360a9818d092205ca290c0af01b512160a5806f08ce121228fc90f0295146604380850471120e05188e6870f208c1c388288103020424144738792134a056c44303960902023c0ad08e6011a28bc37b04f1145600d80d088bf117c022451186f605da287c09f05a601e2285c43704bf1344125425d84be0974202446f808a11bc02344918922127a281c23d087513fe00888e888a701242294465885e242a048c09108c9000e09680028943016c25044fd886a244227cc03d02e9133621784cc80a701344764045808a014a1dec43107790efe21883be877710c41dd43b988620ee2196c433065901c602d8070831b017c0c6410780ba041a0bfc04902fd01be02d806e83e710340f941f1881a07c20fac40d03e90c0e205830283df10340f74427880e109a21dc42f0875082621a8208865f10cc197420f886a083a106c4350419082e21a820a887b10bc21e4441885e11021b9c40906e50dd6204837489d3145427c44bb8a2a12ea269c51f0a1d1136288844c8923144424840818a2e0202268c4d309a1131626984c4896f134c25b448189a61202270c4e909c1136627484d888ff13a423f44fb8a1613fa27ac50b09f5135628584d489e3142c27844518a561142273c52b09f9139629584f4898f131c273449389ca124a244c5030911112e28c844a891f146424744378a4e10da28ec525086d143e28e84368a1b148c21b44bf8a4210da1ffc50f07fd114628683fe800f1144003444f889e001a226c44d000d112e2258006815b012425f4047815a011c47e443f881a244a15ec42f087d01e60318078832b01a415e4183809e060a0c9c0670329063e033818e8323019c0c840df80ce064a06dc04d01bd01de031807680eb018c03a40bd809a036a02ac04b00a9019603280bc821f0194087410d80ca0432141c05105050a16028828491bf00cc46f490581462412486c2d305dd129628584a48953025c48640dd809a037224ec4a909390a1e02882868a53013c294491982ae07240c048d580ce2352480c04b0066015247fc01b002a037a316c619046218b225fc1b711fd00060fb8000830b013c0c244a1804601c224cc45f093d11a6042808d03ad036607480d8810311a4040445388a605fa23ac22f0ce905f612d8276800b01140138052800703a404a81b30003011400084e5093205f4002800312010006022846308ea0002235c007010211ac225447189ca12820d4c15902e9027604e81d28317017c0c541498a5a147c25f40d9808a0254096814901b211c4243403980c602740d48038922f109c21b85130a3e147248ac40d03c207c221fc417067a10fa489c1e103dd24460f382370415241e04d89068937145c24d490f890e117e288845e921b012448644bd8a5612f2486c02500a5119e28c846691af0ffc21b88d70a19242e11e843e92132334275446d87fe11b42754039807201d2232c12b0232020403784690a2e1192483c063005e01d2000c05300020362482c03311cd240e0e884670953146425444718a2211c20c0c04f030111de281847691fb04cc06c44958a2e1252235c51908d5120e241814a892f020447e848282230194088447388e6140c24b490181b2014c237c46f0a2e116a236c52b0a1905ee033817a857f01a415f445389320204229846c82f7070c0c8417782ee003c0bd48ff82aa05f2253c1d10102129c47ec51708d1090e0428087048514a60ab818080af012c02b450987c6115e22b850885030144140451b8022007c0ba42a9806a0aa222cc43d047b14a422c823b8a3610da089c0650225058e11e808d047505860b08163080912be28f84ae91f7056c01044cd883210fa25cc52b097112c6217843e88ab12c41258455099923e6294852b095923de0f8815d886e057425848f581ae07ea26bc51509ad23ce210844689bb14ac26e48f188aa12ec0fd44db8a56136a477c51509611416217843b07c214a4295850491db050c06f4377879210241bb84ef886e13bc0aec5150a41056e0ad815d080909fe028827e91d702d417e48e9803a0342473c04b055a0152472c4210855238e1db83b311c3108c21548df8096028402a48dd80960aac02a42bb80d20aea140c25b05010aa602580a30552015246dc4370492147428f84ca91b30cb421b84dd11af14ac28d48d5838a0642469c433078a0adc1de44ed8a3e13b2468c437094a142c29148cf88660adc19742eb85d6023a466c52b0a5102f605e810e87cf0f340e783e6919710d40f3822b0411) (ReplayFast.packedGroup 6 0x212c42c884d052a0a7c17284a910ae217422e8461091e12240a7804d00a2013c42580170012145c13c884906e205440e78172808b038c0018095004a0144026804510b220cc074404581c6000c0778095004a0b94022403981c60a74000804301c6000c028804f009a22dc44c885901562574122825110c60362000c04301c6000c07780950112020c028804f009a004c0048115023a045c08d889910b2209443f812d00ea04340cb8205000200e40d28893114a00140a881b7031500060098089021a0814026805110b2013c44c88af019612a4000845b117a126c10b89291149046e14e80e28197014400981b3037206dc45382171139010e144808b0112020c028804d008604b4095812f02622144420885310b6032c1278213047e0d0c17940438512020c17980e3000603bc04a80250086117c243404386a2038c00180ef012a022c044808300a2004c0a5814d022a047412280430236043410e8213103a091c0e9881a80870454041800900ee0b4c1678083022a002403a811701de0254012808900a2013c02680430026069c0d5821d021a21f4432886f10f621a44208257000a02ac22e805f02aa112a071c0030096014402687bd0f9a038c05f80fb0a8503a607480458a3e011210ac36906f907de0c488ca821f08c449640cb8112004c089821f021d02c625b81f4815b02b43f68299116902b6148828b0fd501be14782970fed00a6148829d116d005614c82a1118d000e01482910ae60d740458051009a012c00180ff110a0c842a2842b084610841ee88b8800700a41508051009a000c444885d012a03a4096804d00a22174027889b002a211c4604015849e1eb40c78202800700a414c857306b2022c0288015110e000c24c8822800701440268857009e225c00181f71176093c0288089015a232200ac08305120bbc16088310052005441482d300de02c40658119844a155c0e78564819720c4009800901a102c6009800904460342037c08900a2013c0268013001201bc10d8223049e094c05880cb114e22544268883103621e407081f7012a008c237406f80a201344ae884d1106206c44780ed012a008c002845d08ce12840378197033a045408c889d044e085443c40298ae600a41ae43b58fda0a343f7402980a2013402580290fda0c2c3dc40298512020c01482ee859b200c14587fc81270a2c3f34029906200a4049828901160144026804b059a1ef43e687f701d60a5c40183b5092e1f9c24cc2530a49125e028804b0116022429c81ff0aca073c123855712ce1fd2166c04d009606c6145830b0f7500a641880290127004c004801509f201c611280d0805320cc41882c1059a0b4c03880290116020c0d881d900a2012c04941b19062004c00481b1043e03420d8c2d30b2a20c4009800901a208942c0418f884210a2014c21b031e00a400a822109f1063e028804b04a6024e3f4828f0fcd01c616982cd058220c44198051009a012c00a88290b0a086c01482530b1500a612282210b2a012c049808b00a201340218015031e14d424c81b100521f543da87c70fae04b425382db092d00a6014890300e1129e075812d029906c6027804b036606c43ec44998096024c028804f009a010c3d2879b0f4e1e6424c812d05b6129a2cac08b009600540cb818f12d61e740cc879e8b0b0054418882905a6022c028804d009614942c2821d0b2a155c4b681a10faa0c2c3da459580a20134025858b8fce0c2c3db45859062022c292801510520b4c025801300120344112818f0b0225a4025896b12d916062c585850b0216542058435122a0f040ae496d80a2013402587a506161e624b5c19b03421f3a4b4c7a10fa206743ef49598a3e0012431c1f7117920c6025805110c61ec4026883101f603b42a1c3150a85218e148804b009a0c2c3d443b786d20dfa1dac3b7076a0da41c1409180ba0242423c1b9000120a61bd88288a2f005c0048516906b0dec4ac411b906a218c08d880e906b047408b880a81cb0144026884701ca20d23d6c08b0112093c12040cf8026002407080cf0f5920de13d88368f5b013402587ac92cf087411c4965924e25140f745738ae620ce189856c905f03ac3dc47ad905e20cc3d6804d0096038c3dc4833809a20bc02587c8905f20cc07480ef105d20ce41980e51085258e11884cd12c309244afc4d10a652576045808303b12216028804d009621443f680e91109256e1b4839692b3002400a817888a706cc22941078656041a134c269080902ee05d80da92af026c02a40b1824602c24aac50d09f60ee226fc4fb09bd0ace14382b283e70fec0f9495386c60dca4a6c369129925461b283b8929f08c412548f5881a23d24a6c3ad06f9252e0f3823704112526173835c928f233421e494589e212ca4a1c1df018607c24a0c1df03e12486490843691eb057421f4175883e23d2005c00b003205d249fc50d08ae0f8249ec4fb098124ee284850c92731434278837291fb002c00c8178877723f41dd49378a1a115c1f24935886a134a104c435041123c6478852e9267078447b493188ae1432497c03b00f108261e38189047612f4104416582ca059c2024093812602643cd417182a205c210bc13d042e0432496c4150879249e1e489269257073c46d4813840210aa24cc1b10366204a0e1c0670386023a0c5c4990315)) (q (ReplayFast.packedGroup 6 0xe16189864a84c70f0c39c418587220612103c2750709071e131827e82a7071c24840699022206c405881d101e205c04c8247040e054a01bc03708bd015e0198056807309c401c404f80d2013c0e4808e86970b9c16c420b827e0d2a076c20b01d90b3e25b83cd086d069616781a5123d0b46168892e892703ec10044638926118a002c097000905060a080da8eaf007c13f4749845e1a3a3a1c7570ede08ac3b240f581ea1d2411b875e81eb08c4117874281db1f24076884281e703b407980f510590cb617c832c8f3b00fc06846e58d920c5c372476b86260c7436846ed8d960c5c37647638ea21d8c115876a892f197c24b86a48eff003c00f827888c3032423084f886db0f141b6463d8782165606484f8893312640dc432d856e0f142ca832c8a0b0e6c214428784fe1c64143445b8812116a255c3cd12550dbe0318067033b0dbc0ce879d03321e820cec19b033a1f42212c23708c90dbe3cf87cf03421f7a0f6c01f003a07b20f2c42506dd03060f280c103e111b606485fa836711b41b9417f836605fa169c2d31159123e1e1848e894318f4064877e87d710c41b1800283c708ac21a88da80f3078c0f8402f805e01e21f4c39d082a141211ec43107820fa427d83b909420fac11e43e98a6214341f4843c8933257c4a744898dda1264338425d891212aa105c0f5105d079e097883e8287079c10540dd828603720edc05f00ba20220a9c1530332076a0e0c01f003a09720c0c36907560dfa0afc15f03820602130c261050d0cde1a18336830b07240c243ff87fe0e2a3ddc92d121207120b6c16d087d0bc616782f08d830f041e586c08f73106447884cc889f095c016844e8ab7019c03181ad0ab50aee04f82cf00ee004415d47b7882e23c415e47b5819225020f5c04d03d5000e206800282af108c0ab4445884211140e5823e8f5b032448a47a7807e09da01ac03500ad026e04383da80f3026c03c42f785ee0c0a3cdc33b06b11d160f0822f04151cee115872282b3056406f450f8036237222ac50f0df907be22a81ee84a310341284727812a04ac4ac41fb883207ea356c22f04951a6e11787448ad31a2434d822b0d5911d62b484750ced08260f082088a1f1c9c0c4873a807700ec2874799828603fa2b4c231046e1a2a000c0010ad11d7611784b102920832107c40d041d09760f6825c8e8f1d7411b8746816b12ec29740b3816602d420247098e12112a3bec22f12591976117865c8eeb0c5c3324725862e1a7a38ec3170cf517de38e82370e4917d62fb83150be917de2fb83230ee517d618c85f485f70bec0ca473984de123a39bc087010a090238cc423075e10a2273c2e9011d137e26f88ce86db10c4273407586da01d2385c16f0cb11c2647c826889370f0424d448f8862123a1f3c43308621dd2124c1cf07ce133c12445cf84ce0afa2cac4df07710b2615b82c888cf077c10943d388ce0f4a2c5c4211025133e22b84ce8b0b0e6c0c745818762063a2abc1cf0d3d150e0e786a08a7724c429a4537839e24da29ac1cf07c50bf600d801f05f914ae39b83130e7114960ef84f88a4305ac1c0451f86d20e02162c2c507c9145e007801f04ed011620c804483d7012c07f41e983d207ac01044f9881a23da277c2bf05ad0bce16b809f05e5139e11d84dd119d12a64b0843c872f09fc1cb44a7889608c44b044a187720fbc21e42b1920e0ac224dc3cd07921c620f9c8ef03e50dbe1b78404893305bc32b40cb8132032a24bc16f0c89123e2778952871b051c1c6445183be10742284487928a07d2237c421088909a60ef81ee84cf099c13440b1816210da233c3c308cd0f4e1e983d1079e1c2a1e9c71907a61df2233c3c7078a1c221c6c231071911861fe830288bf027c03b43f5896a12dc26c843707ea0c0a12fc25f0a651176277837488b710c41b183c312a90e66211839888a7007415f4193811a064a02ac0a300a9112e20c8231087910ee21a840d1265064e0c9801f057d0efe13a894c872b09ac1be438d88aa250214fc3ab06d20a7a198c361073a0f2449c421587560852190c51d06050a8620a843a853f108c1c94297802205e2077c0ef01fd0a561cc8395075e09fa147c2e706ad094e25b894084a3101c2058736849f23bc4a042278812089a126c15f0382064a11fc4210891089e21883c3044d083e21a820e844f0d8c1df4217881603244904213873a259209bc415071500561488014820f04dc0834171804e05c20ebc0f90401074e1e08950838b0e7449341b9846213320dbc02f12ad069e09f8330834b00440ca41a380ba017c474418b838a023a090c1210192173a0c1c40d086a14320abc3ab0851053e46881a2823b10c4273411b803600340bc410d82ae060a077c0dd0a420402074c1c507b1039601e80d081c70f041e583c90ef9036604d852a80eb0dbc0104045887a14bc25d84e903f20fec1c64039879e0dca001c1df11ad000603a800100060a44026804b05120a34145828f0f7e1eec3e0804500721e643db804d009602fc07d87b3106a03c408e87b50a6e0684112853a81970544229407586160002022c0831219010e24981728073022c04185250442075a012c1cf0499000600180e3000202fc072804b009a03ec29c4017879210da000c00301c600941448051009e013404a80ef0086000401c8045025a) (q (ReplayFast.packedGroup 6 0xcac3a2432782d6050217ec32704fd02c620680b082b70e3c14240f38f6a1aba078c5950d5d03ae17e815a81cf03cc07580e701e21eca075c0f301d61eaa18fc319063e1b22025c71b0095054e479815308dd09e60068278877f102429b433781460d720dec1bd11e50ac62108337068e0ac2104c40d04110b660e7865085ab17640e785de856311242374275877e0b9c16a827505620b621ffc36507fd14e61e683c10ca914de205840d0e65148e06486d08a3b1c44064861489bf0f4426f450b8cde05bc32a439f8bc609c42f240d382de0e7c0694503885e24fa273c9090661137e217806f82de1024037430789ee14b418341f380ce18d2037c4bf03e601ba234c46904a9133e01e8297803e0a5a239c40908e5119622d893e88c710bc25f4425862e1b4a183c2a1060e04da1abc1df085e13e2190c0a305dd06e621781b8836710240d942a7882e10920cfc435064106360cf818c84cf077c0f08674826707b413340b3816604ca0dac2a706ad05360da8247029911862a1864c87230f041c842ff86ca041417f445f81b603ea22ec3cd0a7511461e08362889311141ec40d384f6034a01bc03706b905ee46a817b088d0cde11c83368223044409e813f0891113e153835c88271e64077440785320a2c3fa40d386c20e2c069837487ef106421e875f0a5d0fae217850287871d8c166c7490e8d01be204845c802b005403782cc84f3007413c43b58fba0a2c3ed417188c605c2192c3250d990b3600a82cc805300a41da40d781ae19ea131c40904c50eee3a2853712290dae1b5871c875308dc496435b86760d6a1b5c31706d61b3a1a5c3bf04ea0b54173834b04c2241c15743a18782134a1c8c3c90dd50dae1e0843101fe0e42198c3c9066109ce1b5827286c710c41dd435f87860faa18ec3ab09bd0bfe1e2845e83d71034228415d80c2113a0a0c43511e903fe07f871c821710c434240ff8a160ea41d0810b01fe1192085c3c10de20efc36040ff863a0ea407f83bf028210cc218845b065a1b6408581ea828303fc1cd84070eea0574134816b076d03fe1d086f108620d8c26781df08260e6c20384370a4a12dc17f826911ae05ac1af837e815f03fc0578140874b155c325431d8eea0c741b183a10c161bc434181df086218f218ec3a507520efc23284070d820c741fb8437096e09a40b583ac87ef10cc218832d00261b6218ec3a9074a0efc3608407073617ec33d86850862147418e43a5874a1b2c37586090d020fdc06484310a490c7616384e708c1040618e8668815f040405780fe8a170e9418b86ca88b710d4218869685630984158435388ea15a2196c42f065906e611d88cd037208c41a9850a87530ea422d451f86760b741ad44e782d609ac28f427384e60df2267c3a10cd90d8e1d086cc865b10c437c405586c60cb2018c0fd01fe00c402a4465862e0c74364445b862e1aba175c2eb06b911661ea808e87fb10bc22c43f787821baa1f3c4310dd50f763cd846482cb059406f4381881224e21a1c34706b10cde1ec8446864f07b40e3418b8d5e0c5c35d40018002062a01ec001007901d600080748613000427341e9800207a20e1c0010385023e000808e85d7000417540218002008217dc6af0d6a0f2433c86b90cc20bd420f83ea84830adc22d41eb86860cdc17d8338823308ac25540cf8792083a045c27106410226044842f0d7902261f3801301071acc18986ae80a3073c323404d804a133c291401386860d62004c43311b100060048001009a07fc009404d819e07ac29c40098012088c00040098af200242b683270a71000600080138a720c642b6400180260002025c30910a9004e00981190011004e2b080890116020c026804b03b2080c2ae81df0ae61c641ac894901f601442b580bf0afa0f2c1a184f9086615c2004c04d0096004c00481e781a203ea028c08b00a2013421c83dd03cd02262b683170112033c026804b01fe1512044c00111ca15f42b08565085a0ebc045808904820f7411888b28127024c3f2437387820f82198c361073a0dca190c40906610a5614a81f107ee0ff4190430b876210a4200838086130c2418588be8c37111c1a741e7909e0c2c45841398e4a1aaa09ac657039e1aaa099c0e50f3a0e0a096c135026604b409c8860826b079c09581351089079e0f3883c858f103406480b08317019c0c541d183a2186c31842c3858e0b0c1dc470b8e1619ca12fc25f12591c6e183830910a5123e204848e875b0eb41db40eb81d61ea231ac063035918b61e0866e8c570f0449f46198e361864064874084bb18ac064875083a3186c316418d87920f040c6414d8132074412e814c8c371d0c31a82370c351ca639d87288e8708bc115862a8e57102c206872a8d5b102c2068664849f093c23d4537822e1ab207ac0f50e850af611b82bc8a6b08dc2664523879a14d21f4c3c907d10fd6052852283b7016c0ed42d3813e0b4a14ec3cd0a6d0a5620583f48527108c14a420b8666082a01ec03d11f50a361498291051a0a2c3fd4293853a0a641498800853b231414e87f685ab0b9c13a82d48ebf12ec0fc4499867a126239cc40709a5109619e842489bf108c14f895b12320eda24cc1470931121e1ae82a901f5084e0b78212807f00fc13c41c5890e071222fc2b709be0ee201cc36100710e462098407122d) (ReplayFast.packedGroup 6 0x161c2c181a3083e130c3ae84e10b32239c009858e81bb160c20c875c81af016c02f85410a7a14fc06ac1a3019b1304062c4a50105030e014857a815f018402d8387102902b60cf86688143133c3344029805207fc08c831f005207fc08c82230392033435683230632014406b867b0cca1c644a0841f03be1b3425688ef119a12e40fe81750452028436987190d9a0a8419d828f12261afa050c67b0232035c009823f0d8e0be426d841f067603741888789071207aa037c41b083e1a0a014c02911ca19cc21680a1076200a4335806f015a00a41f482dd06ba19a41898664815b00a419d833d06b219a2050c05100520c54332402980de030c056826b015e0714062833b01aa02b4216802907620cf40da86de805310b447080ad050202840c280af01aa01bc061839b128212cc2568457119a0ea407782dd00520142077c3e106e60f3410d82210e09031603780d5054214b425780af01862502057c42d015e0ec4340806f01aa10b4056842f04d60e6c215840f06c20f24198838f09d6139409b830d0366086c13340af818601bc05680a111c20a0433c8223019a20da050c0ad085a239405780a1018a0992057c0af01de088423441c58662094c27940d591ca0354018825481ab01bc21681c50762239406a80ad04d6088c138425584aa1b9a138c1190c221bbc4a18945066107160e288e504e2071418d83150d9109c63bb83130ee5071647280310be903564728688815b10b406a83b10159035606a868101aa01bc061822102de071212ac3130da5035603780c3085a239406a83b10446077c12a842f04e2182436585950442126a138c42f0792149212ac6ef0426088432c4237876a0a64148889681fb03f446482910ffd03f614582991009035621688e3015b10ac20088e1015a035446f838281ab239447080ad085610041c18901018b0c7412a40ad80a20a14056406f91c201bc37080d5085a238406283b106261dc2062c0c50186238421688e5046e065c0bb82710eb21e1424881df07a203f2138c39b09be1ba211bc06f018a103447088e50dc21bd434186e9046e0f24153423791c2194c10e869481fb1e3c27c40d591c20c92069c2e500a101be470806f079a034c470822100620c642f940d384421c3a037c0c5018610b447088e500de0ec406a842f01a603541ab83150e9903563c083150ef101be47088e50dea10bc03740d38a4a1d3a037c0c5018610b41cd88e101a601bc110865281a7031406188e10a4a1d52062c0c511c21cd2062c31700620c642ed40c3818a239436980d3018a02fc13881150cca077c061821b0d1e08dc07e803101aa1edc36442718446180c062c2710742088c2fc80c5073d0e8613880c7073f00c408c427184e20c5e189866884e30324111825d8626181a069c65b044619ec06480d30626188a069c25d0446196c33d80c9073e10ac21680d3062e0ec418a867881a7103c138861f1292088430e80d30c250e7e32d88e10e9e0324111862684bb2394391822304b90c5e39080c90c49067e48a869282e318242fe819f0c1503ce079867e800b05c400241bd837e06f217dc3bf07d5024e411809281a70f4406940ff81fe109a139c4310741072606180c5018e17e2076c0ed0233179408c83170bdd046608c81c90bd20e7c139848f0bd909ce0e485e90232178c1e784090736063c2f8842f09a614b42f2892509ea08ec1398504859310bc13ec4d30a5a112a139c42f0bb607242f484230bd617741b081eb073a0a841868136839310740e485f10b0209ca0e4c1c90bc6046608c894904e7014418a85e48393046421783cb0bca102c18a805109a61c6429685eb0f360a820c5c433127d051e18a80508233179c18985e481e719dc0a385fa81e3106c13e4089878a0b22041c3cd121d00c6216835d06b2104c1568483006200340294051810607243468661081a03c40c5808900a21af421082250c8e03cc491867902321a72079c0f30bc1014607883590cf20cec11182250d3a01444b141c9843e03c2079c3190d5d03c607986bd01e21a7430086790cc21abc3da84ad02fb233422540f18cc219e40ef86010112088432383cd01e103ce35780f306261aca079c66100261ac417c86010cf203cc17d818b02fa1adc33c8089095a07ac1b286b882fb06041d581c904e605f214ac40d097e0a54477826b0a4207d2082c2b7078a041448a84b3095a13ec26e88cf07f20ee2028c0510d39133e292875284e309c41b0839d066213b418344a98c3207d204bc0c90529025604a87cd01321f9a04ac097012a220a0b7c65b0c8605bc34044918e161bba1b3c40b081a1c7a18ec21b0485019619a806484fb09f41b3838a842b14240c1417d842a060418e804102f9122e1e0893a89130dac0ea813502ee1224101888c82030404295444791fa133a0a5c48b029510761b585ee872f10842378491088d0cae20e82310951030e3018665018617920e1c22f065500060e180010c350a56205829486c71034218836307f613e214fc6df06261b2a0fcc8ed121502d620c81f9016a13320e4c3690756108c1cb8529039209fc14f4449881a24d216cc2d90d490eee26884b7098a0eea155c1e904310616155803482a706140a94191843e064200ac2830029056610f8158871f139c150432b881a10d41e0823d126a08ec29684bd0882)))) (q (q (ReplayFast.packedGroup 6 0x160f98359068e009c043821d000a01444a48037068e239401480d900ee003406d8492804f023c04f835c800b0014169835c800b01ec0f9842105120d6417e818f0052054c0098111036e03841a388e5032e01cc1a8828d046e0aec04f8001011e023405f80f7035e024c00281b101261f343fb80d5080e072c07e400588660a6414888a3112221ec42b8047004e00140c68524811b06bc070835101f6036c0548093011a0a6414888871076224443d81170e4d023604687cd0f621f143fb8301022e180a046c04905161f843fc87cb0f5e1f4c3e1815504b20b6c04c802b0256023206ac12f029901f6009807381aa00a435086670cfa01cc03e86dd01af0f2406140738cfa01cc36a8231085e103406a80d709561c240b58181044a091438a8461065503be1d1805081d310541fe40dd85c2014206bc67d01ba01cc33380c301d2035c1e483cd0e25035e07480ef01ae055c23083cd0e021c1c38a832b00e503be1b583cd0e2d03a610e80d70d42035407483c90da903a60ab86670dae1a4430280c500e5037e137805081bb1a8406bc02901ab0dac36d40cf928e12b202dc36b00b5033621286fa819709cc33740c58efa0eec29940c3881a0b22057c6cf015e02de1b586f6815f16141e48409015e12cc25b84f1086e0fcc21a83750a16087434b40af8cde02bc064860c815f19bc4a086848087010c003408186d619c202bc27b07fd00d602b8035070500be0178080813b00bc065408d805e11aa003c02f000d01fe017844c80fb10e403e407380e60c54363407d8d8e01cc1d382630db101ee014858a80e70dac36e86db0cce01442c087190d8e1b5433e86d70792077c109864d00e61654112860480e710c436c406183360684445405f8516014202ec36b0da1016e291867080b3102c21b404f829e249408e8457058900be017804f01fe1044017404f8a2615dc21883c10e7200be01780c30acd00be017855900b6017c02780c508f9013e03e805d00b615bc485855e805f0174030805908f611e447784dd00f6013c017854d0b46173406489410b590166027802f00ba016c03980590a9a168c48585cc80e700bc061805d00b61524039859e80b300bc2a3805d00c2016403dc2f9065d01662b784e3098a017402d805f1216166c465821d0b39013e02780590b4a0164009807f0cd10166061805d00b601f404680590b82242c064824e80b301f402c808d00f6047c23d88ef0f6a08742db4059813a004c046807d00ba016c05784b508fe0162057c0130f6a1b22046c08d013b01ec027821d0b79023600985af062616aa03ec02f0a8d01ee027802f00f61554009854f0626152a03dc07b00ba016c04680130cd201f4364408d809e017402d85d1011a130c23f890b0b49023602780d680f701ec08f8479097a068c03fc3130b4101ee01780c300ba016c03d854880fb07e40d140178812005a03dc59f0346130c23f80739216170202cc90b0d91013e10e804f00c2017c4888501098a016406180b680b3018402f891109f614c428084c500ba246c22585a6809f030c10e802f00ba016c02f85510b72171c48d84c308fe0484337402f8af6030c017821f00e6013c112806100b6017c0b1807b00b2161c2de85a70462227c40f81cf115206ec04e4059844a013c03d805d00b6017c02c85990b6208ac066814280f701742d985c90b8616a427e84c50a660af2039c05d00e60cec03d807d0b6616a427e81490a6901f61128073067601ec03e807f0ac501f602e805f01ba161a03dc225009e01f2039c04f044a01f402f807b00e6013c02c85b302c6169c11888a080b30894027807300be023402e84170eba016203fc22f00fd023602e805f0b12161c06e859880ff017402f820d0982129402d808280e7013c112807280fb016c02f85c90b3216f406a85a480f701ec112805b11aa0644057808d02120cd40b2842301b6098403e882b104e0c3c403407d844a064406f8167010e0564030805f05a20e0c08c8227019d01ee112807b11aa0894027805d110201ce039833d0afd01ee02e805f03b621d41788873009e0894039805d00be0d5442f407380ba018402f85c30baa1a4c2c885d312360f1c49e83bc809f089408a807b00fe01f402e805f0872108407480ef009e05ec0ed88750266217c0d282bf10e60ca41aa83410d92131c18c814a809f03bc07482250842017402f8113024a23cc027886c80b3167c1e6820e809f04cc02e805f0f16076c02c812706920654039885f011e116402781bf0aea0984433886b10de091c1c484510b8d049e2e781ed057d049602e805f01de0894089844310ed044e210817a81df03a4105823f088a04f411c40e9844a108402e806100be03a40bd887081d30894092842100c2016c02f817b1031033e02e805f0bae16e4067866e81af068c2d240b78b66068c2cf402f844a00ba057c19308a6044a017c0c3026e03bc38c857500c2016c02f821f06ba0d640178123024a04fc05b80d7055a0a940c7834f0666206412680ae805f0d6410f871901d2049c017891f001a014c06bc0fb01ce035c2ed40e980ba016c02f880901d2203209bc94901df03bc2af411980c2016c02f85930b8a175c04184a3122103be10f8359067603bc08c85b7062a16d208cc1190b7e0c542e0411980b6017c06a40ef80ba018402f85890b1a) (ReplayFast.packedGroup 6 0x5400387ad011d001e2058431086e12dc06481f50a1a13ec2408025045e08cc03b8595012e030403c836307f600b41dc825702ba001c23b8471093a0fc4485810707d5009620583fd07e2165200ac0b700aa01841178745038608f42208103056a01ca002c037013e017420580b7043a09cc28380b9004a03841f283e302260e6c00280150079009610e8488802b087401b80b7086202e413a820702d60b1c080400580ba018c02b80b9006e016420580b704e614b40348139016e02e401b8059081609cc296844b08c6135c4778063046a08cc040821d002a040c17a8431017200dc49284fb081609cc2658005062610c4205829d05c60b7c012804f0192031c06c802e809f0c0c0f883fb0585001601b84310172035404a80e3042e02c418180c100f20d8c036849d04da001200ac037043a02e403382290862102c0e7804f030e086400a81dd0b29018e05c803700b2102c23188ef00d6018c3d6809280d702dc139852d045e01a620b843c80b302dc218805500b212dc04687b500d100de10f81390102103405c8057086a08ec25e80b7044a00740fb803680b7032408f403b81d602b2004c76b0011008e02d84f88013002437280b700461bb401e824100f9008e0918121044a008c05480990875008e112807d024602dc090802301ce09440408369086a143419384d507060eb413580dd0111008e03e82b7024610d409081d309f6060c286802307da0bfa004c1050dca048c05b81210076020c05981830876135405f807d056e103417c80e306da040c094806b0011020e01d807d016e048c0c4840d086a04840c18449041e082421b84a509f6132c25b88d3077a029405382b9045a020c012816d012100ee03e80b701520adc091820501ca00ec128811c820b1b9405b8105016e02040918189023601f448a84b309f6234c01e4105823601f4091803b0166041411180948013002428f82ca8247049402b821b043e0754093812104061e4c3c88437096e0204091801c824f086c0704125843a015a05cc3c1016d005602a80150186018a04cc0b901920262039c33b00e5048e02d894082430f2c01e411f85ea0c0a08dc2230052016e02d809e82331a0c1ce868081df03bc34140518522014208bc29900a1044e14d805082230c6c0284073867201ca084c34500e5028605080eb0cd103fe20b83fc81fb19ec189867e81ef0acc00640eb86d61282050c36b0141039e1b586f281cb0dac22a40e386d61472070c36b026903661b5855281ab0dac2cb40b986d61dea059c36b0e1902a61b58730814f0dac3b440a586d6172a04fc36b0c1d02661b58636812b0dac30a409386d61cb2047c36b0ecd02361b5875a80ff0dac3b0407786d616ea034c36b0e79019e1b5870280c70dac319406186d618ba02bc36b0d3101561b5863e807b0dac361403b86d61bf201bc36b0cad008e1b58616803b0dac343401586d618a2009c269087e12a2008c269087e1bfa006c01500a1001603f849e800300441ae807b0552000421081c1003a0d0c06d80fb043e1e72000c35d00aa00440c7842106b20d1c00080db017602e413c83790809000601e8359088600440c78005007601ec154805500a200a40ea801301c20034210835101f600fc3d3837905820ba40598123000204540968037033a0a440ce809500d2008c0308485110500f601e80558022113c0c7403d91e608a40c7839b00520014028835d05ba00dc12483150d3d00de18a864a8027004412d82868023063c01b801105460d72008c037000a063c1d880110026009c173803c808f125c33b86a50cbe119c353403d87a6009c16e818f073601cc1df818a806f0044006818f00520014028835d008e08fc479833b068e0fd40ad809300ae0ecc16c83d5006e00140098073007a0c2432a80550c91015e0098073008e00a4002818f06ba23cc1fa805102b60be41cd843302ae01bc01e86410c861954329840d03be015a023c0470842071c10882fc808f0d74472852700a20044014800501260c541d2403d8022024c0068421007a027c1ac8001008e018c033819905222242033c2911145018e14c804780c6011c0cc828b0fc5018e3e981990fc100f6049803d00c61f4c0d087a280c7011c0d0828b0f49011e14587d4807b0a6414888910342208201bc06700c6156c1b78291053201844104011831e0d741568483014606dc008801309de0bba006c35d031e2414002802902ee07542c0805106f6146c0ab82830126143c005801308420d641a380db001a23ac01e400d81f6039c16a4005800a06ac00288e5006e046c023846f11e6051400680db044a00a40728492806f063c002801308420dec10e8077008e00dc10e858111e600a428c82ee808f00dc002818f0026011c0ab858106f6087421083d9010e0bbc03bc12705ad011e002811b052e004c210804711d6111a023c00511ca0d641a3811b01b600340148492806f00dc0028047052e0a1a023c1570b020a1201bc00d004e0014020818f06f605e4009842101d5009e14682af00a10036002818f120a0d72002c005001a02941ae400d800a06f401481d8800b001421081ad001a0d64000c013068e0002006c337031e009c01b82dd008e055c1cd80e3077e004c00640478052021c10e82b0806f00140534027800a0ba40534005844a0012006c18b00e5)) (q (ReplayFast.packedGroup 6 0x66012821f000a0244114800702d600640138269002a07d2013c40f019e0072012c00500420244047851b003606a4005817708020aac10f813b0a2a008e243837c80330244047809901c2006200dc033008203da003c6ad003a105c00d80230cdd00160038005003a10bc239852d00d100160128027003a001c00286ad006a106425383df07f900d6356801d000e00a63428683078203a2013c025076e0efc00e842f0d020e4413e4025818e0074003808d00e61064011c3c107f9001e00e842f0036001c04180c1011a01cc0ef83c10b2a087c0404007800a0074118802306e2001c08c4023803a08c4002801b085e030401280270d0a0f0401180ef06d2087c00a82948047009c0608231018a09ac04b821f0bf5006e01b801c800b006c00280910802023c00e86650cb600bc336810f0a5a0dfc276866b066200e406f89490cc5006e048808f003a103404a801b004600941b083c9085e134c1834027810608c433d4025811208c434040238d0608c4031401b8036025401080050122023c04c8023043a089403f8029004a20e427f8027129200fc07b402581920c040b84023800a02542068091081e007424d83dc8037103404c8024800b0014112801d004610640028099006a087c316807f00361e5c1fe40358a7210340118005003a030c10f805d00e6252c02b4023800a089410f808d013201fc0358367003a008c016869b115500160188099003a19fc30386c90cd2032421787b50a4a12b41e483c1119a00140568077021e1e0a018c313007900b6217848a803b02640014019810600ec00c832b003900a604c807f01660f5c461400f80aa003a013c0f9001d008e0e786428043013c0074019804618ea00ac46d0cb5003e00780150126018400c839b05ba009c24d83bf0a050066016802900310026480800b0a36143c0198009004100a6013800f0052024c030841706b6126c17d4029805201840494029801e009c1df8047053e03f41e480c3037219a2007c02d0152087403f83d7001d00560168029002a024c02f83b3080200c401a4029805a00a2007c0a9001d00b6047805e805302a414283d7117201443f840278152000a012c0030d8203fa00fc0830cf61a3c07081e2803700b4394807880130024051801986ba00560a38024801f033445940098036021400480bd009e03b2004c01b001e002410f80d1010a117a004c009004e0264121801f0506021400d80db002a0d3400c4027810a006c007802700f623fc07d80d1000208941cd80290d2619a421a840d0c9e1174033402986260e6c32586650d1e03841e68214804f005400f808500120a0c1a6801b010a036c043807d00330334025401586ba0214043807d003e002414182e90a2e0392004c01f04fe038c037877f0052023c042801b001e002411280bb00bd0026013802900e2029c00480cd014e006400d800f00ea021400f809b013e057c155821f00ca069c1ac801480e300a420180e3010a021c0548071043e006c00780d101b60362038c06f02ee006400d800f00ea035c06a88d502d100a605080e30eae0064007801f03ca07a4037839b00e2126c1df802905ba1192038c0a10152006c04280db01b2003c03840a18032006c0078075011e021c00f816107b60282072c0cd001102ee05d81e7009d038e04780990032006c0078075010e007c13f83db072500a63bf8026803b00a431c400d86420034003c08f0121001600e8006800300040024047803a011a070c01d0749037600e80f2806300c400240d9803a124a06bc005003a054a06ac01d072e0012066c01d06a5031e00e872a818b0c2c00240c1803a11d205cc01d03a102de00e80f4816700741e140ad83020012054c8e50009029e00e8736814b0074166407b80f60012050c2930009027e1cc80048133063c0024095923a0012049c42d000902462148004811f108c002408d803a19da045c01d0e95022600e86a48107007434f4081803a17fa03fc01d02c501f600e823880f300743974077803a1db2039c01d0d5101be1d5800480db0ebc002406b803a0752033c01d0d45018e00e86a680c30ec4002405f8856001202ec01d0c89016600e873e80af00743454055803a075a027c01d040100f60148602807700a431040378cb608c4017c01d0cbd00b600e865d0bed000e369800306261b9a001c32d000a00b436280030dde00bc38c86f501161b4a017c1470da5000e002802d0d8a055c37a83cb0da61a2403782f5065a1be41b280030ce500b63698949028d00a60118029003a1a7c36484990cf500a633d8665000a1b4c014818f07360ec41d786cb081a107c36683610d9e0d7c13984f7060a0e2a014c023004b04443644023800a000436986650cf6008c002801d0d3e1b2c0ab86cd065603141d2821d0d1d008e00e869f01ae19ea00ec0290009005617982ec8013002402f81170fe900263f980511175001e30486a50dbe1a04377838d0cd50016040805d000a0c4c3724005802a00140038009043625240a3807e802b03342178005023602e4292801c800f001c21a80b903c2008a003c223000b020402e800504a202e405b8431006e10dc25b80090626051c00389490075001e05c8037016e10c4002814706260284004821d06961222002c139017200dc02e80050102102c05b8431086e131425b82730a5a) (q (ReplayFast.packedGroup 5 0x87422d400b844a0014000800b001a10dc25b83130cfe1ed4303400d80c20e6c364800d01a618ac367400b8016089401e400d88621b3a005c00b0002089412e400b8192002c34083e70a49002e00080fd019204542928431015d002600480078d5a000c2178007010602340ef8419001601741e6859501020ff410f80c08017000c046800b043a0302005c419010610f429684af0f6a004a003c0030d5a001c002800b001a0044007868100de00a2007c67b000610bc356839b07920ff41f78415001e0e02008c6ad048e000c1cd802d0d09003600280070016000c1cd800d0d06097c02680c1043a190a006c005000e002c33d806d00de1a040b783c901be025c11285fa8017000c35682310016092c0be84c8801708c40ef842f073612ac06183c9001600341fb8131094e0cfc04e400d84620114496804902a214b429784af097613a44a081fb005602ac078804280170f2411881df12c6133405a87b90a5a14bc0248151095e13a44a0802b015605cc021848d092a03c40bf4007801a001c001800b0e1200340038003001608c421780050736199400a866b0f76004200ac6ad001a001c001800b04620014037866d125a032c296400b805e020c0038003085e00340ef800b002a1652005c007000610bc00680130015001e0038008802b0f040394009810600041898066800f000400480150cd20894003801987821b8a003c007002f10c4371401580620894004c0010d5a00140358009070a193a004c39b08ba073c3c6851102ee1e54030811700121e1a006c00d000203f2006c003001a00141cd801501c21ab401686ce802b000c0068005081610bc1cd808d08ba190a006c10b0019004e1128080801f003c341400d801a196a008c3770cda003e03680de801b089400383c10d09002e206805d059e09a2002c00b043a0012003c03d081a10dc00680b0800b002c003840d003a00140b5842f0a72087c21b80b1007a003625b82690029002e0068225001500360068007003a00140b5842f001e0f3400884ad119a01a2007c40d086e050425b8269002212ac02c400d81820072005c01d018200140b5800700260074217800b081a12dc21b83c1095a233421e83f10832022c06e81ee8017002c003801d000a05ac04c8225043a0244207800d002612b4466879b096100360488401085e02941128013017212d425b84d9002e016c1ca80b68017026400c807f000a0244047851b003606a4005806b021a0d741ac800f02120f5c0e6830905d609dc006400f800a0084287835900a6001c00c8091011e146c0bb840102d6007401180bf001e07d407b84b5004e09ac26c82f70149) (ReplayFast.packedGroup 2 0x70cca00140008002800b001c33280090cd60014005806d028d002e3368037082a0f2435683fc80130014003866500c2051a000c001062d001e0048391000a1ab400380010012003418980188013002400386ad000a002c356800f00021ab41cd83130c9e005c22e400f807a087c00f400b8016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13347 : (runProg 6 (evenMask 217) (s13347,get4 s13347 0) p13347).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h43 h44 h46 h55 h56 h64 h80 h84 h90 h91 h94 h103 h106 h107 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s13347 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6864,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R Z1441 u84 84) u90 90) u91 91),(R u121 Z2955 121),(R (R Z4909 u20 20) u84 84)⟩,⟨⟨(R u7 Z317 7),(R Z7396 u55 55),(R u7 Z317 7),(R u7 Z317 7)⟩,(R Z1814 u103 103),Z3458,(R (R (R Z5096 u20 20) u84 84) u91 91)⟩,⟨(R (R Z598 u80 80) u108 108),(R u44 Z2151 44),Z3809,(R Z5214 u91 91)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z2610 u122 122),(R Z4190 u90 90),(R Z5782 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z7009,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u126 (R u94 Z1541 94) 126),(R u121 Z3045 121),(R (R Z4956 u91 91) u106 106)⟩,⟨⟨(R u71 Z366 71),Z7657,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u44 Z1838 44),Z3524,(R (R Z5119 u20 20) u84 84)⟩,⟨(R (R Z677 u30 30) u46 46),(R u44 (R u43 Z2250 43) 44),Z3876,(R (R Z5321 u90 90) u91 91)⟩,⟨Z1088,(R u56 Z2671 56),(R (R Z4275 u90 90) u106 106),Z6720⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7181,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1604 u91 91),(R (R Z3235 u55 55) u64 64),(R (R (R Z5057 u20 20) u84 84) u90 90)⟩,⟨⟨Z446,Z7780,Z446,Z446⟩,Z1924,Z3594,(R (R (R Z5144 u20 20) u84 84) u117 117)⟩,⟨(R u71 Z748 71),Z2425,Z3999,(R (R Z5421 u91 91) u106 106)⟩,⟨(R u71 Z1167 71),(R u62 (R u56 Z2774 56) 62),(R Z4431 u106 106),Z6762⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7298 u80 80),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u65 Z1698 65),Z3355,(R (R (R Z5076 u20 20) u84 84) u90 90)⟩,⟨Z546,(R u56 Z2042 56),Z3739,(R (R Z5173 u20 20) u84 84)⟩,⟨(R u65 Z851 65),(R u57 Z2509 57),(R (R (R Z4130 u20 20) u84 84) u91 91),(R Z5549 u106 106)⟩,⟨(R u57 Z1242 57),(R (R u56 (R Z2899 u55 55) 56) u64 64),(R (R Z4756 u20 20) u84 84),Z6821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6920,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1469 u30 30),(R u62 (R u57 Z2970 57) 62),(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R u71 Z327 71),(R Z7472 u80 80),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1818,Z3472,(R (R (R Z5101 u20 20) u84 84) u91 91)⟩,⟨Z632,(R u44 (R u43 Z2196 43) 44),Z3829,Z5262⟩,⟨Z1032,Z2629,Z4203,Z6103⟩⟩,⟨⟨⟨(R u1 Z41 1),Z7025,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1553,(R (R (R Z3118 u108 108) u122 122) u128 128),(R Z4964 u91 91)⟩,⟨⟨Z387,Z7699,Z387,Z387⟩,Z1857,Z3546,(R (R (R Z5123 u20 20) u84 84) u117 117)⟩,⟨(R (R Z700 u80 80) u110 110),Z2295,Z3880,(R Z5339 u90 90)⟩,⟨Z1114,(R u56 Z2683 56),(R Z4319 u91 91),Z6731⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z7208,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z3260 u125 125) u128 128),(R (R Z5062 u20 20) u84 84)⟩,⟨⟨Z459,(R Z7802 u55 55),Z459,Z459⟩,(R Z1945 u46 46),Z3614,(R (R (R Z5150 u20 20) u84 84) u106 106)⟩,⟨Z779,Z2443,Z4071,(R Z5437 u91 91)⟩,⟨(R u71 Z1174 71),(R u62 (R u56 Z2783 56) 62),Z4467,(R (R Z6783 u28 28) u80 80)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z7325,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u65 Z1704 65),Z3382,(R (R (R Z5081 u20 20) u84 84) u90 90)⟩,⟨Z551,Z2071,Z3763,(R (R Z5178 u20 20) u84 84)⟩,⟨Z859,(R u121 Z2535 121),(R (R Z4142 u20 20) u84 84),Z5606⟩,⟨(R u121 Z1279 121),(R u57 Z2933 57),(R (R Z4762 u20 20) u84 84),Z6837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6952,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u94 Z1474 94),(R u57 (R u43 Z3021 43) 57),(R (R Z4920 u20 20) u84 84)⟩,⟨⟨(R u7 Z336 7),Z7539,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u44 Z1827 44),Z3491,(R (R Z5107 u20 20) u84 84)⟩,⟨Z649,(R u43 Z2215 43),Z3854,(R Z5275 u106 106)⟩,⟨(R Z1073 u117 117),Z2646,Z4227,(R Z6493 u28 28)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7046,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1560,(R u62 (R u57 Z3129 57) 62),Z4978⟩,⟨⟨(R u65 Z418 65),(R Z7717 u55 55),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1867,Z3566,(R (R Z5130 u20 20) u84 84)⟩,⟨(R u7 Z714 7),Z2334,Z3884,(R Z5371 u90 90)⟩,⟨(R u7 Z1132 7),Z2706,(R Z4367 u91 91),Z6741⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z7250 u28 28),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1637,Z3325,(R (R Z5067 u20 20) u84 84)⟩,⟨(R (R Z491 u90 90) u106 106),Z1957,Z3619,(R (R (R Z5155 u20 20) u84 84) u106 106)⟩,⟨(R u1 Z814 1),Z2454,(R Z4107 u117 117),(R (R Z5472 u91 91) u106 106)⟩,⟨(R Z1203 u20 20),(R u62 Z2790 62),(R Z4587 u106 106),Z6795⟩⟩,⟨⟨⟨Z270,Z7337,Z270,Z270⟩,Z1729,Z3425,(R (R (R Z5086 u20 20) u84 84) u90 90)⟩,⟨(R u44 Z559 44),(R (R Z2080 u103 103) u120 120),Z3780,(R (R (R Z5183 u20 20) u84 84) u117 117)⟩,⟨(R Z885 u20 20),Z2560,(R (R Z4158 u20 20) u84 84),(R Z5667 u106 106)⟩,⟨(R (R Z1311 u28 28) u30 30),(R u57 Z2941 57),(R (R Z4767 u20 20) u84 84),(R (R Z6847 u28 28) u55 55)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6976,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1499 u125 125),(R u57 Z3031 57),(R Z4952 u91 91)⟩,⟨⟨(R u7 Z342 7),Z7613,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u44 Z1833 44),Z3505,(R (R Z5113 u20 20) u84 84)⟩,⟨Z654,(R u44 (R u43 Z2246 43) 44),Z3868,(R Z5299 u117 117)⟩,⟨Z1077,Z2665,Z4251,Z6714⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7143,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1600 u91 91),Z3211,(R Z5016 u106 106)⟩,⟨⟨(R u65 Z427 65),(R (R Z7753 u28 28) u55 55),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1885,Z3572,(R (R (R Z5134 u20 20) u84 84) u117 117)⟩,⟨(R u7 Z722 7),(R (R Z2345 u110 110) u125 125),(R (R Z3978 u20 20) u84 84),(R Z5401 u90 90)⟩,⟨(R u7 Z1146 7),(R Z2740 u55 55),(R Z4407 u117 117),(R Z6754 u28 28)⟩⟩,⟨⟨⟨Z194,Z7273,Z194,Z194⟩,(R u1 Z1672 1),Z3341,(R (R Z5072 u20 20) u84 84)⟩,⟨Z514,(R (R Z1976 u110 110) u118 118),Z3713,(R (R (R Z5168 u20 20) u84 84) u117 117)⟩,⟨(R u65 Z843 65),(R (R (R (R Z2503 u80 80) u108 108) u110 110) u128 128),(R (R Z4123 u20 20) u84 84),(R Z5502 u91 91)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z2874 u103 103) u117 117) u120 120),(R (R Z4751 u20 20) u84 84),Z6806⟩⟩,⟨⟨⟨Z296,Z7346,Z296,Z296⟩,(R Z1762 u106 106),Z3451,(R (R (R Z5090 u20 20) u84 84) u91 91)⟩,⟨Z586,(R u57 (R u43 Z2095 43) 57),Z3787,(R (R (R Z5189 u20 20) u84 84) u117 117)⟩,⟨(R (R Z914 u84 84) u90 90),Z2589,(R (R Z4182 u20 20) u84 84),Z5701⟩,⟨(R Z1363 u28 28),(R u57 Z2945 57),(R (R (R Z4905 u20 20) u84 84) u90 90),Z6857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6867,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R (R Z1442 u84 84) u90 90) u91 91),(R u121 Z2963 121),(R (R (R Z4911 u20 20) u84 84) u106 106)⟩,⟨⟨(R u71 Z319 71),(R Z7437 u80 80),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1815 u107 107),Z3469,(R (R (R Z5097 u20 20) u84 84) u91 91)⟩,⟨Z599,(R Z2161 u46 46),Z3823,(R Z5220 u91 91)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z2611 u118 118) u122 122),(R Z4195 u91 91),(R Z5843 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z7016,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u126 (R u94 Z1542 94) 126),(R u121 Z3046 121),(R Z4959 u91 91)⟩,⟨⟨(R u71 Z367 71),Z7660,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1850,Z3527,(R (R Z5120 u20 20) u84 84)⟩,⟨(R u94 Z684 94),(R u44 (R u43 Z2251 43) 44),Z3877,(R (R Z5326 u90 90) u91 91)⟩,⟨(R Z1100 u30 30),(R u56 Z2672 56),(R Z4283 u90 90),Z6723⟩⟩,⟨⟨⟨Z88,(R (R Z7192 u28 28) u80 80),Z88,Z88⟩,(R Z1605 u91 91),Z3257,(R (R (R Z5058 u20 20) u84 84) u91 91)⟩,⟨⟨Z452,(R Z7796 u55 55),Z452,Z452⟩,Z1925,Z3595,(R (R Z5146 u20 20) u84 84)⟩,⟨(R u71 Z749 71),Z2430,(R Z4010 u106 106),(R Z5425 u91 91)⟩,⟨(R u71 Z1169 71),(R u62 Z2777 62),Z4443,Z6771⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z7300 u80 80),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u65 Z1700 65),Z3357,(R (R (R Z5077 u20 20) u84 84) u90 90)⟩,⟨Z547,(R u56 Z2046 56),Z3741,(R (R (R Z5174 u20 20) u84 84) u117 117)⟩,⟨(R u65 Z853 65),(R u57 Z2512 57),(R (R Z4135 u20 20) u84 84),(R Z5550 u106 106)⟩,⟨(R u57 Z1244 57),(R (R u56 (R Z2900 u55 55) 56) u64 64),(R (R Z4757 u20 20) u84 84),Z6822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6925,(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1470 u30 30),(R u62 (R u57 Z2971 57) 62),(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R u71 Z328 71),Z7505,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u44 Z1820 44),Z3475,(R (R Z5102 u20 20) u84 84)⟩,⟨Z635,(R u44 (R u43 Z2198 43) 44),Z3830,(R Z5264 u117 117)⟩,⟨Z1044,(R Z2634 u55 55),(R Z4214 u106 106),Z6245⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z7035 u55 55),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1554,(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z4965 u91 91)⟩,⟨⟨(R u1 Z389 1),Z7703,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1860,Z3548,(R (R Z5125 u20 20) u84 84)⟩,⟨(R u7 Z707 7),Z2310,Z3881,(R (R Z5342 u90 90) u106 106)⟩,⟨(R u94 Z1119 94),Z2694,(R (R Z4331 u91 91) u106 106),(R Z6733 u80 80)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z7220,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3319,(R (R (R Z5063 u20 20) u84 84) u106 106)⟩,⟨(R Z487 u90 90),(R Z1948 u46 46),Z3615,(R (R (R Z5151 u20 20) u84 84) u106 106)⟩,⟨Z780,(R (R Z2449 u103 103) u107 107),(R Z4083 u106 106),(R (R Z5439 u91 91) u117 117)⟩,⟨(R u71 Z1175 71),(R u62 (R u56 Z2786 56) 62),Z4545,(R Z6785 u80 80)⟩⟩,⟨⟨⟨Z247,Z7332,Z247,Z247⟩,Z1712,Z3384,(R (R (R Z5082 u20 20) u84 84) u90 90)⟩,⟨(R u44 Z553 44),Z2074,Z3775,(R (R (R Z5179 u20 20) u84 84) u117 117)⟩,⟨Z864,(R u121 Z2541 121),(R (R Z4146 u20 20) u84 84),(R Z5616 u106 106)⟩,⟨(R u121 Z1280 121),(R u57 Z2935 57),(R (R Z4763 u20 20) u84 84),(R Z6840 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6959,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u94 Z1476 94),(R u57 Z3022 57),(R Z4922 u91 91)⟩,⟨⟨(R u7 Z337 7),Z7547,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u44 Z1829 44),Z3495,(R (R Z5108 u20 20) u84 84)⟩,⟨Z651,(R u44 (R u43 Z2243 43) 44),Z3859,Z5286⟩,⟨(R Z1074 u117 117),Z2660,Z4231,(R Z6495 u28 28)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7072 u28 28) u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1562,(R u62 (R u57 Z3130 57) 62),Z4989⟩,⟨⟨(R u65 Z421 65),(R (R Z7740 u28 28) u55 55),(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1868 u108 108),Z3568,(R (R Z5131 u20 20) u84 84)⟩,⟨(R u7 Z716 7),Z2336,Z3886,(R (R Z5376 u90 90) u106 106)⟩,⟨(R u7 Z1135 7),(R (R Z2715 u84 84) u120 120),Z4371,(R Z6749 u80 80)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z7258,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u94 Z1643 94),Z3326,(R (R Z5068 u20 20) u84 84)⟩,⟨(R (R Z492 u90 90) u106 106),Z1963,Z3620,(R (R (R Z5156 u20 20) u84 84) u106 106)⟩,⟨(R u1 Z817 1),(R u44 Z2461 44),Z4113,(R Z5492 u91 91)⟩,⟨(R Z1229 u84 84),(R u62 Z2792 62),(R Z4659 u117 117),Z6798⟩⟩,⟨⟨⟨Z288,Z7338,Z288,Z288⟩,Z1744,Z3427,(R (R (R Z5087 u20 20) u84 84) u90 90)⟩,⟨(R u44 Z561 44),(R (R Z2081 u103 103) u120 120),Z3783,(R (R Z5185 u20 20) u84 84)⟩,⟨(R Z887 u20 20),Z2581,(R (R Z4162 u20 20) u84 84),(R Z5671 u106 106)⟩,⟨(R Z1312 u28 28),(R u57 Z2942 57),Z4779,Z6848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6985,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u126 (R u94 Z1530 94) 126),(R u57 (R u43 Z3032 43) 57),(R Z4953 u91 91)⟩,⟨⟨(R u71 Z361 71),Z7616,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u44 Z1835 44),Z3517,(R (R Z5114 u20 20) u84 84)⟩,⟨Z657,(R u44 (R u43 Z2247 43) 44),Z3873,(R (R Z5313 u90 90) u91 91)⟩,⟨Z1079,Z2666,(R (R Z4255 u90 90) u91 91),(R Z6716 u80 80)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7145,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1601 u91 91),(R (R Z3232 u55 55) u64 64),(R Z5020 u106 106)⟩,⟨⟨(R u65 Z428 65),Z7769,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1919 u103 103),Z3575,(R (R Z5136 u20 20) u84 84)⟩,⟨(R u71 Z742 71),Z2401,Z3982,(R (R Z5413 u90 90) u117 117)⟩,⟨(R u71 Z1158 71),(R Z2741 u55 55),Z4413,Z6756⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z7275,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u65 Z1689 65),Z3351,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91)⟩,⟨(R Z541 u107 107),(R u7 Z1990 7),Z3716,(R (R Z5170 u20 20) u84 84)⟩,⟨(R u65 Z845 65),(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R Z4124 u20 20) u84 84),(R Z5508 u91 91)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z2875 u103 103) u117 117) u120 120),(R (R (R Z4752 u20 20) u84 84) u90 90),Z6810⟩⟩,⟨⟨⟨(R u7 Z302 7),Z7370,(R u7 Z302 7),(R u7 Z302 7)⟩,(R u43 Z1773 43),Z3454,(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106)⟩,⟨(R (R Z594 u80 80) u108 108),(R u121 Z2126 121),Z3789,(R (R Z5192 u20 20) u84 84)⟩,⟨(R (R Z916 u84 84) u90 90),Z2602,(R (R Z4183 u20 20) u84 84),(R Z5715 u106 106)⟩,⟨(R Z1364 u28 28),(R u57 Z2946 57),(R (R (R Z4906 u20 20) u84 84) u91 91),Z6858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6868 u55 55),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1447,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4913 u20 20) u84 84)⟩,⟨⟨(R u71 Z320 71),(R (R Z7446 u28 28) u80 80),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1816 u103 103) u107 107),Z3470,(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117)⟩,⟨Z609,(R u44 (R u43 Z2191 43) 44),Z3826,(R Z5231 u117 117)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z2612 u118 118) u122 122),Z4198,Z5856⟩⟩,⟨⟨⟨(R u1 Z37 1),Z7017,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u126 (R u94 Z1546 94) 126),(R u121 Z3055 121),(R Z4960 u91 91)⟩,⟨⟨(R u71 Z370 71),Z7668,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1851,Z3531,(R (R Z5121 u20 20) u84 84)⟩,⟨(R u94 Z686 94),(R u44 Z2253 44),Z3878,(R Z5327 u90 90)⟩,⟨Z1105,(R u56 Z2677 56),(R Z4311 u90 90),Z6724⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7193 u80 80),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1606,(R (R Z3258 u125 125) u128 128),(R (R Z5060 u20 20) u84 84)⟩,⟨⟨Z453,Z7798,Z453,Z453⟩,Z1928,Z3596,(R (R Z5147 u20 20) u84 84)⟩,⟨(R u71 Z751 71),Z2431,Z4042,(R (R Z5427 u91 91) u117 117)⟩,⟨(R u71 Z1171 71),(R u62 Z2780 62),Z4447,Z6772⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z7313,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u65 Z1701 65),Z3372,(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106)⟩,⟨Z548,(R u56 Z2047 56),Z3756,(R (R Z5176 u20 20) u84 84)⟩,⟨(R u65 Z854 65),(R u57 Z2518 57),(R (R Z4138 u20 20) u84 84),Z5576⟩,⟨(R u57 Z1245 57),(R (R u56 (R Z2902 u55 55) 56) u64 64),(R (R (R Z4758 u20 20) u84 84) u106 106),Z6831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6931 u55 55),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1471 u30 30),(R u62 (R u57 Z2972 57) 62),(R (R (R Z4917 u20 20) u84 84) u117 117)⟩,⟨⟨(R u71 Z330 71),(R Z7512 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u44 Z1823 44),Z3488,(R (R Z5103 u20 20) u84 84)⟩,⟨Z646,(R u43 Z2200 43),Z3833,Z5266⟩,⟨Z1046,(R Z2635 u55 55),(R Z4215 u106 106),Z6359⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z7038 u80 80),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1555,(R (R (R Z3123 u108 108) u122 122) u128 128),Z4966⟩,⟨⟨(R u1 Z398 1),Z7705,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1863,Z3563,(R (R Z5126 u20 20) u84 84)⟩,⟨(R u7 Z710 7),(R Z2316 u46 46),Z3882,(R Z5350 u90 90)⟩,⟨(R Z1125 u118 118),Z2695,(R Z4339 u91 91),(R Z6738 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z7241,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3321,(R (R Z5065 u20 20) u84 84)⟩,⟨(R (R Z489 u90 90) u106 106),Z1951,Z3616,(R (R (R Z5152 u20 20) u84 84) u106 106)⟩,⟨Z783,(R (R Z2452 u103 103) u107 107),Z4091,(R Z5449 u91 91)⟩,⟨Z1177,(R u62 (R u56 Z2787 56) 62),(R Z4559 u106 106),(R Z6786 u80 80)⟩⟩,⟨⟨⟨Z265,Z7334,Z265,Z265⟩,Z1717,Z3388,(R (R (R Z5083 u20 20) u84 84) u90 90)⟩,⟨(R u44 Z555 44),(R (R Z2077 u103 103) u120 120),Z3776,(R (R Z5181 u20 20) u84 84)⟩,⟨Z881,(R u121 Z2547 121),(R (R (R Z4150 u20 20) u84 84) u106 106),(R Z5634 u117 117)⟩,⟨(R (R Z1282 u90 90) u91 91),(R u57 Z2936 57),(R (R (R Z4764 u20 20) u84 84) u117 117),(R Z6841 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6965,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u94 Z1481 94),(R u57 Z3029 57),Z4935⟩,⟨⟨(R u7 Z339 7),Z7581,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1831,Z3498,(R (R Z5110 u20 20) u84 84)⟩,⟨Z652,(R u44 (R u43 Z2244 43) 44),Z3861,Z5287⟩,⟨(R Z1075 u117 117),Z2661,(R Z4238 u117 117),Z6503⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7075 u80 80),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1563,(R u62 (R u57 Z3131 57) 62),Z4990⟩,⟨⟨(R u65 Z422 65),(R Z7741 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1871,Z3569,(R (R Z5132 u20 20) u84 84)⟩,⟨(R u7 Z719 7),Z2339,Z3907,(R (R Z5377 u90 90) u106 106)⟩,⟨(R u7 Z1137 7),(R (R Z2717 u84 84) u120 120),Z4375,Z6750⟩⟩,⟨⟨⟨(R Z190 u84 84),Z7262,(R Z190 u84 84),(R Z190 u84 84)⟩,(R (R Z1657 u80 80) u128 128),Z3333,(R (R (R Z5069 u20 20) u84 84) u117 117)⟩,⟨Z493,(R (R Z1971 u110 110) u118 118),Z3675,(R (R Z5166 u20 20) u84 84)⟩,⟨(R u1 Z823 1),Z2463,Z4119,(R Z5494 u91 91)⟩,⟨(R (R Z1230 u84 84) u120 120),Z2869,Z4671,Z6799⟩⟩,⟨⟨⟨Z294,Z7340,Z294,Z294⟩,Z1750,Z3428,(R (R (R Z5088 u20 20) u84 84) u91 91)⟩,⟨(R u44 Z564 44),(R u57 (R u43 Z2086 43) 57),Z3784,(R (R Z5186 u20 20) u84 84)⟩,⟨(R (R Z911 u84 84) u90 90),Z2582,(R (R Z4171 u20 20) u84 84),(R Z5683 u117 117)⟩,⟨(R (R Z1314 u28 28) u30 30),(R u57 Z2943 57),Z4848,Z6849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7002,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u126 (R u94 Z1535 94) 126),(R u57 Z3033 57),(R Z4954 u91 91)⟩,⟨⟨(R u71 Z363 71),Z7636,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u44 Z1836 44),Z3519,(R (R Z5115 u20 20) u84 84)⟩,⟨Z663,(R u44 (R u43 Z2248 43) 44),Z3874,(R (R Z5314 u90 90) u91 91)⟩,⟨Z1082,(R u56 Z2667 56),(R Z4259 u90 90),Z6717⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7173 u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1602 u91 91),(R (R Z3233 u55 55) u64 64),Z5040⟩,⟨⟨(R u65 Z431 65),Z7777,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1920 u103 103) u117 117),Z3589,(R (R Z5137 u20 20) u84 84)⟩,⟨(R u71 Z745 71),(R u43 Z2407 43),Z3983,(R Z5417 u90 90)⟩,⟨(R u71 Z1163 71),(R Z2743 u55 55),Z4419,Z6757⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z7276,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u65 Z1694 65),Z3352,(R (R (R Z5074 u20 20) u84 84) u90 90)⟩,⟨(R (R Z544 u91 91) u107 107),Z2030,Z3733,(R (R Z5171 u20 20) u84 84)⟩,⟨(R u65 Z847 65),(R (R (R (R Z2506 u80 80) u108 108) u110 110) u128 128),(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z5511 u106 106)⟩,⟨Z1235,(R (R Z2876 u103 103) u120 120),(R (R (R Z4753 u20 20) u84 84) u91 91),Z6811⟩⟩,⟨⟨⟨(R u7 Z308 7),Z7377,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u43 Z1779 43),Z3455,(R (R (R Z5094 u20 20) u84 84) u91 91)⟩,⟨(R (R Z595 u80 80) u108 108),(R (R Z2131 u106 106) u107 107),Z3801,(R Z5206 u90 90)⟩,⟨(R Z938 u20 20),(R (R Z2607 u118 118) u122 122),(R (R Z4186 u20 20) u84 84),(R Z5739 u117 117)⟩,⟨(R Z1365 u28 28),(R u57 Z2947 57),(R (R Z4907 u20 20) u84 84),Z6861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6916 u55 55),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1461,(R u62 (R u57 Z2966 57) 62),(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R u71 Z321 71),(R Z7461 u80 80),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1817 u103 103) u107 107),Z3471,(R (R (R Z5100 u20 20) u84 84) u91 91)⟩,⟨Z625,(R u44 (R u43 Z2194 43) 44),Z3827,Z5239⟩,⟨Z1023,Z2623,Z4199,Z5987⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7021 u55 55),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u94 (R Z1547 u90 90) 94),(R (R Z3093 u28 28) u64 64),(R Z4961 u91 91)⟩,⟨⟨(R Z386 u80 80),Z7698,(R Z386 u80 80),(R Z386 u80 80)⟩,Z1856,Z3545,(R (R Z5122 u20 20) u84 84)⟩,⟨(R u94 Z695 94),(R u44 Z2258 44),Z3879,(R Z5338 u90 90)⟩,⟨(R u94 Z1110 94),(R u56 Z2678 56),(R Z4315 u91 91),Z6725⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z7195 u80 80),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1614,(R (R Z3259 u125 125) u128 128),(R (R Z5061 u20 20) u84 84)⟩,⟨⟨Z456,Z7801,Z456,Z456⟩,Z1936,Z3613,(R (R (R Z5149 u20 20) u84 84) u106 106)⟩,⟨Z774,Z2437,(R (R Z4051 u20 20) u84 84),(R (R Z5433 u91 91) u106 106)⟩,⟨(R u71 Z1172 71),(R u62 Z2781 62),(R Z4455 u117 117),(R Z6779 u80 80)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z7320,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u65 Z1703 65),Z3373,(R (R (R Z5080 u20 20) u84 84) u90 90)⟩,⟨(R u44 Z550 44),Z2067,Z3757,(R (R Z5177 u20 20) u84 84)⟩,⟨(R u65 Z856 65),(R u57 Z2521 57),(R (R Z4139 u20 20) u84 84),Z5586⟩,⟨(R u57 Z1248 57),(R (R u56 Z2904 56) u64 64),(R (R Z4761 u20 20) u84 84),Z6832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6939 u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1472 u30 30),Z3018,(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z7515,(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,(R u44 Z1826 44),Z3489,(R (R (R Z5105 u20 20) u84 84) u106 106)⟩,⟨Z647,(R u43 Z2207 43),Z3839,(R Z5272 u106 106)⟩,⟨Z1070,Z2645,Z4223,(R Z6363 u28 28)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7043 u28 28),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1557,(R u62 (R u57 Z3125 57) 62),Z4977⟩,⟨⟨(R u65 Z415 65),Z7713,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1866 u108 108),Z3564,(R (R (R Z5128 u20 20) u84 84) u106 106)⟩,⟨(R u7 Z713 7),(R Z2320 u46 46),Z3883,(R Z5351 u90 90)⟩,⟨Z1129,Z2700,(R Z4343 u91 91),Z6740⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z7247 u55 55),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u94 Z1633 94),Z3323,(R (R Z5066 u20 20) u84 84)⟩,⟨(R (R Z490 u90 90) u106 106),Z1954,Z3617,(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117)⟩,⟨Z784,(R (R Z2453 u103 103) u107 107),Z4095,(R (R Z5468 u91 91) u106 106)⟩,⟨(R u56 Z1197 56),(R u62 Z2789 62),(R (R Z4575 u106 106) u117 117),Z6794⟩⟩,⟨⟨⟨Z269,Z7336,Z269,Z269⟩,Z1726,Z3422,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117)⟩,⟨Z557,(R (R Z2079 u103 103) u120 120),Z3778,(R (R Z5182 u20 20) u84 84)⟩,⟨Z882,(R u121 Z2548 121),(R (R (R Z4151 u20 20) u84 84) u106 106),Z5642⟩,⟨(R (R Z1310 u28 28) u30 30),(R u57 Z2939 57),(R (R Z4766 u20 20) u84 84),(R Z6843 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6975,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1487,(R u57 (R u43 Z3030 43) 57),(R Z4950 u90 90)⟩,⟨⟨(R u7 Z340 7),Z7605,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u44 Z1832 44),Z3503,(R (R (R Z5111 u20 20) u84 84) u117 117)⟩,⟨Z653,(R u44 (R u43 Z2245 43) 44),Z3866,Z5290⟩,⟨Z1076,Z2663,Z4245,Z6593⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7130 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1566,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z5010⟩,⟨⟨(R u65 Z424 65),(R Z7749 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1879,Z3570,(R (R Z5133 u20 20) u84 84)⟩,⟨(R u7 Z720 7),(R (R Z2344 u110 110) u125 125),Z3974,(R (R Z5380 u90 90) u106 106)⟩,⟨(R u7 Z1141 7),(R (R Z2718 u84 84) u120 120),(R Z4383 u106 106),Z6753⟩⟩,⟨⟨⟨(R Z191 u84 84),Z7265,(R Z191 u84 84),(R Z191 u84 84)⟩,(R u1 Z1666 1),Z3335,(R (R Z5071 u20 20) u84 84)⟩,⟨(R u43 Z503 43),(R (R Z1975 u110 110) u118 118),Z3710,(R (R Z5167 u20 20) u84 84)⟩,⟨(R u65 Z840 65),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R Z4122 u20 20) u84 84),(R Z5498 u91 91)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z2872 u103 103) u117 117) u120 120),(R Z4679 u117 117),Z6800⟩⟩,⟨⟨⟨Z295,(R Z7342 u55 55),Z295,Z295⟩,(R Z1760 u106 106),Z3446,(R (R (R Z5089 u20 20) u84 84) u91 91)⟩,⟨Z575,(R u57 Z2089 57),Z3786,(R (R (R Z5188 u20 20) u84 84) u117 117)⟩,⟨(R (R Z912 u84 84) u90 90),Z2586,(R (R (R Z4175 u20 20) u84 84) u117 117),Z5692⟩,⟨Z1358,(R u57 Z2944 57),(R Z4867 u106 106),Z6856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7003,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u126 (R u94 Z1536 94) 126),(R u57 (R u43 Z3034 43) 57),(R Z4955 u91 91)⟩,⟨⟨(R u71 Z364 71),Z7654,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1837,Z3521,(R (R (R Z5117 u20 20) u84 84) u106 106)⟩,⟨(R (R Z676 u30 30) u46 46),(R u44 (R u43 Z2249 43) 44),Z3875,(R (R (R Z5317 u90 90) u91 91) u106 106)⟩,⟨Z1083,Z2669,(R Z4263 u90 90),Z6719⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7179,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1603,(R Z3234 u64 64),Z5056⟩,⟨⟨Z440,Z7779,Z440,Z440⟩,(R (R Z1923 u103 103) u117 117),Z3591,(R (R (R Z5138 u20 20) u84 84) u106 106)⟩,⟨(R u71 Z746 71),(R u43 Z2418 43),Z3995,(R Z5418 u91 91)⟩,⟨(R u71 Z1165 71),Z2744,Z4423,Z6759⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7295 u80 80),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u65 Z1695 65),Z3353,(R (R (R Z5075 u20 20) u84 84) u90 90)⟩,⟨(R (R Z545 u91 91) u107 107),(R u56 Z2033 56),Z3738,(R (R Z5172 u20 20) u84 84)⟩,⟨(R u65 Z849 65),Z2507,(R (R (R Z4127 u20 20) u84 84) u90 90),Z5515⟩,⟨(R u57 Z1239 57),(R u56 Z2891 56),(R (R Z4755 u20 20) u84 84),Z6818⟩⟩,⟨⟨⟨(R u7 Z310 7),Z7378,(R u7 Z310 7),(R u7 Z310 7)⟩,(R (R Z1813 u103 103) u107 107),Z3456,(R (R (R Z5095 u20 20) u84 84) u91 91)⟩,⟨(R (R Z597 u80 80) u108 108),(R u44 Z2140 44),Z3806,(R Z5208 u91 91)⟩,⟨(R Z940 u20 20),(R (R Z2608 u118 118) u122 122),(R (R Z4187 u20 20) u84 84),(R Z5772 u106 106)⟩,⟨Z1439,(R u57 Z2948 57),(R (R Z4908 u20 20) u84 84),(R Z6862 u55 55)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13347 ok13347)
