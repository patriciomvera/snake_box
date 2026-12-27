import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s28699 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102263910203450) (lf 1044957173836922968) (lf 57349)) (node (lf 1400875) (lf 900819985864507444) (lf 1400875) (lf 1400875)) (node (lf 936861435992506508) (lf 138000521592844) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2039929) (lf 828753600296828940) (lf 2039929) (lf 2039929))) (node (node (lf 81000834017453136398098442) (lf 900805692213133336) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1499191) (lf 1008906378532274230) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 1130525563267301412) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326231) (lf 127555698065428) (lf 3326231) (lf 3326231))) (node (node (lf 10470203524) (lf 136347495596056) (lf 10470203524) (lf 10470203524)) (node (lf 21475369022) (lf 126456722931776) (lf 21475369022) (lf 21475369022)) (node (lf 123710025195679) (lf 134705745264708) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244369) (lf 7231889373497756303386) (lf 3244369) (lf 3244369))) (node (node (lf 10671579287) (lf 1035913683047972892) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177416278150) (lf 15435874388) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9076870067985174806694) (lf 127554354970632) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 5637341195) (lf 127555698245674) (lf 5637341195) (lf 5637341195)))) (node (node (node (lf 1335435) (lf 109960223342664) (lf 1335435) (lf 1335435)) (node (lf 1351104630041640972) (lf 109956800512052) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027448519) (lf 138001058529300) (lf 14027448519) (lf 14027448519)) (node (lf 9445854496202495295672) (lf 7969885229540465754124) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1187979) (lf 1026915279751708696) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651925158) (lf 864793388674187322) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426865737) (lf 138000521838634) (lf 66526426865737) (lf 66526426865737)) (node (lf 3457321) (lf 8781587009179482718228) (lf 3457321) (lf 3457321))) (node (node (lf 48929945346069) (lf 16643981336) (lf 48929945346069) (lf 48929945346069)) (node (lf 4765294659) (lf 1008916274808094792) (lf 4765294659) (lf 4765294659)) (node (lf 17248821465) (lf 1130534362313244752) (lf 17248821465) (lf 17248821465)) (node (lf 3391845) (lf 7674593222366639472676) (lf 3391845) (lf 3391845))) (node (node (lf 1008911880251736208) (lf 94563637559340) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 128106595147973) (lf 123159932829786) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906480301) (lf 118759067680776) (lf 15906480301) (lf 15906480301)) (node (lf 837755296490422283) (lf 972886382975057990) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 10000375941) (lf 125351037141003) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486564) (lf 688180) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553310987325458780586000) (lf 138000521674774) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3227907) (lf 8781325800401094754324) (lf 3227907) (lf 3227907))) (node (node (lf 14026940557) (lf 981884780365135896) (lf 14026940557) (lf 14026940557)) (node (lf 105015911211163) (lf 102261695610938) (lf 105015911211163) (lf 105015911211163)) (node (lf 136354476007624) (lf 134703463399494) (lf 136354476007624) (lf 136354476007624)) (node (lf 3359031) (lf 1044926383081701398) (lf 3359031) (lf 3359031))) (node (node (lf 120407060603027) (lf 1035913683047710748) (lf 120407060603027) (lf 120407060603027)) (node (lf 55530505183301) (lf 1035940071327055948) (lf 55530505183301) (lf 55530505183301)) (node (lf 195719848542244) (lf 747678904554258440) (lf 195719848542244) (lf 195719848542244)) (node (lf 3482023) (lf 7231979450987862016036) (lf 3482023) (lf 3482023))) (node (node (lf 8338730055520019054755) (lf 105564659515436) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 15435907174) (lf 58829979623499) (lf 58829979623499)) (node (lf 974899) (lf 972885277557686280) (lf 974899) (lf 974899)) (node (lf 94561490010123) (lf 936857586492899398) (lf 94561490010123) (lf 94561490010123)))) (node (node (node (lf 1677860873) (lf 14630469643) (lf 1677860873) (lf 1677860873)) (node (lf 12886352016) (lf 7379562420672666271798) (lf 12886352016) (lf 12886352016)) (node (lf 6107603027) (lf 1130507970409906202) (lf 6107603027) (lf 6107603027)) (node (lf 3244301) (lf 8191102047635353419796) (lf 3244301) (lf 3244301))) (node (node (lf 12013756563) (lf 1026930672914726936) (lf 12013756563) (lf 12013756563)) (node (lf 34638576148511) (lf 8486421113790339317824) (lf 34638576148511) (lf 34638576148511)) (node (lf 745549) (lf 134704671424600) (lf 745549) (lf 745549)) (node (lf 3195205) (lf 7969849206241004863510) (lf 3195205) (lf 3195205))) (node (node (lf 86322065875085) (lf 105563585773596) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026930679425286276) (lf 123151745466452) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61029808136231) (lf 936831191234035720) (lf 61029808136231) (lf 61029808136231)) (node (lf 3383707) (lf 936849888703545382) (lf 3383707) (lf 3383707))) (node (node (lf 1368103) (lf 11543412780) (lf 1368103) (lf 1368103)) (node (lf 5436448843) (lf 138001997414408) (lf 5436448843) (lf 5436448843)) (node (lf 1859795) (lf 792714907673067532) (lf 1859795) (lf 1859795)) (node (lf 9060401204) (lf 1044946177378304068) (lf 9060401204) (lf 9060401204))))) (node (node (node (node (lf 548899) (lf 12482723851) (lf 548899) (lf 548899)) (node (lf 90068884478223274941366282) (lf 1026920777309929524) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 1130514566540247052) (lf 1695823) (lf 1695823)) (node (lf 25233924184) (lf 7453250294686092181516) (lf 25233924184) (lf 25233924184))) (node (node (lf 112710479093893) (lf 981870486713761816) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107957927) (lf 12214517814) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603593) (lf 138000521805862) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162395) (lf 7453367392674450538516) (lf 3162395) (lf 3162395))) (node (node (lf 47830836387863) (lf 125351037157400) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953575609) (lf 918844282260521032) (lf 12953575609) (lf 12953575609)) (node (lf 123160269275294) (lf 1103500669249847366) (lf 123160269275294) (lf 123160269275294)) (node (lf 3490133) (lf 7969759136447480545306) (lf 3490133) (lf 3490133))) (node (node (lf 14966579351) (lf 981870486714236956) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964805) (lf 119853881704534) (lf 48933166964805) (lf 48933166964805)) (node (lf 136904835899593) (lf 999890383049900040) (lf 136904835899593) (lf 136904835899593)) (node (lf 125353386082328) (lf 111063023878218) (lf 125353386082328) (lf 125353386082328)))) (node (node (node (lf 1597603) (lf 112159246434380) (lf 1597603) (lf 1597603)) (node (lf 130304007577771) (lf 13422362676) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966972619) (lf 1130512368053829652) (lf 14966972619) (lf 14966972619)) (node (lf 2056381) (lf 5682272796012252938260) (lf 2056381) (lf 2056381))) (node (node (lf 1302667) (lf 109955995041816) (lf 1302667) (lf 1302667)) (node (lf 9076653868811560468630) (lf 8043681238323460374586) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287234073) (lf 1130512369530224682) (lf 53332287234073) (lf 53332287234073)) (node (lf 3309867) (lf 6272586621870053474326) (lf 3309867) (lf 3309867))) (node (node (lf 1261056275853246472) (lf 8043555121041219354652) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 13624713411) (lf 126457259802696) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 1130534362850115672) (lf 6913040483) (lf 6913040483)) (node (lf 3359079) (lf 882802294994272292) (lf 3359079) (lf 3359079))) (node (node (lf 2617548835) (lf 11543150636) (lf 2617548835) (lf 2617548835)) (node (lf 119311039013061) (lf 1117012562409242714) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927727) (lf 108863999754248) (lf 7449927727) (lf 7449927727)) (node (lf 918820090991050763) (lf 1071975470382039128) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 13221666949) (lf 1106004) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488437388) (lf 1008926169741606964) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085556937) (lf 1103490770423824406) (lf 123709085556937) (lf 123709085556937)) (node (lf 3350935) (lf 828752501322055700) (lf 3350935) (lf 3350935))) (node (node (lf 1204243) (lf 102260353220632) (lf 1204243) (lf 1204243)) (node (lf 9224218816401005428890) (lf 981886980462428218) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232909840411) (lf 134704134488144) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473723) (lf 891809493309505558) (lf 3473723) (lf 3473723))) (node (node (lf 8043492070650799079562) (lf 7527091322972686172188) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 97926090784102505085681668) (lf 981896876067078220) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108474425509) (lf 882786895388639240) (lf 128108474425509) (lf 128108474425509)) (node (lf 3424627) (lf 8191327236412815376420) (lf 3424627) (lf 3424627))) (node (node (lf 3557138469) (lf 918828887621337132) (lf 3557138469) (lf 3557138469)) (node (lf 99740291233317385855918090) (lf 134700106678280) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1666396739890462770) (lf 999907975236206600) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 918828887084204043) (lf 127556906319946) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 221195) (lf 15033491552) (lf 221195) (lf 221195)) (node (lf 3557187603) (lf 8043681236124437119030) (lf 3557187603) (lf 3557187603)) (node (lf 14698569923) (lf 1130517866014703642) (lf 14698569923) (lf 14698569923)) (node (lf 3211535) (lf 101166882127892) (lf 3211535) (lf 3211535))) (node (node (lf 29139004497941) (lf 112155823800344) (lf 29139004497941) (lf 29139004497941)) (node (lf 11732412989545260630046) (lf 1035933474257272896) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 794653) (lf 138004682702958) (lf 794653) (lf 794653)) (node (lf 3227975) (lf 1044942875756363798) (lf 3227975) (lf 3227975))) (node (node (lf 846763051944411276) (lf 109961632350236) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 56630687899719) (lf 136347495612500) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608643271) (lf 765696601867108360) (lf 128108608643271) (lf 128108608643271)) (node (lf 85763786211339) (lf 1071957877524906022) (lf 85763786211339) (lf 85763786211339))) (node (node (lf 88859811120685952352403462) (lf 8265123224305089069100) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5167947789) (lf 138003205521416) (lf 5167947789) (lf 5167947789)) (node (lf 2040053) (lf 7674512144379207122956) (lf 2040053) (lf 2040053)) (node (lf 425995) (lf 1044957172494745668) (lf 425995) (lf 425995))))) (node (node (node (node (lf 1204357) (lf 918844280247222283) (lf 1204357) (lf 1204357)) (node (lf 94569476931722) (lf 12482723892) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449747535) (lf 1103464382010146836) (lf 7449747535) (lf 7449747535)) (node (lf 141303956185305) (lf 891809492638416908) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 7526974222789667537028) (lf 1116978477548142616) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101717107859607) (lf 8412724203990356328502) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769431) (lf 1130512369261789222) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293467) (lf 7674737328758622568468) (lf 3293467) (lf 3293467))) (node (node (lf 84023517546408279848181766) (lf 704536) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12953559225) (lf 109958277005384) (lf 12953559225) (lf 12953559225)) (node (lf 53332690018385) (lf 1130534361642156102) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277145) (lf 882806692369694746) (lf 3277145) (lf 3277145))) (node (node (lf 15101075615) (lf 123155772080156) (lf 15101075615) (lf 15101075615)) (node (lf 48933166964745) (lf 15033172054) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355080093896) (lf 882798990016725000) (lf 136355080093896) (lf 136355080093896)) (node (lf 136348502523928) (lf 15570763952) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 1409359877) (lf 1117004866834595916) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511141) (lf 13690830900) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845519) (lf 1103503964429336596) (lf 16040845519) (lf 16040845519)) (node (lf 2007229) (lf 792716007721582612) (lf 2007229) (lf 2007229))) (node (node (lf 1695903) (lf 123151745187864) (lf 1695903) (lf 1695903)) (node (lf 16644513974) (lf 918836584202731578) (lf 16644513974) (lf 16644513974)) (node (lf 103972048106303450790821912) (lf 1130525563669954602) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3457325) (lf 7231862349700968775702) (lf 3457325) (lf 3457325))) (node (node (lf 85231410240267290920763402) (lf 819740897712701468) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161600707) (lf 1008918473160163404) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 96766418583560) (lf 15369789635) (lf 15369789635)) (node (lf 3391851) (lf 972874287541846052) (lf 3391851) (lf 3391851))) (node (node (lf 11476967587) (lf 100067101294636) (lf 11476967587) (lf 11476967587)) (node (lf 8560262142083443769540) (lf 125359358771296) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040902862) (lf 122058139484168) (lf 16040902862) (lf 16040902862)) (node (lf 85770967367708) (lf 127556101013566) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 73735) (lf 125353386082390) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 1117015860944044084) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322191048) (lf 1103500666028621846) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3383707) (lf 7969732111551181389844) (lf 3383707) (lf 3383707))) (node (node (lf 3422773267) (lf 105558753935384) (lf 3422773267) (lf 3422773267)) (node (lf 12685107357) (lf 1035930175990972474) (lf 12685107357) (lf 12685107357)) (node (lf 120410684874907) (lf 138003608895582) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309887) (lf 127555161210902) (lf 3309887) (lf 3309887))) (node (node (lf 1286173) (lf 7527109337371195686940) (lf 1286173) (lf 1286173)) (node (lf 125907571876035) (lf 9150593979034708475980) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108474179749) (lf 972858889278226440) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424633) (lf 891809494383247398) (lf 3424633) (lf 3424633))) (node (node (lf 125905692565667) (lf 112161729380396) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410282221763) (lf 137999044263944) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007219) (lf 127556905418760) (lf 2007219) (lf 2007219)) (node (lf 1026915279751708683) (lf 999917876880851032) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 1269899) (lf 15435874315) (lf 1269899) (lf 1269899)) (node (lf 12282388627) (lf 112162400469046) (lf 12282388627) (lf 12282388627)) (node (lf 5973385285) (lf 1130494776941264932) (lf 5973385285) (lf 5973385285)) (node (lf 3326223) (lf 127555161194516) (lf 3326223) (lf 3326223))) (node (node (lf 83417800140907063963435012) (lf 1117004865827602456) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 864796144299327646) (lf 12885606464) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1826911) (lf 1130517868430622782) (lf 1826911) (lf 1826911)) (node (lf 3408201) (lf 8191291199919214952470) (lf 3408201) (lf 3408201))) (node (node (lf 6375596059) (lf 8412634117704157593628) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768226848774) (lf 1117012562409111636) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805324288199) (lf 127553683800072) (lf 135805324288199) (lf 135805324288199)) (node (lf 9328558104) (lf 8191327237512327004198) (lf 9328558104) (lf 9328558104))) (node (node (lf 1035927981061849222) (lf 8412724198492798189612) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886871749) (lf 16846225416) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121147447) (lf 828744804203675660) (lf 8121147447) (lf 8121147447)) (node (lf 100064886947894) (lf 8191327255104513048646) (lf 100064886947894) (lf 100064886947894))))) (node (node (node (node (lf 1204359) (lf 1008916276754251848) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 1035933474257109044) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1130496974890811412) (lf 6375989319) (lf 6375989319)) (node (lf 9445854497302812360920) (lf 891813890684928012) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 253969) (lf 900814488306286616) (lf 253969) (lf 253969)) (node (lf 105015642841239) (lf 126456051843126) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882073) (lf 1130525563401519142) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227943) (lf 7674755343157132083220) (lf 3227943) (lf 3227943))) (node (node (lf 100065692762246) (lf 15033171992) (lf 100065692762246) (lf 100065692762246)) (node (lf 17248559289) (lf 109958277021768) (lf 17248559289) (lf 17248559289)) (node (lf 15101321425) (lf 138004280197194) (lf 15101321425) (lf 15101321425)) (node (lf 3318163) (lf 1044942876024799258) (lf 3318163) (lf 3318163))) (node (node (lf 15101075601) (lf 136349911810076) (lf 15101075601) (lf 15101075601)) (node (lf 48933703852041) (lf 15435874390) (lf 48933703852041) (lf 48933703852041)) (node (lf 1630363545429098538) (lf 107763951239176) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 85770967089180) (lf 936856486444400708) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 2483134469) (lf 5772050443) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577741) (lf 125351037141044) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436448841) (lf 1130493676490096662) (lf 5436448841) (lf 5436448841)) (node (lf 17249018049) (lf 7305586274501646270484) (lf 17249018049) (lf 17249018049))) (node (node (lf 5435957261) (lf 136347495333912) (lf 5435957261) (lf 5435957261)) (node (lf 34638576050203) (lf 102260353433658) (lf 34638576050203) (lf 34638576050203)) (node (lf 15034163400) (lf 16845832368) (lf 15034163400) (lf 15034163400)) (node (lf 3424565) (lf 7231871356900223533078) (lf 3424565) (lf 3424565))) (node (node (lf 87421711769747) (lf 85767544537116) (lf 87421711769747) (lf 87421711769747)) (node (lf 8338874188302428700867) (lf 1117004865827668044) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1035953273856082082) (lf 936825693675814920) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375473) (lf 891813892295540772) (lf 3375473) (lf 3375473))) (node (node (lf 12013854883) (lf 7527136367765052981292) (lf 12013854883) (lf 12013854883)) (node (lf 1044953874766045382) (lf 1035953265735155812) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 3014766) (lf 999903577189629960) (lf 3014766) (lf 3014766)) (node (lf 1026906483658555403) (lf 972885284000301124) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 1237127) (lf 1106006) (lf 1237127) (lf 1237127)) (node (lf 105564995944592) (lf 15435874356) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229322158224) (lf 1130494776270176282) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3260681) (lf 828753600833699860) (lf 3260681) (lf 3260681))) (node (node (lf 14161191059) (lf 918844280247222296) (lf 14161191059) (lf 14161191059)) (node (lf 864795044787617948) (lf 7527172407557188288576) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1126020317460381850) (lf 138001461477438) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3440961) (lf 972878684648833046) (lf 3440961) (lf 3440961))) (node (node (lf 1946329101) (lf 7527136358968959959068) (lf 1946329101) (lf 1946329101)) (node (lf 125907571875973) (lf 1117004865827848268) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003056068993060733092) (lf 96767089754120) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3539321) (lf 855785095410728998) (lf 3539321) (lf 3539321))) (node (node (lf 1026915284114751620) (lf 1026915279752036396) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981896882577490058) (lf 16845766664) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023603) (lf 127557845057544) (lf 2023603) (lf 2023603)) (node (lf 109960223064116) (lf 130857454469230) (lf 109960223064116) (lf 109960223064116)))) (node (node (node (lf 42334217805837) (lf 774704900767711256) (lf 42334217805837) (lf 42334217805837)) (node (lf 169328347856932) (lf 1026920777310175286) (lf 169328347856932) (lf 169328347856932)) (node (lf 12544182333624451366932) (lf 1130511269615927332) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3162391) (lf 909828289731313684) (lf 3162391) (lf 3162391))) (node (node (lf 85771907383428) (lf 123151745450008) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015844192414) (lf 123158187999296) (lf 105015844192414) (lf 105015844192414)) (node (lf 12913153249393756454942) (lf 1130512371275055172) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244363) (lf 8781623039076013375510) (lf 3244363) (lf 3244363))) (node (node (lf 1302683) (lf 85767679016988) (lf 1302683) (lf 1302683)) (node (lf 127007486173379) (lf 1117015860944044116) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870068535266394310) (lf 855774093314916360) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 109960223064088) (lf 101166882308138) (lf 109960223064088) (lf 109960223064088))) (node (node (lf 19864535076) (lf 125355869110316) (lf 19864535076) (lf 19864535076)) (node (lf 114912724033677) (lf 1130493675819008012) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130791) (lf 7674521151578461880332) (lf 16712130791) (lf 16712130791)) (node (lf 12214919222) (lf 1044949476315889738) (lf 12214919222) (lf 12214919222)))))) (node (node (node (node (node (lf 548869) (lf 1026922976333217803) (lf 1071984269562069086) (lf 548869)) (node (lf 58827831877675) (lf 100061195714612) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062963875027697804) (lf 1130507969470382092) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 206716307161176) (lf 8191102043237306908684) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 95118293082253) (lf 918820090991050776) (lf 95118293082253) (lf 95118293082253)) (node (lf 34638307581975) (lf 1026920777310191670) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151126) (lf 1130534359360454692) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3408153) (lf 1071957876316946452) (lf 3408153) (lf 3408153))) (node (node (lf 1237015) (lf 688152) (lf 1237015) (lf 1237015)) (node (lf 2621505) (lf 12885770304) (lf 2621505) (lf 2621505)) (node (lf 123160269373646) (lf 1130534361507938372) (lf 123160269373646) (lf 123160269373646)) (node (lf 3342673) (lf 7305676349792728727578) (lf 3342673) (lf 3342673))) (node (node (lf 12819095707) (lf 85769021194268) (lf 12819095707) (lf 12819095707)) (node (lf 1035941177349128326) (lf 136347495776340) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835916005) (lf 96768163627016) (lf 136904835916005) (lf 136904835916005)) (node (lf 9328820248) (lf 104465954111550) (lf 9328820248) (lf 9328820248)))) (node (node (node (lf 1597579) (lf 1117002667811340360) (lf 1597579) (lf 1597579)) (node (lf 164929764360204) (lf 981894675969933364) (lf 164929764360204) (lf 164929764360204)) (node (lf 14966989007) (lf 1130507970007253012) (lf 14966989007) (lf 14966989007)) (node (lf 2056411) (lf 8191246158425383026700) (lf 2056411) (lf 2056411))) (node (node (lf 1187975) (lf 11543085080) (lf 1187975) (lf 1187975)) (node (lf 9076653869361651925142) (lf 8486367067296275890234) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48933972287513) (lf 138001058709546) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162411) (lf 1044953870738587668) (lf 3162411) (lf 3162411))) (node (node (lf 48929945346057) (lf 774704901304713244) (lf 48929945346057) (lf 48929945346057)) (node (lf 5033730115) (lf 9150593976835685220424) (lf 5033730115) (lf 5033730115)) (node (lf 17248821457) (lf 1103503968992739416) (lf 17248821457) (lf 17248821457)) (node (lf 3424613) (lf 7969741127546529169444) (lf 3424613) (lf 3424613))) (node (node (lf 123158188507280) (lf 94563771777068) (lf 123158188507280) (lf 123158188507280)) (node (lf 119311039013063) (lf 1026940568922259546) (lf 119311039013063) (lf 119311039013063)) (node (lf 130307430383788) (lf 15570698248) (lf 130307430383788) (lf 130307430383788)) (node (lf 837755301926486044) (lf 127556637818950) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 11074117765) (lf 126452897726548) (lf 11074117765) (lf 11074117765)) (node (lf 8707655931444491223180) (lf 119852807929908) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858317001) (lf 1130507970141470742) (lf 114912858317001) (lf 114912858317001)) (node (lf 3260675) (lf 828747003763834900) (lf 3260675) (lf 3260675))) (node (node (lf 1450129) (lf 1008906378532012056) (lf 1450129) (lf 1450129)) (node (lf 9224227824150620029098) (lf 12482936890) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794139) (lf 138001998282822) (lf 1794139) (lf 1794139)) (node (lf 3359035) (lf 792727002972241942) (lf 3359035) (lf 3359035))) (node (node (lf 120409073885339) (lf 85769020932124) (lf 120409073885339) (lf 120409073885339)) (node (lf 55531042054213) (lf 112157300277324) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603336999258325028) (lf 96766955520008) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3539313) (lf 7969849213937586257956) (lf 3539313) (lf 3539313))) (node (node (lf 1351717) (lf 900814489246040108) (lf 1351717) (lf 1351717)) (node (lf 58829979607107) (lf 136354877866086) (lf 58829979607107) (lf 58829979607107)) (node (lf 811091) (lf 127556502716424) (lf 811091) (lf 811091)) (node (lf 819749693805658123) (lf 972886383511928902) (lf 819749693805658123) (lf 819749693805658123)))) (node (node (node (lf 4899151881) (lf 14630871130) (lf 4899151881) (lf 4899151881)) (node (lf 1466419) (lf 864791191127326774) (lf 1466419) (lf 1466419)) (node (lf 5704933443) (lf 1130511268944838682) (lf 5704933443) (lf 5704933443)) (node (lf 3260685) (lf 1044926382947483668) (lf 3260685) (lf 3260685))) (node (node (lf 14161240211) (lf 109958276907032) (lf 14161240211) (lf 14161240211)) (node (lf 96111964126363120197550110) (lf 918839884214009920) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 745501) (lf 138003608961118) (lf 745501) (lf 745501)) (node (lf 3227973) (lf 7453367393773962166294) (lf 3227973) (lf 3227973))) (node (node (lf 10537312397) (lf 7527172387765978988572) (lf 10537312397) (lf 10537312397)) (node (lf 1026932878448541828) (lf 125351037157460) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13208400242012121219142) (lf 972859988789870600) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 100064618266635) (lf 972878685722574886) (lf 100064618266635) (lf 100064618266635))) (node (node (lf 6912532515) (lf 1026915279752052780) (lf 6912532515) (lf 6912532515)) (node (lf 44535388921869) (lf 138002265882632) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 828743704692031500) (lf 1859763) (lf 1859763)) (node (lf 123154362794036) (lf 7969930296323065118788) (lf 123154362794036) (lf 123154362794036))))) (node (node (node (node (lf 77978150488493595035746308) (lf 918839882200645643) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884532267570048622602) (lf 12214255668) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465227) (lf 1130517865075179532) (lf 5436465227) (lf 5436465227)) (node (lf 136905775456473) (lf 7674611223571009454092) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 112711552835717) (lf 1026906483658555416) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107957911) (lf 981884781439172662) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882133) (lf 134702523793446) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195163) (lf 7674728321559367811092) (lf 3195163) (lf 3195163))) (node (node (lf 47832447000599) (lf 126450683002904) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953575601) (lf 112163608428616) (lf 12953575601) (lf 12953575601)) (node (lf 122610177917086) (lf 1103503967784779846) (lf 122610177917086) (lf 122610177917086)) (node (lf 3539285) (lf 8781415875692177211418) (lf 3539285) (lf 3539285))) (node (node (lf 14966841503) (lf 1026906483659030556) (lf 14966841503) (lf 14966841503)) (node (lf 40136939708425) (lf 1117012562409111638) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355080093924) (lf 127554489204744) (lf 136355080093924) (lf 136355080093924)) (node (lf 125351036649483) (lf 114361558761552) (lf 125351036649483) (lf 125351036649483)))) (node (node (node (lf 7158066364012550996100) (lf 112155958018059) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 112155823800372) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 1130514567077117972) (lf 16040714443) (lf 16040714443)) (node (lf 2105589) (lf 6051207677487115059220) (lf 2105589) (lf 2105589))) (node (node (lf 1695883) (lf 5637570584) (lf 1695883) (lf 1695883)) (node (lf 136902151184567) (lf 8265042167208377647162) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769369) (lf 1130514568553513002) (lf 66526963769369) (lf 66526963769369)) (node (lf 3375405) (lf 6125057705276382412822) (lf 3375405) (lf 3375405))) (node (node (lf 1269787) (lf 8412490002516081475612) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 13422641224) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 1130534363252768862) (lf 7181475939) (lf 7181475939)) (node (lf 3424615) (lf 891809494249029668) (lf 3424615) (lf 3424615))) (node (node (lf 2885984291) (lf 819749695819005996) (lf 2885984291) (lf 2885984291)) (node (lf 128107132035269) (lf 14630600794) (lf 128107132035269) (lf 128107132035269)) (node (lf 61030076833839) (lf 111063023042568) (lf 61030076833839) (lf 61030076833839)) (node (lf 85770967351324) (lf 130857454403694) (lf 85770967351324) (lf 85770967351324)))) (node (node (node (lf 13221798021) (lf 688139) (lf 13221798021) (lf 13221798021)) (node (lf 3154468903) (lf 119853881704500) (lf 3154468903) (lf 3154468903)) (node (lf 114912724066449) (lf 1130512368188047382) (lf 114912724066449) (lf 114912724066449)) (node (lf 3449251) (lf 7010501419716539875348) (lf 3449251) (lf 3449251))) (node (node (lf 1543675923) (lf 102261695397912) (lf 1543675923) (lf 1543675923)) (node (lf 9224227823600260169882) (lf 119859250413626) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245066955) (lf 138002669371472) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162431) (lf 936845489583292438) (lf 3162431) (lf 3162431))) (node (node (lf 8043618172539944263818) (lf 819740899725983772) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 97926681079912863791333380) (lf 119860458373196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 125909316706469) (lf 891794094777597960) (lf 125909316706469) (lf 125909316706469)) (node (lf 3252619) (lf 1071984265669754916) (lf 3252619) (lf 3252619))) (node (node (lf 6778363941) (lf 8043699245025388494892) (lf 6778363941) (lf 6778363941)) (node (lf 99740291233317385788735498) (lf 137998641561608) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023669) (lf 127556636950536) (lf 2023669) (lf 2023669)) (node (lf 94563637493771) (lf 972891881070067792) (lf 94563637493771) (lf 94563637493771)))) (node (node (node (lf 352267) (lf 15033171979) (lf 352267) (lf 352267)) (node (lf 3959873587) (lf 109963377180726) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 1130522264061280282) (lf 14698569875) (lf 14698569875)) (node (lf 3244303) (lf 891809493175287828) (lf 3244303) (lf 3244303))) (node (node (lf 46731190542357) (lf 112155958018072) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115691405495) (lf 105560230494272) (lf 106115691405495) (lf 106115691405495)) (node (lf 696397) (lf 1130511271360757822) (lf 696397) (lf 696397)) (node (lf 3260743) (lf 7674755344256643710998) (lf 3260743) (lf 3260743))) (node (node (lf 1302559) (lf 918820091528314908) (lf 1302559) (lf 1302559)) (node (lf 56630687883331) (lf 704596) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108608643239) (lf 96767358222344) (lf 128108608643239) (lf 128108608643239)) (node (lf 85771235328024) (lf 1044943976341749798) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 127005875298467) (lf 981879283881033772) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082885) (lf 134705073340424) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007269) (lf 6124994649384040972300) (lf 2007269) (lf 2007269)) (node (lf 864791188308672523) (lf 7969930297422576746566) (lf 864791188308672523) (lf 864791188308672523))))) (node (node (node (node (lf 1335429) (lf 109960223162440) (lf 1335429) (lf 1335429)) (node (lf 102266125508746) (lf 918839882200645684) (lf 102266125508746) (lf 102266125508746)) (node (lf 5302214727) (lf 1130485979774369812) (lf 5302214727) (lf 5302214727)) (node (lf 141303956185273) (lf 909823891147931660) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7527046280383705464964) (lf 10469212184) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135802102669479) (lf 1008906379203444790) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348761) (lf 1130514568285077542) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326235) (lf 7969885233938512265236) (lf 3326235) (lf 3326235))) (node (node (lf 84023517546408279781031942) (lf 1117012562409111576) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559217) (lf 1117002666804412488) (lf 12953559217) (lf 12953559217)) (node (lf 6510288977) (lf 1130517869235929162) (lf 6510288977) (lf 6510288977)) (node (lf 3211615) (lf 891813891624452122) (lf 3211615) (lf 3211615))) (node (node (lf 12953297041) (lf 125354795368476) (lf 12953297041) (lf 12953297041)) (node (lf 48933703852101) (lf 1035953265466703958) (lf 48933703852101) (lf 48933703852101)) (node (lf 136355080077512) (lf 972870983906312200) (lf 136355080077512) (lf 136355080077512)) (node (lf 1105944) (lf 130854233178222) (lf 1105944) (lf 1105944)))) (node (node (node (lf 2483101701) (lf 13690830855) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 5772050484) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125297862) (lf 1130525562193559572) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941693) (lf 828744804740546580) (lf 1941693) (lf 1941693))) (node (node (lf 927828394321723526) (lf 125351036878872) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 136352328261814) (lf 8265060181606887161914) (lf 136352328261814) (lf 136352328261814)) (node (lf 103972048137830297449857048) (lf 138004279935018) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3522861) (lf 7674584207470803320854) (lf 3522861) (lf 3522861))) (node (node (lf 85232590831888008332066826) (lf 864776894657495068) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235342531) (lf 1026932871938080844) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 101164465094664) (lf 15369789603) (lf 15369789603)) (node (lf 3441003) (lf 127555161325604) (lf 3441003) (lf 3441003))) (node (node (lf 12013838499) (lf 837764094328520748) (lf 12013838499) (lf 12013838499)) (node (lf 972891882211819716) (lf 126458870415456) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1958094) (lf 15570763784) (lf 1958094) (lf 1958094)) (node (lf 85771235803164) (lf 891820490707484740) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 188423) (lf 126452897726550) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 15033172020) (lf 7449468967) (lf 7449468967)) (node (lf 8265082710607389065360) (lf 1130525562327777302) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3178761) (lf 8191093040436098662420) (lf 3178761) (lf 3178761))) (node (node (lf 10134659219) (lf 1026926274868150296) (lf 10134659219) (lf 10134659219)) (node (lf 12953559213) (lf 126456320278586) (lf 12953559213) (lf 12953559213)) (node (lf 1126021967331868874) (lf 16443572400) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3350935) (lf 882806692101259286) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 837755298235498524) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311491) (lf 123158993305676) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307497435301) (lf 999880487445102600) (lf 130307497435301) (lf 130307497435301)) (node (lf 3449251) (lf 936845490657034278) (lf 3449251) (lf 3449251))) (node (node (lf 125905692565637) (lf 94563772039212) (lf 125905692565637) (lf 125905692565637)) (node (lf 8043708269824413548682) (lf 137999715434504) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056439) (lf 972891874627551240) (lf 2056439) (lf 2056439)) (node (lf 1116987274916986924) (lf 127557845844056) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 1400971) (lf 136348770959466) (lf 1400971) (lf 1400971)) (node (lf 12550824099) (lf 100061330178102) (lf 12550824099) (lf 12550824099)) (node (lf 5973385237) (lf 134701986906148) (lf 5973385237) (lf 5973385237)) (node (lf 3178773) (lf 855785094202769428) (lf 3178773) (lf 3178773))) (node (node (lf 83418980732527781374738436) (lf 13690830872) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105565935583414) (lf 8486484164185122619456) (lf 105565935583414) (lf 105565935583414)) (node (lf 53332690034775) (lf 1130522266477199422) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457353) (lf 1044949472826228758) (lf 3457353) (lf 3457353))) (node (node (lf 4228112407) (lf 8486421093999130017820) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768159698950) (lf 14630469716) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805324288167) (lf 747687700647411720) (lf 135805324288167) (lf 135805324288167)) (node (lf 100064618266648) (lf 1044953871946547238) (lf 100064618266648) (lf 100064618266648))) (node (node (lf 126456052375686) (lf 1008900881645305900) (lf 126456052375686) (lf 126456052375686)) (node (lf 112713566560397) (lf 138004682096648) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798679) (lf 7231799293808627335180) (lf 7986798679) (lf 7986798679)) (node (lf 100064618528822) (lf 1044953874094030918) (lf 100064618528822) (lf 100064618528822))))) (node (node (node (node (lf 1335431) (lf 1026930675263766600) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 1116998268757737524) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 134701986775060) (lf 7449731143) (lf 7449731143)) (node (lf 9445854497302812360888) (lf 936849886958714892) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 385041) (lf 918828887084204056) (lf 385041) (lf 385041)) (node (lf 105015642742935) (lf 12214681654) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332425) (lf 138004279902246) (lf 53332287332425) (lf 53332287332425)) (node (lf 3309863) (lf 7969903248337021779988) (lf 3309863) (lf 3309863))) (node (node (lf 100066162565254) (lf 15301640216) (lf 100066162565254) (lf 100066162565254)) (node (lf 17248559281) (lf 1117002666804428872) (lf 17248559281) (lf 17248559281)) (node (lf 17248821471) (lf 1130534361910591562) (lf 17248821471) (lf 17248821471)) (node (lf 3342687) (lf 1044949473094664218) (lf 3342687) (lf 3342687))) (node (node (lf 105563720745104) (lf 819749693805723692) (lf 105563720745104) (lf 105563720745104)) (node (lf 12101460473106039078920) (lf 868438) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1630361895557480490) (lf 108863462883336) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 85771235524636) (lf 972885283463430212) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 4630618117) (lf 9328836692) (lf 4630618117) (lf 4630618117)) (node (lf 103915460010125) (lf 126450682986548) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223437) (lf 1130494776001740822) (lf 6510223437) (lf 6510223437)) (node (lf 17248821441) (lf 7453160227091591118868) (lf 17248821441) (lf 17248821441))) (node (node (lf 5435957257) (lf 426008) (lf 5435957257) (lf 5435957257)) (node (lf 1414164371814629418) (lf 1008908577555513402) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16644833497) (lf 134702926528574) (lf 16644833497) (lf 16644833497)) (node (lf 3473717) (lf 7674593214670058078230) (lf 3473717) (lf 3473717))) (node (node (lf 102815008792731) (lf 85767678754844) (lf 102815008792731) (lf 102815008792731)) (node (lf 1613893) (lf 13690896460) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 127552744161288) (lf 1876069) (lf 1876069)) (node (lf 3408241) (lf 936849888569327652) (lf 3408241) (lf 3408241))) (node (node (lf 15235080355) (lf 864785692092792876) (lf 15235080355) (lf 15235080355)) (node (lf 1044953874766045380) (lf 126459138850916) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 24696963152) (lf 891820483057057800) (lf 24696963152) (lf 24696963152)) (node (lf 1116978478555529244) (lf 999906881764573252) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 1368199) (lf 704523) (lf 1368199) (lf 1368199)) (node (lf 12886352044) (lf 868404) (lf 12886352044) (lf 12886352044)) (node (lf 1008921229187940496) (lf 1130496975293464602) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3326217) (lf 7305658332095684329492) (lf 3326217) (lf 3326217))) (node (node (lf 10403111059) (lf 109956800512024) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 900825484228100160) (lf 1564735) (lf 1564735)) (node (lf 9224371956382669815962) (lf 134703329247300) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3473729) (lf 999900282413105174) (lf 3473729) (lf 3473729))) (node (node (lf 10537361557) (lf 864776895999770652) (lf 10537361557) (lf 10537361557)) (node (lf 125907840311429) (lf 13691076684) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074083391570215076) (lf 101165136265224) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3187075) (lf 882806693175001126) (lf 3187075) (lf 3187075))) (node (node (lf 125355399856260) (lf 1035922479140995116) (lf 125355399856260) (lf 125355399856260)) (node (lf 981897982089117834) (lf 16443179016) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056419) (lf 1071975465952673800) (lf 2056419) (lf 2056419)) (node (lf 9060384820) (lf 7674737355146901635140) (lf 9060384820) (lf 9060384820)))) (node (node (node (lf 80999653353768227677749252) (lf 819740897712504856) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 169328347856916) (lf 100062672355382) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232775721031) (lf 1130512369127571492) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211543) (lf 936849887495585812) (lf 3211543) (lf 3211543))) (node (node (lf 10470203538) (lf 125351037141016) (lf 10470203538) (lf 10470203538)) (node (lf 1581121) (lf 8486529200181396406336) (lf 1581121) (lf 1581121)) (node (lf 12913153249393488019486) (lf 1103496271069052996) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3342667) (lf 1044957169407737878) (lf 3342667) (lf 3342667))) (node (node (lf 1302679) (lf 981870486714220572) (lf 1302679) (lf 1302679)) (node (lf 927851487757353094) (lf 15033172052) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9076870068535266394278) (lf 882795691481792520) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 109955994812427) (lf 936845490925469738) (lf 109955994812427) (lf 109955994812427))) (node (node (lf 162730271342600) (lf 126455380754476) (lf 162730271342600) (lf 162730271342600)) (node (lf 130306155323533) (lf 1130494775330652172) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712130743) (lf 8781325796003048243212) (lf 16712130743) (lf 16712130743)) (node (lf 918836583665713163) (lf 8191327260602071187536) (lf 918836583665713163) (lf 918836583665713163)))))) (node (node (node (node (node (lf 286739) (lf 1035930177937129530) (lf 286739) (lf 286739)) (node (lf 58827831894059) (lf 100061329932340) (lf 58827831894059) (lf 58827831894059)) (node (lf 1062962225558880396) (lf 1130511268005314572) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 25233924214) (lf 7231889365801174908940) (lf 25233924214) (lf 25233924214))) (node (node (lf 112710479126669) (lf 85767544340504) (lf 112710479126669) (lf 112710479126669)) (node (lf 11437512784544503578646) (lf 1035927976699150390) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777753) (lf 1130496976098770982) (lf 1777753) (lf 1777753)) (node (lf 3424537) (lf 7969849205141493235732) (lf 3424537) (lf 3424537))) (node (node (lf 47830433718291) (lf 119852807929880) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953575613) (lf 136352327729216) (lf 12953575613) (lf 12953575613)) (node (lf 123160269373598) (lf 1130514570432561222) (lf 123160269373598) (lf 123160269373598)) (node (lf 3391829) (lf 7453250302382673575962) (lf 3391829) (lf 3391829))) (node (node (lf 14966579355) (lf 1116978477548601372) (lf 14966579355) (lf 14966579355)) (node (lf 1646665) (lf 868436) (lf 1646665) (lf 1646665)) (node (lf 128108608659657) (lf 101166210138120) (lf 128108608659657) (lf 128108608659657)) (node (lf 9060401176) (lf 107764488994884) (lf 9060401176) (lf 9060401176)))) (node (node (node (lf 1335443) (lf 112159246417996) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 1008916274136809524) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730831) (lf 1103489670777962516) (lf 16040730831) (lf 16040730831)) (node (lf 2056379) (lf 8781541968785162420236) (lf 2056379) (lf 2056379))) (node (node (lf 1302673) (lf 100059182432280) (lf 1302673) (lf 1302673)) (node (lf 9076626847213796245654) (lf 7527172404258653405242) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865689) (lf 1130507971483648042) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195179) (lf 8781623037976501747732) (lf 3195179) (lf 3195179))) (node (node (lf 48929945329673) (lf 7527046286976412385308) (lf 48929945329673) (lf 48929945329673)) (node (lf 5033746499) (lf 123158724870216) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564909264) (lf 1130525566756962392) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3457381) (lf 792727003911766052) (lf 3457381) (lf 3457381))) (node (node (lf 123158188490896) (lf 1008900880973856812) (lf 123158188490896) (lf 123158188490896)) (node (lf 128107132035271) (lf 125358956118106) (lf 128107132035271) (lf 128107132035271)) (node (lf 1957999) (lf 104465953177608) (lf 1957999) (lf 1957999)) (node (lf 900805696441352220) (lf 972891880533196880) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 13221601413) (lf 7114227723) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486540) (lf 123151745466420) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573325) (lf 1103489670912180246) (lf 123709085573325) (lf 123709085573325)) (node (lf 3293443) (lf 6125057704176870785044) (lf 3293443) (lf 3293443))) (node (node (lf 1712273) (lf 12214255640) (lf 1712273) (lf 1712273)) (node (lf 9224227824150620029082) (lf 12482953274) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376087579) (lf 134703731834954) (lf 6376087579) (lf 6376087579)) (node (lf 3391803) (lf 7969759134248457289750) (lf 3391803) (lf 3391803))) (node (node (lf 120409073868947) (lf 1116978477548339228) (lf 120409073868947) (lf 120409073868947)) (node (lf 55531042086981) (lf 13690912844) (lf 55531042086981) (lf 55531042086981)) (node (lf 195719848296484) (lf 101165002031112) (lf 195719848296484) (lf 195719848296484)) (node (lf 3359091) (lf 1044943976207532068) (lf 3359091) (lf 3359091))) (node (node (lf 3557072931) (lf 900814490588217388) (lf 3557072931) (lf 3557072931)) (node (lf 99739700883462732043010058) (lf 16643981418) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811059) (lf 936857579513495560) (lf 811059) (lf 811059)) (node (lf 837764092583575563) (lf 999907981276201030) (lf 837764092583575563) (lf 837764092583575563)))) (node (node (node (lf 79791760533807327459983364) (lf 1026943869403299936) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3691421747) (lf 105565330604086) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 1130512368456482842) (lf 6107619411) (lf 6107619411)) (node (lf 3326221) (lf 828755799856988180) (lf 3326221) (lf 3326221))) (node (node (lf 7748434236364146507923) (lf 1117002666804314136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11732417495893935505438) (lf 981890277923520576) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 794709) (lf 16443572408) (lf 794709) (lf 794709)) (node (lf 3162439) (lf 7674728322658879438870) (lf 3162439) (lf 3162439))) (node (node (lf 12684861589) (lf 900805693018800156) (lf 12684861589) (lf 12684861589)) (node (lf 1026932878649892996) (lf 126450683002964) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 13208400242012121219110) (lf 999881586956746760) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 112159246352395) (lf 999900283486847014) (lf 112159246352395) (lf 112159246352395))) (node (node (lf 6912598055) (lf 94565114232876) (lf 6912598055) (lf 6912598055)) (node (lf 42336231399437) (lf 138002668584968) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 7231790286609372577804) (lf 1728691) (lf 1728691)) (node (lf 126452897726516) (lf 1044949475913236548) (lf 126452897726516) (lf 126452897726516))))) (node (node (node (node (lf 1106053) (lf 12886007872) (lf 1106053) (lf 1106053)) (node (lf 90068884532267569981440010) (lf 102260219002932) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 1130525561656688652) (lf 5436465223) (lf 5436465223)) (node (lf 136905775456441) (lf 8191120057635816423436) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 112711552966797) (lf 1035913683047514136) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015777091751) (lf 9150566945342316298294) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106603545) (lf 138001058676774) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244315) (lf 7969876226739257507860) (lf 3244315) (lf 3244315))) (node (node (lf 84022336846697872777953286) (lf 7114244120) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 17248559295) (lf 109956934828104) (lf 17248559295) (lf 17248559295)) (node (lf 1843297) (lf 1130525565549002822) (lf 1843297) (lf 1843297)) (node (lf 3359063) (lf 101166882177050) (lf 3359063) (lf 3359063))) (node (node (lf 12953313437) (lf 1035913683047989276) (lf 12953313437) (lf 12953313437)) (node (lf 48933703852103) (lf 14630469718) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108541542600) (lf 96768432095240) (lf 128108541542600) (lf 128108541542600)) (node (lf 126452897726488) (lf 118759605272664) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 1089541) (lf 1026932871938015243) (lf 1089541) (lf 1089541)) (node (lf 130303739125925) (lf 1008918473160097844) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966972615) (lf 1130517865612050452) (lf 14966972615) (lf 14966972615)) (node (lf 2105581) (lf 6124994653782087483412) (lf 2105581) (lf 2105581))) (node (node (lf 1302663) (lf 5771788312) (lf 1302663) (lf 1302663)) (node (lf 12886417590) (lf 8486403096093294919738) (lf 12886417590) (lf 12886417590)) (node (lf 66526426767385) (lf 1130517867088445482) (lf 66526426767385) (lf 66526426767385)) (node (lf 3391789) (lf 792723704437309462) (lf 3391789) (lf 3391789))) (node (node (lf 50029725442067) (lf 9150359765465805717532) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235326147) (lf 136352864600136) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 138004683096174) (lf 7181492323) (lf 7181492323)) (node (lf 3457383) (lf 909823892758544420) (lf 3457383) (lf 3457383))) (node (node (lf 2886000675) (lf 8043600165833586163756) (lf 2886000675) (lf 2886000675)) (node (lf 128107668906181) (lf 136354072559706) (lf 128107668906181) (lf 128107668906181)) (node (lf 13503516619794991923246) (lf 114361557975048) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 85767544340491) (lf 891817192172601406) (lf 85767544340491) (lf 85767544340491)))) (node (node (node (lf 882795696851353733) (lf 119855827861590) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 4228243499) (lf 1117012562409111604) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556881) (lf 1130514567211335702) (lf 123709085556881) (lf 123709085556881)) (node (lf 3482023) (lf 7305649324896429572116) (lf 3482023) (lf 3482023))) (node (node (lf 1812111379) (lf 12482723864) (lf 1812111379) (lf 1812111379)) (node (lf 12953559227) (lf 123157785346106) (lf 12953559227) (lf 12953559227)) (node (lf 122610245066907) (lf 134704671359064) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244351) (lf 972874286602321942) (lf 3244351) (lf 3244351))) (node (node (lf 8043618171440365453450) (lf 819740899860201500) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 97926681115943860034904068) (lf 8412724216084984234060) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 130307766132933) (lf 909808493555515400) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375481) (lf 828755801064947750) (lf 3375481) (lf 3375481))) (node (node (lf 6778429477) (lf 8265060173910305767468) (lf 6778429477) (lf 6778429477)) (node (lf 113813212455107) (lf 134700240912392) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007267) (lf 936859778536783880) (lf 2007267) (lf 2007267)) (node (lf 94567328809004) (lf 999913478834339920) (lf 94567328809004) (lf 94567328809004)))) (node (node (node (lf 614411) (lf 15301640203) (lf 614411) (lf 614411)) (node (lf 12550856883) (lf 918834385179476022) (lf 12550856883) (lf 12550856883)) (node (lf 119860928987282) (lf 1130525562596212762) (lf 119860928987282) (lf 119860928987282)) (node (lf 3260687) (lf 936845489449074708) (lf 3260687) (lf 3260687))) (node (node (lf 46732801155093) (lf 1008918473160097816) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115691405471) (lf 12885590080) (lf 106115691405471) (lf 106115691405471)) (node (lf 696349) (lf 1130512370872401982) (lf 696349) (lf 696349)) (node (lf 3293511) (lf 7969903249436533407766) (lf 3293511) (lf 3293511))) (node (node (lf 2080595991) (lf 8043699236229295472668) (lf 2080595991) (lf 2080595991)) (node (lf 98530627489893313900199942) (lf 1008926169741606996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777095) (lf 101165404733448) (lf 131407277777095) (lf 131407277777095)) (node (lf 94560952975371) (lf 7969930279830390702118) (lf 94560952975371) (lf 94560952975371))) (node (node (lf 100066766635142) (lf 9150566939844758159404) (lf 100066766635142) (lf 100066766635142)) (node (lf 130306155323595) (lf 138003608223752) (lf 130306155323595) (lf 130306155323595)) (node (lf 8121147495) (lf 6272568601973985820684) (lf 8121147495) (lf 8121147495)) (node (lf 900819990092513334) (lf 8191291226307494019142) (lf 900819990092513334) (lf 900819990092513334))))) (node (node (node (node (lf 1597573) (lf 109956800512011) (lf 1597573) (lf 1597573)) (node (lf 837764100167843978) (lf 105558753935412) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6375989323) (lf 1103473178103300116) (lf 6375989323) (lf 6375989323)) (node (lf 141303956054201) (lf 972874285931233292) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7527046286980976582794) (lf 94561490010136) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 135802102669463) (lf 123157516910646) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882121) (lf 1130517866820010022) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162407) (lf 8191246162823429537812) (lf 3162407) (lf 3162407))) (node (node (lf 819742003734659206) (lf 14630469656) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953526449) (lf 13422461000) (lf 12953526449) (lf 12953526449)) (node (lf 123710025179345) (lf 1130522267282505802) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244383) (lf 936849887898239002) (lf 3244383) (lf 3244383))) (node (node (lf 15100780689) (lf 126454307012636) (lf 15100780689) (lf 15100780689)) (node (lf 44535120437257) (lf 125351439925334) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076604459) (lf 127554757672968) (lf 61030076604459) (lf 61030076604459)) (node (lf 774704906874748956) (lf 936853187909517374) (lf 774704906874748956) (lf 774704906874748956)))) (node (node (node (lf 4630585349) (lf 13690830859) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577765) (lf 119852807913524) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 1130534358286712852) (lf 1712209) (lf 1712209)) (node (lf 1153058959936815292) (lf 7010438369321756573716) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1187857) (lf 126450682724376) (lf 1187857) (lf 1187857)) (node (lf 16644571321) (lf 918836585679126586) (lf 16644571321) (lf 16644571321)) (node (lf 136904298930377) (lf 1130534359763107882) (lf 136904298930377) (lf 136904298930377)) (node (lf 3375413) (lf 792724803948953622) (lf 3375413) (lf 3375413))) (node (node (lf 85232590957989897477251082) (lf 900805692213329948) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161633475) (lf 1035940071327039564) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 882782497342062600) (lf 15504007363) (lf 15504007363)) (node (lf 3285391) (lf 855785095276511268) (lf 3285391) (lf 3285391))) (node (node (lf 15235063971) (lf 8264979109117012951084) (lf 15235063971) (lf 15235063971)) (node (lf 1044949476249747652) (lf 15033253984) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040902862) (lf 130854232637448) (lf 16040902862) (lf 16040902862)) (node (lf 981870490002604060) (lf 909834889216999492) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 319495) (lf 126450683002891) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 1117018059967332404) (lf 7449600047) (lf 7449600047)) (node (lf 941365585509941392) (lf 1130534358420930582) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3211529) (lf 1044925283435839508) (lf 3211529) (lf 3211529))) (node (node (lf 10403094675) (lf 105560230330392) (lf 10403094675) (lf 10403094675)) (node (lf 12953559197) (lf 12483117114) (lf 12953559197) (lf 12953559197)) (node (lf 1126021967331868826) (lf 134706147754094) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3375425) (lf 891813891356016662) (lf 3375425) (lf 3375425))) (node (node (lf 1946378261) (lf 837755298369716252) (lf 1946378261) (lf 1946378261)) (node (lf 125907840344261) (lf 125358016593996) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041039229124) (lf 127553281097736) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3473785) (lf 972874287676063782) (lf 3473785) (lf 3473785))) (node (node (lf 94569074278532) (lf 981879282807242796) (lf 94569074278532) (lf 94569074278532)) (node (lf 927853687049044106) (lf 138000118136840) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023651) (lf 127557308121096) (lf 2023651) (lf 2023651)) (node (lf 11543863340) (lf 1071975470918910040) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 1663115) (lf 868363) (lf 1663115) (lf 1663115)) (node (lf 12550824083) (lf 981884780365381686) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 138000521789476) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195157) (lf 882806691967041556) (lf 3195157) (lf 3195157))) (node (node (lf 83418980840614172431630340) (lf 5772050456) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105565935583390) (lf 981890278997311552) (lf 105565935583390) (lf 105565935583390)) (node (lf 53332690001951) (lf 1130525565012131902) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162443) (lf 8191327228716233981974) (lf 3162443) (lf 3162443))) (node (node (lf 6375596055) (lf 918820093004709916) (lf 6375596055) (lf 6375596055)) (node (lf 127007083520195) (lf 1026943867054456916) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108608413863) (lf 96768029392904) (lf 128108608413863) (lf 128108608413863)) (node (lf 102263641554968) (lf 1044957170481479718) (lf 102263641554968) (lf 102263641554968))) (node (node (lf 1035927981061849222) (lf 123156845821996) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886871693) (lf 1130485979237498892) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986798647) (lf 7305586270103599759372) (lf 7986798647) (lf 7986798647)) (node (lf 1008906381149601846) (lf 8781623065464292442182) (lf 1008906381149601846) (lf 1008906381149601846))))) (node (node (node (node (lf 1597575) (lf 1026930672914726923) (lf 1597575) (lf 1597575)) (node (lf 164929764409380) (lf 12885426228) (lf 164929764409380) (lf 164929764409380)) (node (lf 7449862223) (lf 138000521658388) (lf 7449862223) (lf 7449862223)) (node (lf 9445854497302812229816) (lf 127555697999884) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 647185) (lf 94563637493784) (lf 647185) (lf 647185)) (node (lf 135802505322647) (lf 7379562422871689527354) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769429) (lf 1130534359494672422) (lf 66526963769429) (lf 66526963769429)) (node (lf 3408169) (lf 7969930269934786052116) (lf 3408169) (lf 3408169))) (node (node (lf 819742003734659206) (lf 15435874328) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9445602264933595545776) (lf 13422477384) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141302345441489) (lf 1130525566220091472) (lf 141302345441489) (lf 141302345441489)) (node (lf 3514795) (lf 828753601907441700) (lf 3514795) (lf 3514795))) (node (node (lf 123155906789520) (lf 864785690750517292) (lf 123155906789520) (lf 123155906789520)) (node (lf 114912455614661) (lf 8412724223781565628506) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676941) (lf 111062486171656) (lf 15906676941) (lf 15906676941)) (node (lf 819740903148535836) (lf 127556503601220) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 2483200005) (lf 123154362794068) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 7114227764) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223433) (lf 1130496975025029142) (lf 6510223433) (lf 6510223433)) (node (lf 141303889002688) (lf 7674521155976508391444) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1187981) (lf 100061195714584) (lf 1187981) (lf 1187981)) (node (lf 1414164371814629402) (lf 1026922976333430842) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16644776136) (lf 138001461411902) (lf 16644776136) (lf 16644776136)) (node (lf 3506485) (lf 7969741119849947774998) (lf 3506485) (lf 3506485))) (node (node (lf 120407194837147) (lf 981870486713958428) (lf 120407194837147) (lf 120407194837147)) (node (lf 55531042021443) (lf 1008918473160179788) (lf 55531042021443) (lf 55531042021443)) (node (lf 55531981545509) (lf 675621309442588680) (lf 55531981545509) (lf 55531981545509)) (node (lf 3441009) (lf 972878685588357156) (lf 3441009) (lf 3441009))) (node (node (lf 12013887651) (lf 8043645201829859950636) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 15301689444) (lf 1663051) (lf 1663051)) (node (lf 3014736) (lf 909834881834975240) (lf 3014736) (lf 3014736)) (node (lf 10469212171) (lf 127556503666756) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1630343) (lf 119856096428122) (lf 1630343) (lf 1630343)) (node (lf 11879678096) (lf 16643981364) (lf 11879678096) (lf 11879678096)) (node (lf 1728595) (lf 138000521707546) (lf 1728595) (lf 1728595)) (node (lf 3178765) (lf 7674593213570546450452) (lf 3178765) (lf 3178765))) (node (node (lf 12013723795) (lf 109956934729752) (lf 12013723795) (lf 12013723795)) (node (lf 35738356244535) (lf 109964048269376) (lf 35738356244535) (lf 35738356244535)) (node (lf 794715) (lf 134703463465030) (lf 794715) (lf 794715)) (node (lf 3522881) (lf 127555698081814) (lf 3522881) (lf 3522881))) (node (node (lf 10537361549) (lf 8043645193033766928412) (lf 10537361549) (lf 10537361549)) (node (lf 1026932878649893058) (lf 136353133035596) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9003074085041038983332) (lf 855766396733407240) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3219847) (lf 891813892429758502) (lf 3219847) (lf 3219847))) (node (node (lf 1026915284114751620) (lf 94565114216492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 16845832200) (lf 1679437) (lf 1679437)) (node (lf 2056403) (lf 127558247759880) (lf 2056403) (lf 2056403)) (node (lf 5637570571) (lf 7969885260326791331908) (lf 5637570571) (lf 5637570571)))) (node (node (node (lf 81000833945388945089052676) (lf 837755296490422296) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1387137825643986964) (lf 12214501430) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232775720983) (lf 1130514568150859812) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227927) (lf 972878684514615316) (lf 3227927) (lf 3227927))) (node (node (lf 10000416900) (lf 126450682986520) (lf 10000416900) (lf 10000416900)) (node (lf 21475369022) (lf 125357211287616) (lf 21475369022) (lf 21475369022)) (node (lf 12913148743045081579550) (lf 1130522266879852612) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178833) (lf 792723704705744922) (lf 3178833) (lf 3178833))) (node (node (lf 1564831) (lf 1008892084881096732) (lf 1564831) (lf 1564831)) (node (lf 8486430125394151096454) (lf 1117018059967332436) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076843046387410583718) (lf 936838887815544840) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 112155286503435) (lf 972874287944499242) (lf 112155286503435) (lf 112155286503435))) (node (node (lf 19864535048) (lf 11543593004) (lf 19864535048) (lf 19864535048)) (node (lf 130305886822541) (lf 1130496974353940492) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781943) (lf 6272586616372495335436) (lf 16577781943) (lf 16577781943)) (node (lf 918836587893719098) (lf 1044953874765119568) (lf 918836587893719098) (lf 918836587893719098)))))) (node (node (node (node (node (lf 548883) (lf 102263910383674) (lf 548883) (lf 548883)) (node (lf 90067113590792198824411146) (lf 981884780365135924) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062963875027648652) (lf 1130512367516958732) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 206716307161176) (lf 7305676342096147333132) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 95118293049477) (lf 85767678558232) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015777091763) (lf 100062672371766) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287348821) (lf 134701986922534) (lf 53332287348821) (lf 53332287348821)) (node (lf 3490073) (lf 7305793440084505690132) (lf 3490073) (lf 3490073))) (node (node (lf 30238650343447) (lf 123151745466392) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115691389105) (lf 918844280784126024) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008928926708908190) (lf 1130517868967493702) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473749) (lf 7674611231267590848538) (lf 3473749) (lf 3473749))) (node (node (lf 12819095703) (lf 10469670940) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453701) (lf 16643981396) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835915977) (lf 972868784883023880) (lf 136904835915977) (lf 136904835915977)) (node (lf 123154362794008) (lf 108864000622662) (lf 123154362794008) (lf 123154362794008)))) (node (node (node (lf 1597587) (lf 112155823800331) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 1026930672914726964) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 1103490770289606676) (lf 13893198023) (lf 13893198023)) (node (lf 2056429) (lf 8781650055176219508748) (lf 2056429) (lf 2056429))) (node (node (lf 1695889) (lf 102258474123288) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651826838) (lf 900822185693216826) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769417) (lf 1130511270018580522) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244331) (lf 1044957169273520148) (lf 3244331) (lf 3244331))) (node (node (lf 1261056275853262868) (lf 774704903452196892) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 13356277955) (lf 125357748158536) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 134705745428568) (lf 1859683) (lf 1859683)) (node (lf 3539301) (lf 101166882258980) (lf 3539301) (lf 3539301))) (node (node (lf 1335331) (lf 1116987273641361452) (lf 1335331) (lf 1335331)) (node (lf 128107668906183) (lf 126458467762266) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449960551) (lf 107764488110088) (lf 7449960551) (lf 7449960551)) (node (lf 918820094950866972) (lf 127557308907600) (lf 918820094950866972) (lf 918820094950866972)))) (node (node (node (lf 11074183301) (lf 136348502523988) (lf 11074183301) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 126450683002932) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573321) (lf 1130511268676403222) (lf 123709085573321) (lf 123709085573321)) (node (lf 3318163) (lf 792723704303091732) (lf 3318163) (lf 3318163))) (node (node (lf 14027202705) (lf 102260219002904) (lf 14027202705) (lf 14027202705)) (node (lf 9224227824150619963546) (lf 8486484160886587736122) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6107521051) (lf 138002266718282) (lf 6107521051) (lf 6107521051)) (node (lf 3440955) (lf 101166882144278) (lf 3440955) (lf 3440955))) (node (node (lf 6862900449933387776138) (lf 10469408796) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55531042021381) (lf 8265123241897275113548) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108474425541) (lf 855765297221763080) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391859) (lf 1044949473765752868) (lf 3391859) (lf 3391859))) (node (node (lf 6778298403) (lf 109962706092076) (lf 6778298403) (lf 6778298403)) (node (lf 99740291179273090748661770) (lf 137998104625160) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 679987) (lf 972886377069330440) (lf 679987) (lf 679987)) (node (lf 900814492534374444) (lf 127556637884486) (lf 900814492534374444) (lf 900814492534374444)))) (node (node (node (lf 106507) (lf 1035951068658057312) (lf 106507) (lf 106507)) (node (lf 3959857203) (lf 900819986669961270) (lf 3959857203) (lf 3959857203)) (node (lf 5839151123) (lf 1130514567479771162) (lf 5839151123) (lf 5839151123)) (node (lf 3162383) (lf 7969759133148945661972) (lf 3162383) (lf 3162383))) (node (node (lf 1220629) (lf 13422362648) (lf 1220629) (lf 1220629)) (node (lf 11732417495893667069982) (lf 1026926274868314176) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 794701) (lf 16846225592) (lf 794701) (lf 794701)) (node (lf 3211591) (lf 7969876227838769135638) (lf 3211591) (lf 3211591))) (node (node (lf 12684861581) (lf 8043681221830785957916) (lf 12684861581) (lf 12684861581)) (node (lf 1630279) (lf 7114244180) (lf 1630279) (lf 1630279)) (node (lf 13208400238163494748198) (lf 127553415331848) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 85770966892568) (lf 127555698212902) (lf 85770966892568) (lf 85770966892568))) (node (node (lf 6912663591) (lf 11543429164) (lf 6912663591) (lf 6912663591)) (node (lf 44535388872717) (lf 134704670638088) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224480056518695862450) (lf 7453151215494289850380) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 136348502523956) (lf 1044953873959813188) (lf 136348502523956) (lf 136348502523956))))) (node (node (node (node (lf 1138821) (lf 12885426187) (lf 1138821) (lf 1138821)) (node (lf 102815948431523) (lf 1116994970222805044) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376005711) (lf 1130534357749841932) (lf 6376005711) (lf 6376005711)) (node (lf 136905775325369) (lf 101166882062348) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6346382602072256233604) (lf 85769020735512) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015777091735) (lf 119858981978166) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348809) (lf 1130507971215212582) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277083) (lf 8191237155624174780436) (lf 3277083) (lf 3277083))) (node (node (lf 84023517438318590189256710) (lf 136347495612440) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115557171377) (lf 1008916274136907848) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510338129) (lf 134705745281094) (lf 6510338129) (lf 6510338129)) (node (lf 3178841) (lf 936845489851727898) (lf 3178841) (lf 3178841))) (node (node (lf 15100797085) (lf 119857237147676) (lf 15100797085) (lf 15100797085)) (node (lf 44535120453641) (lf 1117015860944044118) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117020816129425608) (lf 101166478606344) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 7113736203) (lf 122058140155998) (lf 7113736203) (lf 7113736203)))) (node (node (node (lf 872488965) (lf 112157300195339) (lf 872488965) (lf 872488965)) (node (lf 130303739125901) (lf 1117004865827602484) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714439) (lf 1103500665894404116) (lf 16040714439) (lf 16040714439)) (node (lf 2007277) (lf 6272568606372032331796) (lf 2007277) (lf 2007277))) (node (node (lf 1695879) (lf 119852807651352) (lf 1695879) (lf 1695879)) (node (lf 136352328261814) (lf 109963645616186) (lf 136352328261814) (lf 136352328261814)) (node (lf 103971162662587912732344344) (lf 1130522265135022122) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3440941) (lf 828752501456273430) (lf 3440941) (lf 3440941))) (node (node (lf 50031738724379) (lf 94568469331996) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 981896874993287244) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 666609712007053320) (lf 15504023779) (lf 15504023779)) (node (lf 3359083) (lf 936845490522816548) (lf 3359083) (lf 3359083))) (node (node (lf 11208532131) (lf 8412535047308448284716) (lf 11208532131) (lf 11208532131)) (node (lf 128107668971721) (lf 9150612004428334268512) (lf 128107668971721) (lf 128107668971721)) (node (lf 1958118) (lf 118759604551688) (lf 1958118) (lf 1958118)) (node (lf 85771235786780) (lf 972881985465417790) (lf 85771235786780) (lf 85771235786780)))) (node (node (node (lf 1105927) (lf 123154362794070) (lf 1105927) (lf 1105927)) (node (lf 7449468971) (lf 14630469684) (lf 7449468971) (lf 7449468971)) (node (lf 123709085524113) (lf 1130517865746268182) (lf 123709085524113) (lf 123709085524113)) (node (lf 3514795) (lf 7674584206371291693076) (lf 3514795) (lf 3514795))) (node (node (lf 1812127763) (lf 918839882200645656) (lf 1812127763) (lf 1812127763)) (node (lf 12685107373) (lf 125356808634426) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 134705074012254) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277119) (lf 999895884366594070) (lf 3277119) (lf 3277119))) (node (node (lf 8043618172539877081226) (lf 100066027552796) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 112713432342723) (lf 1008918473831350348) (lf 112713432342723) (lf 112713432342723)) (node (lf 130307766132901) (lf 936830091722391560) (lf 130307766132901) (lf 130307766132901)) (node (lf 3408249) (lf 101166882275366) (lf 3408249) (lf 3408249))) (node (node (lf 55528894341157) (lf 9150503889449974857772) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416455883) (lf 137998775795720) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007251) (lf 972888576092618760) (lf 2007251) (lf 2007251)) (node (lf 981879282806915083) (lf 127557308973136) (lf 981879282806915083) (lf 981879282806915083)))) (node (node (node (lf 1155211) (lf 15436144742) (lf 1155211) (lf 1155211)) (node (lf 12282388643) (lf 8265060179407863906358) (lf 12282388643) (lf 12282388643)) (node (lf 5704933445) (lf 1130534358689366042) (lf 5704933445) (lf 5704933445)) (node (lf 3293455) (lf 972874286468104212) (lf 3293455) (lf 3293455))) (node (node (lf 46732801187861) (lf 1026932871938015256) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911309471) (lf 1035933474257289280) (lf 105015911309471) (lf 105015911309471)) (node (lf 630813) (lf 1130514569895690302) (lf 630813) (lf 630813)) (node (lf 3342663) (lf 7969930271034297679894) (lf 3342663) (lf 3342663))) (node (node (lf 4228112411) (lf 8265060165114212745244) (lf 4228112411) (lf 4228112411)) (node (lf 98531217785703672605851654) (lf 1026940568519524436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777063) (lf 972862187813158920) (lf 131407277777063) (lf 131407277777063)) (node (lf 9060122648) (lf 1044949473899970598) (lf 9060122648) (lf 9060122648))) (node (node (lf 126455045701766) (lf 119858310889516) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912724082829) (lf 16443572232) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147479) (lf 792716007184711692) (lf 8121147479) (lf 8121147479)) (node (lf 100064618512438) (lf 1044949476047454278) (lf 100064618512438) (lf 100064618512438))))) (node (node (node (node (lf 1138823) (lf 109960223178824) (lf 1138823) (lf 1138823)) (node (lf 102266058326154) (lf 1026926274868150324) (lf 102266058326154) (lf 102266058326154)) (node (lf 7449731147) (lf 1130494775867523092) (lf 7449731147) (lf 7449731147)) (node (lf 136904835801273) (lf 127555161128972) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7527046286980775231620) (lf 864785690750451736) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015642841255) (lf 125356540198966) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106505241) (lf 1130522264866586662) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211559) (lf 1044943975133790228) (lf 3211559) (lf 3211559))) (node (node (lf 86871553228934) (lf 1117015860944044056) (lf 86871553228934) (lf 86871553228934)) (node (lf 141300197695665) (lf 1008916274136924232) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101321433) (lf 1130525565817438282) (lf 15101321433) (lf 15101321433)) (node (lf 3277151) (lf 127555698114586) (lf 3277151) (lf 3277151))) (node (node (lf 15101075613) (lf 10469851164) (lf 15101075613) (lf 15101075613)) (node (lf 48933166948361) (lf 15301640278) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630363545429098570) (lf 12349472776) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 774704900767711243) (lf 891820490170613828) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 1409392645) (lf 9060401236) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511117) (lf 123151745450036) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750395977) (lf 1130488178931875862) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249018081) (lf 7231799298206673846292) (lf 17249018081) (lf 17249018081))) (node (node (lf 1140957193) (lf 7113965592) (lf 1140957193) (lf 1140957193)) (node (lf 1531963) (lf 112162668904506) (lf 1531963) (lf 1531963)) (node (lf 136354476007624) (lf 16443179184) (lf 136354476007624) (lf 136354476007624)) (node (lf 3391797) (lf 828753600967917590) (lf 3391797) (lf 3391797))) (node (node (lf 85232590957989897410068490) (lf 918820090991247388) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235375299) (lf 112157300260940) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 909804095508938760) (lf 15504007331) (lf 15504007331)) (node (lf 3309935) (lf 882806693040783396) (lf 3309935) (lf 3309935))) (node (node (lf 11476983971) (lf 102266124582956) (lf 11476983971) (lf 11476983971)) (node (lf 1044953874296258756) (lf 136354475212896) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040902862) (lf 972881979022753800) (lf 16040902862) (lf 16040902862)) (node (lf 1026906486007955484) (lf 936856486981271620) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 581639) (lf 136348502523990) (lf 581639) (lf 581639)) (node (lf 106114751766673) (lf 15301640244) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322190992) (lf 1130493676758532122) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3227913) (lf 792724803814735892) (lf 3227913) (lf 3227913))) (node (node (lf 12013707411) (lf 12885426200) (lf 12013707411) (lf 12013707411)) (node (lf 12684992669) (lf 136351925076026) (lf 12684992669) (lf 12684992669)) (node (lf 1126021967331803290) (lf 138004682637422) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3408193) (lf 936849887629803542) (lf 3408193) (lf 3408193))) (node (node (lf 1946378253) (lf 102265050841116) (lf 1946378253) (lf 1946378253)) (node (lf 112713432342661) (lf 126457528238156) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074085041039229092) (lf 747680004065902600) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3506553) (lf 127555161341990) (lf 3506553) (lf 3506553))) (node (node (lf 125355869642914) (lf 1008900880974118956) (lf 125355869642914) (lf 125355869642914)) (node (lf 981897982156300426) (lf 16443113480) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023635) (lf 999917870841004040) (lf 2023635) (lf 2023635)) (node (lf 100064618266676) (lf 127558248497246) (lf 100064618266676) (lf 100064618266676)))) (node (node (node (lf 1155085) (lf 16643981323) (lf 1155085) (lf 1155085)) (node (lf 837769598262853778) (lf 1008906378532257846) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5704818709) (lf 138001058660388) (lf 5704818709) (lf 5704818709)) (node (lf 3227925) (lf 891813891221798932) (lf 3227925) (lf 3227925))) (node (node (lf 85771907383428) (lf 119852807913496) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565935550622) (lf 119859653066816) (lf 105565935550622) (lf 105565935550622)) (node (lf 105784551419033653416149022) (lf 1130534361105285182) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195211) (lf 1044953870872805398) (lf 3195211) (lf 3195211))) (node (node (lf 6375858207) (lf 112160655638556) (lf 6375858207) (lf 6375858207)) (node (lf 127007486189767) (lf 123152416637012) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143297191) (lf 101166075904008) (lf 131407143297191) (lf 131407143297191)) (node (lf 102258473893899) (lf 1071984265803972646) (lf 102258473893899) (lf 102258473893899))) (node (node (lf 2617548809) (lf 9150611975841031946284) (lf 2617548809) (lf 2617548809)) (node (lf 130306155323589) (lf 1130488178260787212) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986667575) (lf 7453160222693544607756) (lf 7986667575) (lf 7986667575)) (node (lf 1035927978913873974) (lf 1044957172628963398) (lf 1035927978913873974) (lf 1035927978913873974))))) (node (node (node (node (lf 1204363) (lf 1035937874518523976) (lf 1204363) (lf 1204363)) (node (lf 164929764409356) (lf 918844280247222324) (lf 164929764409356) (lf 164929764409356)) (node (lf 14027448523) (lf 134702523645972) (lf 14027448523) (lf 14027448523)) (node (lf 9187586568371679461560) (lf 7305793435686459179020) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 81605370723245044590002182) (lf 94563771711512) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7010591510958326464662) (lf 7527136375461634375738) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332377) (lf 134701986955306) (lf 53332287332377) (lf 53332287332377)) (node (lf 3424553) (lf 1044949472692011028) (lf 3424553) (lf 3424553))) (node (node (lf 13745439023113) (lf 868376) (lf 13745439023113) (lf 13745439023113)) (node (lf 1597507) (lf 119860189937736) (lf 1597507) (lf 1597507)) (node (lf 15101272273) (lf 138004280246352) (lf 15101272273) (lf 15101272273)) (node (lf 3375461) (lf 7305658340891777351716) (lf 3375461) (lf 3375461))) (node (node (lf 123158188507292) (lf 900814488306352172) (lf 123158188507292) (lf 123158188507292)) (node (lf 119310502125765) (lf 9150593986731289870426) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676909) (lf 114361021104136) (lf 15906676909) (lf 15906676909)) (node (lf 819740903416971292) (lf 936857585956028486) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 4630683653) (lf 125353386082388) (lf 4630683653) (lf 4630683653)) (node (lf 6936768500368374268044) (lf 136347495596084) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436416017) (lf 134701986791446) (lf 5436416017) (lf 5436416017)) (node (lf 3195139) (lf 1044917586854330388) (lf 3195139) (lf 3195139))) (node (node (lf 11879456909) (lf 100061329932312) (lf 11879456909) (lf 11879456909)) (node (lf 1414162721943142426) (lf 1035930175722389562) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136354476007624) (lf 134703329181764) (lf 136354476007624) (lf 136354476007624)) (node (lf 3522869) (lf 8191102048734865047574) (lf 3522869) (lf 3522869))) (node (node (lf 102814874558611) (lf 1026906483658752028) (lf 102814874558611) (lf 102814874558611)) (node (lf 46734412161093) (lf 1026932871938097228) (lf 46734412161093) (lf 46734412161093)) (node (lf 195719848542276) (lf 738671705165299720) (lf 195719848542276) (lf 195719848542276)) (node (lf 3457393) (lf 127555698196516) (lf 3457393) (lf 3457393))) (node (node (lf 15235113123) (lf 8412580083304722071596) (lf 15235113123) (lf 15235113123)) (node (lf 50032947060803) (lf 136354743648356) (lf 50032947060803) (lf 50032947060803)) (node (lf 974947) (lf 936856480001851400) (lf 974947) (lf 974947)) (node (lf 10470121500) (lf 909835988728627270) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1677795333) (lf 14630838362) (lf 1677795333) (lf 1677795333)) (node (lf 105564995944592) (lf 102266795671606) (lf 105564995944592) (lf 105564995944592)) (node (lf 5839167571) (lf 138001058578458) (lf 5839167571) (lf 5839167571)) (node (lf 3195149) (lf 7969741118750436147220) (lf 3195149) (lf 3195149))) (node (node (lf 14161207443) (lf 1008916274136809496) (lf 14161207443) (lf 14161207443)) (node (lf 34638576148527) (lf 918839882737614912) (lf 34638576148527) (lf 34638576148527)) (node (lf 745557) (lf 138002266783818) (lf 745557) (lf 745557)) (node (lf 3547567) (lf 7305766419586253045782) (lf 3547567) (lf 3547567))) (node (node (lf 12684861595) (lf 8486367050803601473564) (lf 12684861595) (lf 12684861595)) (node (lf 918844288368394372) (lf 119852807929940) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 882787994900283400) (lf 1892455) (lf 1892455)) (node (lf 3416479) (lf 909828290939273254) (lf 3416479) (lf 3416479))) (node (node (lf 125355869642884) (lf 1116987273641623596) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388921925) (lf 134703462531080) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056371) (lf 130857453862920) (lf 2056371) (lf 2056371)) (node (lf 9328820276) (lf 1044943978355015748) (lf 9328820276) (lf 9328820276)))) (node (node (node (lf 81000834017446539126980612) (lf 864776894657298456) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 169328347742228) (lf 981884780365398070) (lf 169328347742228) (lf 169328347742228)) (node (lf 48934106488855) (lf 1130517866685792292) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277079) (lf 999900282278887444) (lf 3277079) (lf 3277079))) (node (node (lf 85771907383428) (lf 7114227736) (lf 85771907383428) (lf 85771907383428)) (node (lf 21475369022) (lf 1035933474525855808) (lf 21475369022) (lf 21475369022)) (node (lf 123710025195727) (lf 1130525565414785092) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211601) (lf 828753601236353050) (lf 3211601) (lf 3211601))) (node (node (lf 1826975) (lf 1026906483659014172) (lf 1826975) (lf 1826975)) (node (lf 1035937878814244998) (lf 15301640276) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870068535266164902) (lf 972867685371379720) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9060384792) (lf 127555161374762) (lf 9060384792) (lf 9060384792))) (node (node (lf 19864518664) (lf 136350985551916) (lf 19864518664) (lf 19864518664)) (node (lf 1062963875027697860) (lf 134701986709516) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 136356019617974) (lf 792718206208000012) (lf 136356019617974) (lf 136356019617974)) (node (lf 102260219002891) (lf 1044957173300052048) (lf 102260219002891) (lf 102260219002891)))))))
set_option maxRecDepth 524288 in
private def p28699 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4526173914785f60982837c41d20dd45163118a8ea2870bec8a0c21904b144163118415083231348248c4aa10b32f41418c4098eb02d405b8bf7062a4412346d09d0d191b46005809f210a18fa366c62518ea4234650466f835a0b9c36686d10e961c6434c866f03d2027c2af841d0b6a41ba891c1b12245046602c8118a27f01640c48116941b03ac0748a0ca26f016406991368dc71d2c371513d8362091289dc2b905d144e602c913782f6045a89ac6d30ddd44ce1838260a26301bc3128227042506960b181a4a25f0c5464446918da21c64348512da0ba43ca895d0bb013d44a6021822b03620752843c2b9013e421c098512799420ae465e512580e641fa45bc8b70605448e3128073044a0852890c3070551447e02880b700f6019488ec6570cc1446e2798bb0a23301ac10346b78ebe1ada88bc6dd0c121b7c3ac51158c46444e5d584df17091b163af86c4a2230294130510f8c2e0ad2886c7030ccb1b4c332437b80ba1084193837aa217011c07e510998ae441e05f910584660962860c0c304c1250e03780bf0466430245bc7510db1223e44788b7147a03ac4a1488f911e03a40768982911f23fc077888e8d53143428146458d52002c38c8644a2071aec350c7410d4131e604f8c7900c9440602c80d3023143fe2d98c548c9f193c38450fd874a115287dc12302422f2a3a8c7530ea143e6337809ea1ef31840ef8c428e0b1d7c38250f584ce09ea56ac2fb15aa2a6c16e8b028d870bf4328c6510d8543ce1338278a1e301c431282128307060c17c50ef82f242520efc18103bd053603886230c4a00bc0188c03184603540b0814ca0e702f483950ed884a16ca33ac6750eba19525f1cc5b0b2a319a5e8cbe317a143ae21885b2a1d3109405950e78862141a147c625030e0a3c17c5071814a02a483850e5816216ca351c75b0d45438e3118cab209232a2870cc3d18322f5486fc11f0219195e3a58656a1bb016408d50db8b2a324a86cc053013e426c08950d78c4612042858c98a1ab031428f81a2a1a7188c03a904907ae301c1f78d06a1a309e482e8604a19f11f45c450cd82a204ca35bc6b704f1432e31285df0ba605f483e82a505f1432664985611a09197e3ae865ea18f188c62c8c670ac2412463250c59a0e42f468e50c38b4e2eaa860c043011d42fe34b875d0d4942f621690aca177199c3ad865ca17318945695031883e40c285bc41708363412324c6ef013e192433850b58cd6027a859c09f06de19ac858c74b0dd140c60378623206142be192848106e542b6311850aa157009410b50a98c46105c20d90a7998e412466150a58b2a0c9426483ca83bf01c40ef50a38cfa0432850d07d1971427e20f80b2a133426404f509d8e9619f284dc67d0e9619aa84cc66d20760432848c06900d6316a839c06f02c641c233cc75b0cf131e683986528d1f1cd43474bd398f22f4c1c58c7aa0ff189484e4ce98c52189c312907f212201bc84c909b19d2090484ec1b7042d33a684d8ce90c4a0c1c14682f2a13742646418c9d03ee2fca84cd09120fe08cc66b509782da043284ac15d21011a563ad8694a12341fc8419090a1271d7434550918c52189c312824504924236039908ca11f0924846c1b1042d422e214850a8dcb1d6c37250898266027c843c68b210b1d74334508382fa189418582f4a0ff41fc67450818c4a188c0a5c071029541fe3128cd7060e0bd40528258a0fb18940be830905e941ee3ae8674a0eb01cc109503187de0f5a34dc0752061191e323869a8e631d7c39841df8c4a188c83a41d783ae004c0ef507980e241d283bc50b1a5541d606d814ea0e71d6c33350718082023a837c62308321054836cd112092346a835c05b0e7f06bc0f6464d8c9a1cfa834c05d064e0dfa833c01500520752832c6250c46418e038814ea0c310b4285505f81620bd20ddc1b90376179a327c64f0ead41763a7905b8ebe1ada325c7510c961b6417e50598bf617a431c82ab0c391b5681a802a8ca3194436a50578362010c0ec46c18ec21b024f8c9f109ca27627fac48f06d23fd23a4c7490b911a1e3278686a0ab018c24b8d628e1b1d8438650538c4a0b14163827304211ae63a986b88a730094013853888b7176c2e6901088a31144053845aa0a30044013835ea09f06cc0d89044a09b4114825c0730362084280dc32f2035412603a8427065e0f6a310c6370c41411e07b802503b50b2631282cf0591411631282c88d971d6c365504385a618d2820c38d1b9540fe02e837aa07b1bac81dc7350cfd40e62b485710bcd40de05580af005540d60d981b50bcd40ce02e842706f540c621483da80030e34000502f80ba18642fc8382a05b185c260502b886202ca814c0d908d9409e2fc861ea04b009c07f41a581a603e20cfc1a5014a067a811c5e90c41408628c842308b12b563128ad4a03f030c80ec31504c100062068003000211ec288836d08821b943ad86fca03701d421383d28a47148c31a4be397c613245f6501582fe066c0ce863b0c69141603a83292029140e28280b10a0540660bf90178a32108c283501587d6107c1e9501385ae18d2808c2d50c69403e3028541201b1d3c390c75f0e41402e2f285d70302060c151444f888e113c05950098bde126430350078be2181a802c6070b8209e215dc26b05ba0aea0fac1b703e9) (ReplayFast.packedGroup 6 0x144081818719fe329467b824f013e19a43ae86f7180a42946774c0582f203e4892909122de05ac02882e321ca33dc652824f013e02c405680a90c460f6c8b9832919d52b2661e8cb10e7f12045c642e3a2de4394564817901f24494848816b015a014416d8c47013e19a4335866d0eba1d2c39a868b0d4a1ba438b82e3230a05ec0bf8bd30e7e3014098918b000a03340678207182608648c490731872086c5fa4c0582fe05ec07c9125016202a402886230572329c6568c3d196232ac1c7848107b60c7c1b64bd38c46189456582b9187a32c424084fc8e7f05440bc80f9224a42448b7816b00a24394623809f230a05fc0bd82e30cda1cd4367866b0e961ba4334875d0d4a1a2c056812f2316301461b873f186641c410c820717a606ac61c50718162029405486230c4e023c04a8015008a0f6c1ff4c338c4a30cc8a78bf48e7f4494623873f19070a041744c378c4a01dc0a98c33229e304a602c0ad014a05ac07c8179224a4244564916f21ca311c028809f230a05ec0bf918b22860b8c335874b0dd219a43ae86a505b602c405486230c4e46248c6917d221245fc5e9821920e2301461b840297a705e407c91252122081c10581ab190632042ca8bd2a31b02b407c8ac905b644940bd9189014a18a43138077048e46340c88258a31b05e407c9125212245bc0b5805121ca311c04f866d0e6a1b3c0cf82fb05c9462e3128c3d229e32c28c4c5df0ba61cfc8c3d01f054546168b790e501f205e405880ad0152188c8ba83db22e60ca4631518387ba11028c0c11f021d442661e8bf5187241c40d59108a2ff02c405280a90c460f5c0488c09099230328bec0f9224a4394623916f159205e4848816b014a02b4024804117fa450c6024c3786520f6a171c17901f24494848916f02d601448728c47013e19b439a8717186e45d41718ca719550b8e8728c3722ea05e407c9125212245bc0b58051188e027c334875d0d4a0ae41718207043245f2171d0e5186e45d415c817901f24494848916f02d60144623809f0cda1cd43678ac9014a02b40d39125188e07b4140914705c545f656480a504b945ee0f9825905020bec171514380a2027c33687350d9e19ac3a586e90cd21d74352838b06420dbc2af81ef03e6069c140820722860b8a8bcc01303dd30ce6298c33181a033c0a98130a2ef188c3128acb158a13242408c4ca2eb03e4892817922a344545f18c6e879716541e54ca782d605ec0bf8c3d1962120426484fc988f09348a84c37a2de43940bc80f9224a42440b580b1015a02a40288623077a0f5c1ed83eb186e32d4653825522e6027a61bc02922de05e407c9125212205ac0568051049a027c61b917318c60ae40bd8625229e311a8b9c66b0e961ba418f802900a20e2c8a5836e986f05e407c9125212245bc0b58051049a027c335874b0dd202b40bf914b186d45c614081eca2df439420d841902fe34aa8b6c3db195545ae0bf817d19e945a632b870095932b248afd0a119792b2607c9125194205e462e82b90162188c312915f19864124663857719ae16545645167849a0ae40038009026e0f0c106515f82f2317407c912519420ae48af5161805207b28afc62502f605fc620914f19a130de05880a900a2188c68b904907b6343418f8329186d453606784e3026144be06784c9026613a427c5105a092345a564c4c7159143fe27783c8a197120486c50a38e96428a85bd0b71a22104c68d4cff99ea06246214c758cce027a635d03119dd317e62f825304aa323a62fcc9d04a233da61bd14d19fd2b560d881f719011b360fb86cc8fd7448c0fb8c568cdf165456440f982f619bc0548625187603e461e8217036207dc61c40f98cde02c487f866f1876092c0bf8c53220a05e461b862301f231342648595175503e63f58179186e01a40b580b101520144311904907b6312c0138015063e0ca42b08c47006a0e2c1b786e70dd21d743a5863f0cd6002c04f80cd016e304c5fa816301f11fae0548625034e06b410b8c3c8cdf177c2e98103225e2b5486582db05520a0c128817902d602c402881f722be31ac62f8c5d18ae0c548918c750fd619bc62d515f83ee0a0c8af82b90d9a31dc18a8a6498ef328c8918c76a197432c66c8cbd062a45828b2c5951949432e08190ca95ab2b5417d810321964586052826119791d1e3af87470b912b5617d912f0206177c2e982db05522b540bf80a504c233428a2c1ad0572442610c820698d705fc6364ad595aa0a0c8a282fb22c205e43118627151211f424084f318d6319454a90490a3e319c1e08a712212100a8b1c51f074611628b0d14522be04bc4a7818f152a13cc544515f8c4a297a897c10302f202c405486230bbe174c3128c59219605fc1548c8f193244bc8af84c9192641241ed8c910052120410b8c8505722b128afc6230c4a451416e8acaa2bb188c57b512f8206432c64785df0ba60aa40bc8c590c4a44bc64282b914be23340858ac4a25f05fc64c817918b202c405486230c4a085c01483db1926132457b912f1919456e193835ea2b3011c07b515785ba23328aaccb52246320a884c17903ee442462e5153849a32f22dbc0b10826105c6868d2b0aef15dc2db515184aa32d25e9c0b1015201443118c7d20920f6c63d831f065212045e9836ca29f1204562514d87160dba8a5c55f03dd)) (q (ReplayFast.packedGroup 6 0x199c3ad865d00d2014463d8c0700660efa03dc06900a2027c334875d0c7e199c3ad865d025a00cc0fb8c9317f60c9403d412d8cd21d7431f86670eb61974034805118fa2fe4192802f00f704b403d501784aa01a40b78051013e19ac3a586e90136188c6558c85202e44268308ca8a02f026c3118561195e405c65650ff851e201487f5107a17a42da87fccd720e332d4039907f193a07dc8aa4c8384a23222402c623013610c428544c585064362147c28f098a43fc88382e519ea0c1e1838cd085cb2014034816f05720b92402c0b7017641c2172ccd10c4641246958d0d0836093c028809f0cd61d2c3748699100a016c33687350d9e026c68a8d1d05ca338c2af8c8303e50b9603a8623063e0f6c05382e4900b34ac1278d0d013601442ed85d30c4a32642c081ad0ac207a440282810506046c6295107898a43fc658807515a92b462c0856115a143fe26284c71a2d0c1e04d8625060e0bd21dfc5b700f60efc096c12d0015434e2d390cf871e01d4028862319c60dc418f84f3214b460c1ec4d1580ea188c68a507d8652349605f84069a2b107c0638cdf99be0f6a67bcce919ed0b968928c47228e0b922dbc02f00fd0ba633687350d9e108468280af1a36093c0b882b905d216dc140811a99e7029c130428f994e43b414785b2995f102c0288325195d338e0288caf871e0dba147c28f1a2e34746578cf5051e33ca183c30719c532be147842f1a1a0e3c19280ab081602ec034805102de2b54658824d013e19ac3a586e906de30162af85ae95ab189456a4bf5816e3002147c5b3180a2fd4264842f08563414147917697eb43b46538bf5049a34542648171180a01a402891431a26033c05d840f013e19a4335875d0e961a2c35286e9026216cc689840f015602bc053842f1a0a0e3c67f8caf040d2fd6264862305c62fd403a842b003a0f6a68ad0ed00b230145fa824d194e16cc03484c91a2602ec0b88051081e027c335874b0dd219a43ae86a50d16016404d80ab014e10bc682838f19fe081c65781310192045a67fc051034e00240d6836f2296324a657c1510c4e0864657808f012a01141ff4caf8c4e18942018c0900f22ada602cc05195e33d4679d07d19c5337e00e80b2980b329c60284c919de41f466f4c058992188c31282b9180a006c00b801d015e085c8b64caf8c4a0ae4658807315ab41fc10b8ad51931329e21585b2851f33bc1478cde986f189403982170052188c21583da980b0ae46024c13817a02ca602d0ed17eb132404d86230c4e0b8c03a842b07ae0f6c0148329080e18940598217017e3282171c625195601cc83f8217192606c407cc1f718f9026e058817905c602dc05d809b17ee31a481885b322e9026e17180bb016e02c4311862502fa05fc04d90d317ea16cc07c8c0519ea345c69582b90cdd30165fa86230c4a2b2c07c80b105c602ec04d85b317ea02dc869817d02f6188c15c8c4319ee33bc2ca8c05219e33ca602c17d01620b8c05d809b01f20ae46788c0519d903e605880f905c602ec04d8bf502fe05ec89280ad0c4632a461e8cb1195a2e3423e8caf074633fc1c04bf585c602dc05d80b10136434c0bf817d02f603e48928625194e30dc5fa82b91826345c6928d1508fa2b12692c09b01620b8c05b80bb21a6304c6898c051a09304e04d817f016203e417180b7017616cc8849125186e05f465382b902f62fd431284c90b2a34346098d250246232a609c2e3017605fc68e80b1180b02948b14ac98a3e116204dc17f02fa05ec17180bb016e03e489286230c4a439404d8645229a188c67a8c4319ee33c460184812062304c5c446458c462b2204dc17f02f605f417180bb016e03e4892864517ea301415c90a50b6e132404d8cd0a14b3204838cc0d20623472640c625229d31ae60790311a4116de8bb8d16813703e489282e3016e02ec0bf864502fa301415c817b17ea033c872809b02f2424419284c91a5630342ca85b71902250c0c69106980b33d46788c03099231aa5fad14317ea40c4627464599622ff465684c9206232aa2dbc051006606ac322820c85c703e40bc80b10c460b8c2db8c65209215dc8ba45b785c605e407c9125212205ac0588051214a05ec0be817f20e216dc04f86690cda1d7439a868b0d4a1bdc38b917d0aee43fc099916f180943fe311917d209245fc8b9916b019e04dc15c8cef0b2a43fa8b9cc5522e633da8bfd0e3187a44bc658517d989632a46769173819e0ae409b516f826604d406782b9188545ae6218c4d22ce0f2a8b0c6230c4a453615c8aca8ce319c404f50a585c605e407c9125212205ac05880ad01520144311817b02fa05fc6539071186e16dc15c809f0cd219b43ae87350d161b3c8529049229a450e62984c91899442669584c919d542968928c370572188c68684c91a0a0ba41ed828122c141c6838824d049e33b42bb8cf6a0e344946528ca90aee311a836c74b0c8130ce6238c3299ff15d465945b78162188c2d9906f1a1a16dc8824ceb8c4641b2653c62319da33d482484c919dd30de87184c919610b8e0bc80f9224a42440b5805121ca45bc1718c6f18b64614127809e982716546774c05819e30f2171cc1305c6439407c91250c4605f48b58ca519ee3014621848119de16542648b88986732941278cf698270b8c8b790e502f203e4892909102d6) (ReplayFast.packedGroup 6 0x27c334875d0d1601ec04d86230c4a03e415c8137158e03240678561022e315207cc06902de014404f866b0e961ba483890170ac2448c65780f880130024171807b0136188c2d983e100ba1a664318665818602ca1f0c6230bb6174c688858121862e9a004c2e300f601a40288623015610240048cf519da05c4824842f19de317c67b809f0cce19a43ad875d0cba1bdc21b80030cca32941e4c59507c20f22332c6252262084c601821907c601fa21bc3cb078a32941f191311805002620482e300f601a404d80510c4618940b78c0718be027c334866d0eba1cd434586f70e2e1bbc824866518fa00248a684350c46189c34c84f9086e0f145a590e32262100a34ccd1719620f1489883e318190026171805100f6301c204806902de317c04f86ef013619a43ae868b0cda1cd438b86232092199463e83850cd61d2c34c80af063e001c004813705720dfc2af81e903ee0b7463b831522b919960b7840900d2326464984f90a1a44bc3328c3a98fb188c03d8c7d19be2eac58f83770b4e2e9a66fc6690eba1bdc345816f0812029c055807b00d233ac83883c505720f741ef83e3026a340c6078151008a024263ec6690eba1a2c0b780a700f601a404d8007026e04cc0fb82b902a231dc18a819a8ddf01ec311862519222b2c15c86ee980f05bc20480ab00d21894215842f1a0a3244128809f0cce19a43ad875d0cba1a2c35286f718f60f140019167195244c41098c07043201fa63dc251014e02ac03483dd07be0f8c67c8c0722620114654914501252aa60b7806922ce1bbe65481f7224631ea171c07b0c46176c2e9836705c616cc2c086ef191e2b5467b46ef85c616cc62f838f081a01a404d80510c4605bc04f866b0e961ba437780c3155201d466f4aa98cd61d2c37486690eba1bdc2e983670bb61604206807b00d231f46718aa9219215841e28bfb87960f8c642913117f52aa6206807b0ba60d9c2ed858118fa19a43ae86f7071e01a431186251a56346c838847b078a0ae469483df1a5a2aa41d68d0298fb188c1b58ba68ddf0d9c1b68371063e0c9456890c91a350b8e1b3807b0c46176c2e982e319ea323c0b886ef187333dc5e9c58115ab15845d346ef881a01ec0348051085633bc19286ef180a32ba377c6e70dd21d743a586f70cd60f1404f83e30496300c8988ca485c70e3c2068367086a01a404d805102de0b8c62f8433013e199c3ad86fd0dde2b5405780ab0c46045c33280270a1a429256ac06902de014404f866d0e6a1c5c055807b17a62b548918481187207dc61d46ef8cd61d2c37486690eba1a2c333875b0dfa05bc05380ab071e103403d806901360144311836d063e001c1ec813307ba0544220850d03390b8e0b780af01561034034809b00a218941718c7d013e09341288c99190a120410b8c3b004a045a332c0a7015e177c2e9811b03460c5415042e3885605bc055838f081a01a4028862519fe027c126825105c63214192913104260db45fd82190dde0f8c33285b699ff0144334866b0eba1d2c34586e918e20db263ec42b081a19a4335875d0e961a2c3748c71180a338a638c16f00f601a40038325026e0ae4171428f813e426c087407b851e188c04d807b0a1531ae3119019210633c2568c623016b01d41ed407b80f6457c147842900f6131c8418cee80f70a3c04d862300f602ec05a901909e24312556c423085a341a05ac28f00f602dc05d908b00de349467f82b9016a026c31185db0ba618941b38c7d0a0e42b42d98ad118d6160481883d7192a0fcc28b856118e20ecc55650ad80b602ca63ec28f085231f2845c6232032302a568c6230b6640646898d210b2a2b42692c6232032332a67fc623203233f66059131195931f603d80bb051e108c2638d1295a30d9c2ed85d30c4a2b4464a4c7187220e2c67e407b8c460a3c04d908b00f5201e1ca8440877f01d431183db065200741eb86271a2a3494059407b851e026c311807b0812142a03dc28f0136188c03d83be841710b42188d1080f70a3c04d86230a1601ec126806902de014404f86690eba1a94263820b00b619ac3a586e905720a3c2118d13071e33fc1038219198e0836053825c8417082c2d2836700f60ae42ed85d30b02131c86490b884170a3c1068c7d00b601ec126806902de014404f866b0e961ba4334875d0d4a199c3ad86fd05720a3c04d86230c4a31c465786a90abe0f741e083e322f2201c105850b0432029c2188093181d0836147820d18fb43ac68d420d80f60934034816f00a2027c334875d0d4a199c3ad86fd05720a3c638809b0c461aa41e0820d0a1606b42188c9c98e3026c311850b100b108c2188d208d53188c1c786a9088101ee147807b0c46026c845407b851e026c402910721fe09540b7828f00d2026c0288623013e19ac336874b0e6a1ba4367807b224a32ac884812da24a2fe40968ca097f3026c856412da24a016c12a80a7084632b4657855f03e60a048a4407ba1fe09540b7828f0136188c80b807b025a0efe26390611a0904b612a816f198e01a4028809f064a04b403986690eba18fc03480510c4a085c0098025034e06c463880330016033407e8c16825b014404f866b0e961ba404d86230ac232bc2858423199501ee039806900a2027c147809b0c4a448c8988213042e08640d3807b217a3414334875d0c7e))) (q (q (ReplayFast.packedGroup 6 0x18946308ca5060f01c418343c98b6613e400280ab085610c421783c907960efc17c825107c113e605b80bb19f90f860368409000a014404f866b0e961ba41748c69086e30140ef90af189d0f2e002809b0c461894632830719510f26002809b0c46189462c830719090efe002809b0c4618946338cab060f42ac0a742f982e605dc62981df18d90ba6602807b80a201b43248cae80c31d0c36f86dd0605001603d80050c46018448a42e58c462e9a14dd0a919ad081e02d83a50aea0e02102d0db193904d631190a6800b0014850800500f604d4002807320fe322410086cc826b188c31291271595002666884811881001603d809b0c46002402d9125000a102408d82050b660a6c67b8417040e04d214dd06f00f6026c1e490bd07c1081608d840906ce104c09a8d150b6642da09ac3bf1a25046e204840d0822102c6758577077e3412002c005023605bc8418c6b0269046e841811b000a0024892805b00f6026c10285b305ca458414d42e599e233dc0638d150d310a6e3118cad040f031c174420582ae4584678842119d904b60968d21084234420abccad084232a2096c425085e341a08dc07b0136188c08d812d0b6633a410381570a160c1a096c11b0012026c31282f905360a04002912500f601a4028812d19d2081c0ab8307084610a46568d13049e0812103c11b0012026c31282f905360014892807b00d201446278c3d1a2a093c6268205813e081c554866882af188c39f412d80d2188c2128437195a313c07c80cf09022e2410290d882370014004912500f601a404d8051023616cc619809f0cd21d7437b84f905ca01a40288009224a046c2d98c330795046e0028009224a01a4028811b086e30cc04f812d19e2108c67a412d8cd21d7437b8005086e0024892807b00d204b40ab8423085220141038d12886f10c42128d1c82370014004912500f601a404d8051023630cc04f86690eba1bdc21b84f9994a33c467b8d15040e33ba21bc06900a20f2e04f807b0c4618948a6866d0e6a1c5c334875d0dee0014004912500f601a404d8cad1a2a13e4655832509ce0f1208dc069085610946898cf1195a0c9412682b9013e19a43ae868b0dee046a1e4c6230c4a34346588d2b20920ae43378d1685cb19a43ae86f70012449404d86230a16055e03d80691a5632c417282071a2d0016002800900b6055a002d0830009081e19283ca81f3188c3128aca800b001407c816f026a10b467640f9800a002489280f9186601ec03480510c46027c334875d0dee081c6528ced19ee41241e48cee840f002489280f9186601a4028809f0cda1cd438b86690eba1a2c00280a700f6026c3118625040e4534658842d1951081e892805b00d2188c3128acb09f20ae428690e3225e30f408b819d01924332002c009013600140b7816d09fa310a002c009224a03e4619807b00d2014404f86ef0cd21d7437b800519ea33dc2148cef064a10da002c009224a03e4619806900a2027c33687350d9e19ac3a586e90cd21d74352868b0dde029c02d807b025a0ae409b8007000a338c103855f043245ea096d125196210a433687350d9e19ac3a586e9224a41c40968caa89fb13f466c46ef80d2014404f866d0e6a1c5c03d850f8a1e13e227ec05b052207b4012811c81f30024892807b00d20144218842b085e04d407c8ced1952341415c824d013e19a43ae868b0d4a1bdc563413582de05c467a40f980d2014407c809f026a13f41268cd889fb00248928135194503e621580f8826b029c80e40f9980a19ac3a586e90cd21d743458caf19c631c46774009a106002407c8cf1018e01ec04d8623026a16cc67b84fd19da0174824869999de02cc311807322ca217227eccf7191e188c2ed85d306ce2f4a09ac00901f233c4647807b0c46176c2e98421084a30e467640f980f6026c31180f90812142c09a43e18c46406468341358c4604d48378d2b0836105c88283e0826b10242d940f981f200245fc807b0c46176c2e98423085a10c44028aad17a6325207cc00900f6026c31180f9026a3254063885f05d3218c059413582de01a402880f90b66317c04f813500ba055e03d809b0c461a6209acc5f00f6188c2ed85d30b020f8456a86690eba1a94345816f00f601a483882b9035a04d409b8207019a086461a815720e6303a07cc00900f6188c31280f918be0ba43778421192a2b2c15c8cad224607dc63f42e982de01a4028809f0cda1cd438b807b0c46176c2e983670b020ba464c8c9509fa2e9c23d8369192e2c7c1d78c9a85d301ec3118ad502de01a4028809f0cd21d7437b86a50d1601ec04d8d2b1a4241c420f82e905722b1e8b3811b826a13bc1e240f9815e05bc0048069013601442ef85d3085610942178d131a3a32546838251013e19ac3a586e9180a42bc627901f0542046a004c00901f210245fc40f981f2323c004809b0c46142c03d8069085a10c42148ced19ee33bc2b08325195e10dc3738aa98eba1bda07cc0f908121034208840b0b6633aa07cc0090136188c07c850a8d5301cc05942e380ea0f5a07cc16f001201ec0348051085a10c42148c5f013e199c334875b0eba1bf437b80f91922324c64e832517f61aa207cc06902de014404f86690eba1bdc352868b0ba610c42ed842d0b0210a4057807b01f2341463d8aa9078903e6034816f00a2) (ReplayFast.packedGroup 6 0xf0c8188bf68797046c07c809b0796082c2e985db06ce1604002809b18d231bc62c812d018e1584039886f01650f2e08d800505f2317c07c809b041602ec1b390b7000a31bc62c8c670ac201ea105c6230c4a0f82096c00522a103e6105812d015e046c892815703be188c31280ab0136053c01285df0ba603e20abc005222a026c6348c6f1a2a2f8a096c005041610cc17c80ab0236445404d86230c4a317c1e5812d098a077c0a780250192035410b81570b2a13e48248d151a0d13e61df83c308423412262cc6908423192219c0ab000a445404d86230c4a108c402842918d2344c0a78595004a085c65643cb8ba6046c2ed83670b02082c002809b079634546908c69192a34742b081df189e12045cc43cb800a0be408d8c5f0156445404d86230bbe174c31283c903be053c15480250192035410b83bf016e0f2c3248595212a30221e5c5d30bb60d9c2c0850f09f10f26002911518de31643f58be28417102405780ab0236001404d80510c46189405d83c904160be41e59125188e13140ef814f004a032406a81ef08660ef482490e3189630a4035811f013e19160f6866b0502428a219d125086a44542198575196634b42ca8d18879700141e4820b05f2046c62f8644841702ac88a809b041642f421483cb0b2a3412322c0bb081202ac04d80510c46189426281df029e009406480d5042e0efc1de904921c632446258c2900d60a0c08f9098877f102488a8051077e01ac04f866b0e9619f43228595192631341728c2a8c8b014462a8c3505ca32721dfc409015601441df8c85187a01b4141809f21364382262c0bb081202ac002911500a2188c3128c6518de41245f18c67224644c4109806d18ae2fdc10c809f00660f8c85d807e886f0e3c05d84090156014403d83bf189a30ac0358031023e31e21e4c5df0ba6046c1e481df010202bc31186250156026c0a7802501f3461c0f640818c4a02ac311809b029e009410b80d50192077c88a85df0ba60aa4040842901f20ba60b98c55189a08162ca8c3c81f3311c05d8409222a014407c850f00d6027c335874b0cfa0814028856118aa30d4172c28321bd03e61b385d30bb6160405d840900f6324c21b8c4c8103077c2ef85d305520d9c2ed85810c4a02ac311809b029e009410b8c470192009c8408151017610d42048005222a014417c843307b20f7426282e90c8a01ac04f86670eb6197407c820301020b942d38649a12a303a262c3670ba6176c2c08d2b1932314c2b0843685d3311c1c780bb222a0144174850f00d6027c333866b0eb61d2c37e86e90882434c2798c55098a3272287ccb50ac23212174c3670ba6176c2c08c470176014427c806b05d113e66428c3d086f0a0c54c43c981761024002911500a231bc12a83c9224a42445f1842905f231b404f86670cd619b43ad874b0e6a1bf4374871721a6143a1e4c00518de0d9c88a86230bb6174c2c08c590ac210dc5f1842907922e9a21bc0050fd50f260028c6f18b215841b385d30bb6160412a80bb086a102402882f9086631b443882e9813e199c335875b0e961bf437490ce8237001404d86230c4a43b41e1811b18c233c4038814f0032199400290f718c2188c31280710136053c06a8c23023e05340288409085610c42178cef19ea33b41928648823716cc08d90ed000a188c1e482e918d210dc0ef873f189d0f26002843105f210bc20480af015643b41e1809b00a2188c31283cb18ca01ac12681df029e027c62580c901aa19ac614874b023e19f408684f905063242174c005086210ac08d862305d2319c68b81df0e7e3132174c3c9224a001421882f9081202bc05590ed0786026c02886230c4a0ba40ef814f004a032406a81ef0abe32bc03d86eb049a1cd46588c3d183219fc240918085d30f24892800508620be420490ed0786316c12682e88793001421882f90856102405590ed0786026c31186250cd2324c1df8c671a2e094403583c88cd3001421882f9081202ac04d86230c4a19a40a78025042e1a2c126825119091a2e876866f87860ba2334c00508620be420490ed0786316412882e8823743b41e180050136188c312811b18c233c4038814f0032199400290f718c2188c31280710136053c06a8c23023e053488a8051081210ac218842f19de33d43378cec87c301c40a780190cc9046e87683c3023616ca1e1c005013602dc05d8c0b212a31a208dc00508620be4217842b081202bc055811b049a01ac876809b00a2188c312809f0cd61d2c33e83c309f20f84634843703be053c62780c901aa12048c08c2c89f3001404d80510c46189463281df029e312c01280c901aa30a408f917102190f86002809b00a2188c31282e918ce345c0ef814f189a032406a8481230230aa1e1c11b00d60934002843105f21024028809f0cd21d7431f842f085602ac87683c309f20f8468943c380d6001488a809b00a2188c3128c65192234140a781ad0786032406a800b006230a227cc00508620be421584090156026c311862505d2319c68b8c930793077c0a78c4d01920a0c865411ba1da001404d84f9079244946568c5b023601c434580c321591a2e0028c5b03be30f4311862500e2026c0a780d51832047c018911500a210ac218842f077e32c41e5866f878619261c7848100ca0db42bbc6e50ca513f6002809b0c46)) (q (ReplayFast.packedGroup 6 0x8fa3a0c32707420d8239fc043017a08ec39bc167011d1cbe30b872e8e6b15441b0472f8a1a1302396c02501fd1cae2a881d68e530c9c1b047258dba0bfa196c32d0656179a391c043047a0ff40494453818a114a153c6350a9e08f40eb429f853e1764153471d802a4092040c067010101ee209807a8e3702ec403471980ce447a38bc5e9205d1c4602390468b6f019c2db4709800a2f42381c04703a91bee1cc904080cb0144032413180d204c203fc06700fd08260358208826701a4099413780d204da1b7c05706dd0f1e03683c686db015c1b6437380ae0dca1b8c05706e107a602a81e88227014c089410f80a6043a088c05302210436029810c878b01b41e2407d80ce01f237bc7530e911bd63a9872a8d3f1d4c34f46858ea61a12379c7530e451ab63af86ac8c831d2c32046778e9619da377c75b18e91b7e3ad86f48dbb1b7c36e46bf8dbe1afa359c6df0d651ba638e87088dc31d0439646d38e821bca367c7410e4917263b085c88d9b1d8439746b18ec21ca2352c6d30e351a6636987028d171c6439b46898e6a1c5a33fc7350e2118fe3ae863e8c871d7437045c98e8a1722005c64300151906320800a8c7f18fc005467d819e014c84b42078842081a310c5e90c4119be2f490268cdb031481043d380ea0f4a04bc06f012d024e03780928aaf17ac2ab41ed80b607b21eac07507a90f6603a83d883e3016c0f841ef80b607ba0f9c05b03e5085e0398216842301cc108421580e60852162c625058918662f4861889ab188c26a44d78c46135a26cc62309b1134e31184d286fb01741be411d80b20472048c06f0121023e037808e812b01bc04a411780b2045a2aac5eb0aa915762f5855c8ab317ac2ac455b8bd6156a30dc5e90c35187e2f4861e8c3b17a430e42cb8c4a0b2a163c625058d0b0e31282c2829301c40a4414780e2051a26dc62309b50dfe02e837e870301741c0429b80e60a6a335c32f206507d602d81f48cd300145f64667800a2fa2332c00517c919260028be08c8b00145e7450f800a2f2a27ec005178d13e62ce8634898b0fe422a44378d7610ce3a086b087c305ec86e43db8b420ffa1ebc17f202a0b4c0cd419f8a3e067a1e5c163008204021e4c17f0a2e06721c1c05d07050f0e0bf850a877f145c18fc17f0a110be6062845485d31b4c37d42e58eb61a2207cc071030a03e214dc625042d084e0028bdc84170734807411580b605ec148811482af04b4061815704c108160bd80b283bf00a41b14157800a0c545ee414f835e076a0a6c00517e104d603986290c4e18948478212825b00145ec411b800a2fca07cc0c7013f108c059409b801641b43304081a25601fa004cbd5000b00148509083000b03e465e80f9013e001489283bd026a188c03a809b0c4a020408d9081029e009c06a83db07b2107c2148151222a33446208009183a32846658c810062047c035838f0406447c4f3808d180102060ef811a800b03e404f83bd026a03e404f80050c4601d404d85df0ba6189408d81df029e0aa401383db0102107c2148c4f192a3474141848115110016002809b08562b44013906518b9027e88a814d0536449409681df05d2053414d9125025a188c31280710136053c06a80c9004a03e410581df188e01440ab8c4d185632ac08f806b040a027c204906f0a16345a102c05b00a219120abc14d0536449409686230c4a01c404d814f01aa0324013802501f2082c0ef8c4702ae01440368205013e102420a841720ed081688a9125040a016c028866b0e9619f4172859522e24382172c6670eb6194c02d8051186a3444018811f00ca0e14696857506fd0a6e0ab80f9000a026c311811b03be0a6c0b982f920c2312a14dc0f902ae04d40a68c5f01f2046c14d806d0c461894038809b029e0354064820b03be014404f866b0e9619f40288c41183a0b946444157829a03e488a8157224a0c7a102c20518a90c7e6638ca10b2a335a0abc14d01f2001408d815705f20c7c040843282af03e40a68c5f0236188c31280710136053c06a80c9004a077c10583bf0a16053462f80f9023601c40ef820b0c46189404d814f004a032406a83bf06ce42dc02883c9013e19ac3a5867d02ae053407c8c5f0236077c311862500e2026c0a780c904160d9c85b83c28793174c1b385db0b0201b468d8c4d1a2e432424088548787331c8428c41001201b486c43bf8c4a085c1df414d829a16ca18fc0050136188c28582f88417026c84a8bf482af30ec60b90d72301053607c842f198603e431280ab0c46026c08d814f004a085c10580d503be001421882f9084a02bc0a681ef0abe15bc0ab420ba2a632820abc4371a3d053607c84251996331c20480f91906001421882f9084a19ba08dc00518b903e60029115013601443118625023603e463090f719ee01c40a7814d004e0354611811f02ae01ac127859519de41241ed8ced0812107c21483c319e233d41c7817518f1055e27e80f98236026c311862701f20c7c892820b02ae04b421a807507ae0f6c83e90ac863f03e4002809b0c46189418f83c900ea41241ed8c65004e053a1e4c11b01f2026c10583c8863f03e404d86230a16174c08d85db06ce160462f80f9000a026c028862305f20f2c1de807507b6009c18f832920ca318c63790c70716106c1b788710dd21d2c335809f016e) (ReplayFast.packedGroup 6 0x405a7bac0ad01463bee0d182d5033936e602c8d65050636e267ac793015a02bc284908100b23dd477d907720fa1fdc67a88529df702b405785092102016477d80ad015e14243c99081003200347fb9083055640c407e810b1aa620dc07687e0a10702b4801c0a303453fde08f8019001a03f47534f75815e017402d855f0b6a3dd47fb85612005420630b83af1f9941fe43484e5109141f6057805d00b617e42bfc5b30afd41de056805b00b20a7c2fd82a51a1a09b417a4c4f8c4a313a838c00d003616742d081dca0df416c13d506da05e0d82830c10b102d207e006801b20c2076c8178dd500b6018c3f6881f03ce3dba3c6c1e70f191eae05182608ecf1eac3b3506180b637547b781f71e8d411e3c6877906d21e12821c05b1e9d41060fb8f26a0671fb40f3881ea0631fd427287eea05f017402d90278a5e15f2812c05d1b5207dc79c502180ba3e1a80ec00d0036076a80bcfcd202b02bc0518458a01b0b3c16250058302045a77cc32107120db2776c6e30df13a961f9832907a5133626690629d3706ec0f64e4185a218d209bc4c9026d38ee029817521f138be19b85e683d3092c0f44e2980920d8a6fcc117055131de1668c769beb37d46fc888b01da25fa6fcc0e901de23ea6fac8b3127e03ac51c47678ece1dfc077876e8f5737cc3cc80ed0f5537ce07580e90fb531ae7268e5108fe38aa385c625059a18d22e1c63b2085150e1a1870b08f2170c2e385430f3e09ea385c7070e161b3c35f8c6a9bcb0d0c696c52b0a7d34ae69586cf0a8216fc2e2860520ba09f2695c6bb0eaa09f4692c5c10c0934860be86a89a3f1cec2de4d038a5e340a68ec2d70b4202341224d1b86a20d640154d19808a025a68bcd851eb60e2c7ae4d159e9a3d7c2ca8f689a271bcc39e4d118bf2343631c861a9a0f3b1c7a782831f05341603a806f0046003c437c86f0801340e2c2855499ff072c2a24cfd80ea01c426b4cf999f237e41ef8df299f30f8c1f28ee499ef092c3774cf582163b6a678c27b0d7e1d64303483b85a61fc62f587b58b3e18d23d9c5f1201d1e8e2a0879f8d9e1aea3b8c26501d209ea3b5c26504f51c36037807102d11b060e486b584ca4342241c52b0a81047608e82d5050b01bc00f800f00e209ae07e8168823b09ac08e879f09da1fc2135c26b050a1dc40778782850b03ac07487de84d71dac3cd80ed0f5d047603a8071023a13b426f87a30ed61e6c3da826b04f6136426b86b508ba1ecc278870d0bee042c2468482823b007c00780f7023a01cc038878310021f7c135827b0d6a1b0441d85f702160a1471782b91c5133be35f870a99db003c01081d4823b02a400f811c99d7003c01081da99d308d412e4ce388b2100a66fc02f00ca44742db4cd98142097266bc1b703dd33460228092837b06f40df85e6999706bc0f74cc78ac20dc2661c25102ee42d265ec0c302fa02ca65ac3f10c6932ce18a825a9963030c656c17f016532ae28f84b8995310bc1c04ca585fe1b5c36c905b0ea24012651c545194340343024c9d8a56150a64dc04b053932661f183df1bc9325e2dc8c958c9a1d525fdcbfb192a047c0928ef90b2a3b1264acc95024638bc2ca8e40992b399c2ca8ea499270ab430e4c91805e0f8c03e4c8f8ac237d2098c16d019e04c23aec03f0eb919d61cb847500ca19d40794c89864e01141fe80930b3e0d8a147c053051d32162a881da9907012c0154c818a6a31fe2fe85e698fb060406d811c98f708e463cc0bf012531de175826d058531d6294854098e318e431a40fb8202004407d4c6d8de61cca635c27d06cb17142a1435d86ba00541b24c698d660872631c04507e60ca41af4c6180ce01ac10f4c5f811a050c0b446cd8c761492355c6cd0d551b1e36386b921e931760a184d498af14cc0154c558bd613e2629c5330a6200aa627c2cf0c6931362f7864b0c0d312e0ca818f0165311e16d82fe857f099c15f4c4380da01ac620c52b0b35060e1608182882f01b420b86ee982701bc6094c3d8022075261dc327073e40fa61cc045012130d617180b50652101a619c04703b5027e0bf80c5013d30b62f581da985700d41c5836f0aee0192614cc291f420e5c7cb4c2987160e447cd4c238b42101260ec0a70b65306606a817902b6051a607c0b900760f9c03f414b828e052c07184d2981b05ec18581a29817148431a4c07861630160be81a29807031c12e4c01884614225fdcbfb023e04947764bfb9c76048c74d4bf985160a54199c3330662179a5fbc06b049a421a5fac51f08a12fce196835e97e309845f6c31b062618d2121c23904852fa6063826097cb0c3c31a4be3805e0e541f3806517c3447403e4189831204725e8c2f505ee0b445e8420580b208125eec0c708a92f6618590c097ab05f40cd4bd3857205bc0984bd184da41125e7c32106d92f2e08b8027207d0a76196836085330a7414c85e6978f10b41c14b89885a0e0256ac42d207d2b1e01280fc955b0f9c03e486f86c2167420148638052076a42fc421207d217613c8855a0b61b5c17e48078aa21d02005c10f2076002a402c0bd033508ee11e823b0c691fae193903e8ec3185c25e475f8a2a11623aec47501e51d6e82781d48d1b043c34681328ea70c9c1c1474b803607523a4c32706f91d162e486b48e870c841b7424387f6024a11fc2430c66)))) (q (q (q (ReplayFast.packedGroup 6 0x120442c4ec9984a017402c8ec90212309402e8fa108fa2162749cc251b420424612805d1b3611ec42c4d4b8c760c4431a4c25870a02bc051805d02ae3fdc7e88c251a962f246a883891a922fa46e68e399d261162612cff71fa2055c1c280a31c720e2c1c88c251d1a40545f48dcd1d27170c12e4e398212017402c8e391fda3a4a801c47d0f093f4602e8fd120063a4c1cc8e90a0070e441c78e9c9fa301747e88d4a9fdb11f47f64e9580ba3a547e5d00307220e3c7e550039f860e647e04ff39fbe0e5c7f9500187220e3c7fe4fd78f3e15126e6c0af01463732753c019001a059407b4e9580ba36a46d7838d1b590c3e1878be89d1f006400680f69cc3007400685eb06c137361fb84549b2310340278dcd1b2201ac12586ef0cba164c05780a3003a00342ce859f0a9e024c1ea8d7b1a6a36f410d83e300fd373600d82110b3e164a69ccdcd07ca34e2729c14304da0b12084cff70211393600e800d06c216741af486588aa16742c9475f9fde0e647f941098ebe01746a588651d223a5c084805b1cb60e1439a81f71c9935ce1c28d53803a00341af486580ba1d7c6a58e9500b238e440c85151d26048c3c284890efd20661c290148ebf0e1405780a310320e3c1c888651d463a7c3af8ea690cb20641c28865202a0e2c1c78e8b1aa61fd47274d5380b607dc72e4865870a20641c58391071e016c6a988651cba35cc74548658a2a3a3402d873510c9354e02d8e611d1e1cd40fb8e529033354c1c28fd703ca206425f8d509ff7016c6a080a304a2351c8998d428e9b180c2e4874c9fe311fc3c24fd78a2e14647e8cd51071a353a7dbc52f0aad3bd62c985910a5e156a76dc0a30b26167c12e4ebd8a5214fa743c4591d3d394682d827e9ae71cd4686c1f71c9d309600e800d0bd60d8461248439fa60e447e3483f9f8220f61c58fb68e6b007400687348fef410482147f58aa240723f9c551046607623f2c5a1011a101a3f1c32507891e3635b874e8f0f07348794765839e15123b1c06700da1d9469983f31b551b460f18da88aff10f43fa41e5815a0794801451380b2359a1b5c3691b95079602f878709ca1dfa084c05d02120e3c1ca8e86821301746a583871a91017e08480590a26017c30b860b00b60a9413180af015a12e428485890b0e079400c800d01fa20f43f180ed1cfd07960f284e50fb50796272883f1de2210a084c05f0212144c25c85870fe613943c641e3871e0e547d941098a26017c30b810900b6016400c800d1d6e047c07e8e588213016c6c2405f909e144c2bf8d0d0c1e016402f83151da1017e00c800d01fa0174084805f1d2e047c6e5410980b6398c08f8d8a80bf006400680fd0036017c81781db02120c546d14109823e07dc72a405f881a006400680fd009e41f43f2810b021204143b187ef0fee03b40f281e306d6355405d805f0da134368188fd6909f17ec1558d0c903f0e3c6ee47b58f6a076a289c57f086a017402c8513103e420c82c884f07721de43f69031102e042c77a484fa106416440f85130afe016c02c8d730ef21fb44278edb20c23af26b9d08320b2144c2c48587109e1dcc6b2484fa106213c289805b001a006c80b81db1ae607dc18a8f3090cb397c0fb8e50909f144c8188dd6903f144c2bf903100ba375c1c78ff08a27144c82c857f086a017440f85f910320ee4306884f202e1dca40fd0590c72186440c881f109d144e2bf843500ba003400d88191fa20ee4432858903b6144a7e8c76f0fc6124c3f04865886a01741dc858910ca20fc24388508a270734051826100b235d475681230a261e1a42ec26510b93dc682d8f498dae0c0a76dc5831db610f43c64c2b864230aa791c05d00b63d42778c1cd1d7d3b6e2c1858920651f963eb81e70fc93b3e0fb8da09d7f31d46e4c79f04f136e60928e469b1335640908d429ae70c547aa4d658ede016c006801b03b61e240e68f2290cf016c02c88671aae0494716486780b6048c0908d40909f017402d8059001a006c40c858903b6213c433876f0f120734755847f1e3d219e006801b03b6016c02c84930fea1f8c432810b039a3aaa427c00d0036076c02d80590f0a1f8442881cd1ae6048c755481f8b0e219c83e4819903e206442784a9102d206624984971031207e3c38779091e1e123f9c84303ce1fba2bfd031103e016c006801b0afe1fcc6b28f7103ee40047a481db0b123f426b2c0591aca3bc46c48db88693190c1a44db980b22fa47674d8980b601646b28ebf103e15fc3f98edb0c720aac43385f90c32161c7e848678ee6124c3c6c7f503ce219a3b9c78d0ee5359640f857f0fe6048c3c384870efd1fce02e80591bae359423f8dc88aff207c76d8d890afe420c15587f3061236e22bfc81f1db6362402e80af00b6420c15587850fe6018c0f3881710a617e42c3857e9b13016402d8f711b123afc7f6c1230f093b6e40f90311db53f4602c805d015e028c22c8ffb1de23fb41c88fcd88fe205a76dc05900ba016c7e88fcd1f8a3b6c7b2847f20ee17e42fd907d90a6079c3f950778c3a18e45f48f8ea06302bc0568508a02f02bc0568059202e40c409185091db540c605780ad0a123f4280bc0af015a14246d8481f815e02b4284881e9fef006400680fc99eb047c76b481f99ea1e4c05680a31fee185c30781a30556405440f4ff799ea) (ReplayFast.packedGroup 6 0xc5c15a404f806e0e143b083851cc20e3c726801d015e01dc28e8ad1001a0d7c2bf83dd0172019c20680ad0146016c027801b1b16148428b8cb5103e0c440ba819b02a20b5c168807d042a197467b8d948aff0e1426086151eea18d228ec435070a0074006835f1c9a100a262c4cf029112fe0ea855a87e3398467d41a988da179a04dc0390136047c3c9409b8072026c18781211fe10426113825c813700f403fd01f1b41017e2eb85e5055100f601c807f007a017c08f81211b5d017e01e830f00b2356c1c88ed8807b00e403f830f070a016401e8d5b071e3b2467a403d807201fc1878385015a028c08f809b007a12046d885170346017c25f409b861e0e146d383871d9236b201ec03d00fe00e408f8bdb04260c3c1c280ad01463b246d6840d0136420c0cd85210a2e36c40ba8d5307ba1d8c084815100b63614027801b02ce0b5c1688d33042a02e403e851d1b1d026e02d807f0072047c6c283851d9236b42bf8d77035200f400e800d07e2026c1af43f180fe00e40cb87b101d21f8204dc07f0072047c1ee876301960c3c05680a3009e06740a884c507fa0fc46998dab017201f4192809a8aff01fc01c811f070a1cd46d944c580b601fc01c811f1b0a2f6c10980591eea15fc31a403d80b601fc01c811f1b0a2f6c1098385015a028c02c8037007e00f46998da71aee1cfc26287230c6a36b429081a30aff0c3414f8da5050615fa03fc30f0072003400d87f50fee36b41c38db31b4e365c03f8037007a34cc3f98d7680ff21a41ee88430fea0e1401c80591ab6032c3fb8dad061e0e1c6d38d97107e19ec32f8db300b636145ed82130146013c72687351aee06a431f83251b560fcc5f68d330172450403f48698fea0e143fb8dad061e0e1c6a98da690871fd418787f71b5a0e1c6d383850ec60f746a9483f8fea0c3c3fb8dad1d2a00e402c8d5b019620a46d88517087a21a23fbc385015e028c22c87f5061e147c28c8daf1b6211ec3c244c5815e028c26247f5861e0e3c02e805b0fee20fc7b08fcf03ee1fd479d47f7861e0e2c1098385015e028c02d87f719b63d6c0fb8f371f0a09745f482350b8611623fbc213070a210c60587f50fed302e6e68e61015e028c71c8be897cb0fac22a484380ba210c432c3851d9120a60ba8481021d0c3e1c280af01460174187882910ca2f940f18c0a97cb01744148be51f8d302e5648fc097cb0174414830f00b63d74006801b03ee321479c4865861e00e402c805d10523b5408f83851f963f0c80a851920063f12414cbe5061e219460587f5105130a605680a3001a066c0ce808f01220ff42e14c2582ea0432605c86500ba3e8a5f2c30f00ba0e145f28ff31d92302a5f2c30f00ba309480b8be4984b219402e83851d9230a2605cfdf072a3fba5f2cbe507320e5c7ed4be59fba0e547f54865862a1eaa42cc0ad0146420c0cd852110a3059c31a482980ba3c8c40cc1f71e551d2e006874a8a3b33dc32e430f80ba20646d441099c9a18d201cc385015e028c01c84590a3a0c3c02e81091b52369c1c38dac82130c3c28e810900ba372c338cdc3070e3752084c85900720e1481640398a3a0c3c42c810900ba19c442880391033407c6cd403990520e1402c870910ca35246af81750902147c6058ea71b7e0f2c40c8dc31a6a02e46c880391af6153c2c948658a3e0e1c80f8d9e90a31474187885900ba36a46d383870a3e36b2426c0591abe0e1c6b0470989e202bc0568059003a0064311864515a241942408709109920a600c800d01fa2f2240cc5e90c2e18dc6e1814d106e0d0c19f885109f220a2338c51d00b63fdc6a0451d80ba016c338851d1fee396a28ec671000a216402e886517ca206428e8c251cee337431a8e8f001a006c16b81d52049309602e8ff7184a309c00283171cd530965f48e6a903320645f2cbe5072a19c402e8ff71d21302e7538c0a90cb21945f283950ce20c3c1c280af0146017441f84550b4209747c348658ce22194051805d03ee3e8c6748f4490cb21645f283950ce20e1402e86171db63e7c05780a310c92f96338830f10b20e1402e8fb30ec23f7a3bac52f0aa91a963aa86088ce3018c084838510b20c3c1c5838f0ce21a9424087848d4b001424280af0146016c02c8019001a3b4c6228ee51c6e3ae477486170f221164304851d0e9e416c07b876f21ea1dd4168863503ee41c47584671871e0e2c1878109070a02bc051805900c61e1424084551dc90c3e1c2801d001a0d7c00c800d01fa216433886a5061e147c74f430f821240bc42c8c250ce21a9418784810676121430b8be507361b4c3aa860910ad2f9642c8c25070a398430b8be5070a164c2a8805b1cae34be0fb8e4697cb143c397430f8a1e0e1473080591c7a373428e8635061e38c2352c671184a0e1442c86a50a1e0e1473090150c2e39b4397cedb0f560c5e18b8be48d4b02bc0518e868ce304248178419184a21641c28059071e34f46aa84810e5e1a9421f86708d4b019c0368d2f07e63532338cffb00b234f40ba804f0ce21a9427d502f984a21647fb805d1d2e405e30b8fed870a12f2327c64f0c113f461688148984b30941c288591d9302bc0518ac89d27351473b838f1cf530966128ff71cf53096612800d00320e3c07e8d44984b01747fb8e7690b3309402c8e931d920e4476681091d92)) (q (ReplayFast.packedGroup 6 0x14cc2f350a385d609b46fc50a1839209e27f6c5551fda157284dc57d0af64266217903ea12f062c829509589ba2dca726c59d1c9942462f5859d1c812db65b684e1166142062fd826d05a2420271bc6d906051abe71b86aea11f0b4435786d9043a080462382c29a57087421986db05f91d960e7876508ee34aa845cbb5210f13945c25085839233a24beccdb12fa16740a25081858a0b0c09d813f0afe37e2397c625005609cc3974f5198ee0bac7a8507d86520f6283bc5f11535328e807874f0b8a1ada3b2c1cf19461d94838c5c11b9138be3cf8c7493db27b47178a8ca0db17f429b85e6a0c315fc16150438bc2175c821505584224112823c5ef1719410e0f58580a06709ac64e47a38f4609fa818cb73205f138459d502d8bd2189413685fb0bcd357e6af821094eb29d426e8a76a04b275426e89d6a02f072410e50158c961812802c26d059532866508d2c9b2303b46c84d5f8a66357a720c6251c81400e26f84eb1695400602583608e9b09943a64b4789be13ac2728b469ff7137c2728ba09fef122c5c84ff5817a023a7f9c0eb11753fc61368c7705d617ec155857f0541315e2ae855706b6315a135c79f04fd05161688145079e050c66d84d50bc2179482682c50ab60d6c108826b003634827f6c5e320991a1636c868502513f2e24584a1162d3e7e07688809eeb073c774cee9200d1e360e7860784ca1e34303426b810a09aa7a8c57f127d38be0e78ce984ca09e266dc2d119b5321619a8e2e92fb25f46748c8505a2050c1354f45859a09b417582c49e7735ec2c0497d804a08424b7c96f1e7625ac273897c9e7713a42778b3092df13ac27284ed12dd3ce6021809095bf2b7c277895a9e570994795427d8f3e09f279bc41f0a493cb606080909e57070c13c414588d6051426a4f23839a31d2779c41f07a93206312826d19013bbe197842707a93ba6132878c9dcb17e42c04d919b22181a76dc0b5083e101a638c2d318e13b2639986f31a59208e01c8822904300e44104eb9804a085a72dc0b11cb53ace09582be9d63009c00a80fc9d4f0d543f2444b889602ca74ac0ed04f539ae00e8e6a9d1f17a431b86349d0f22dc3034e6b815e02d2730c337065215520dfc1bf0362155a72dc217005202d2726c3551a0538f606284589c7303bc13f47758b061dd271bc6b904fd373608590549b3b03bc076889298cf127c6334d95a22e0c0a6c8ce510e9d31b62958c6d1bc9363e00a81da9af7172c31a48cb81da232a6b9c01b042d31c62f48c7098db31b42cd4d618b4e2e022b1c3690ac5357e0d8855a9aa716042bd8587207d353622484b50a4935261aa855a9a7b012c2034d3b86b6074c2ad4cfb82f202ca677c35b080d1f6601c87d88f4b00e43d24cc799de09fa661c039102531be0db82168937126c24e84871635319e24d848711b931962d38ff498bf124447a41a182f206825fbc16f17ed03d601f80f498b701546614c59849a44ea03dc0bb00f530360618c0c826f05c409b4c378836331a556c0b915592f8e1688c5e908702e45f14719805e1c620dcc1b91085183e205860e87e306141f844c5830a1312614c0db2009090e06082428b6f02dc2db470980d2188c0368c67209231940358c5b224a316461b8c6f0bb6174c6144669815a01743248623015e1c242858668899b06142664cf587ea08bc642cc85012633a6009821099bb050c26b4cdb828613542f29044996b01a403582be990b029c108802907a930ee79681f71b3930a62b0858110e1302e2168c3a97b71764161496d839e088240ec4b5103a0d1440a493f84da0a82434c1cd0a8121960e58c7490b31c8434e40f588ea03d2426c0250022076a39bc0bd0e6d210e14481f0907f06bc0f8481f8bc615f240cc5bd192a18223fbc5e505491fd6060809483d306b40f4476389be1d8a3f9cfc91fb216547c0476389da13ac4b647619652169c595475f8bfa14bc2bc46fb8ebe375437d8dd88ebf40043af473f8a8a1cd668985b8899b038c266408181721044040472f8bce0cb4338c5370055183e19183df078915fe0db82108a2720647a843f18852133c283430f861e248c0e6892a861f07240e5893e81370114047404f891a124c24c8b78807b06742e1819a8073016401e8039061e013c1c883850c8a0e3c777838b1dce302c766404f80b219141c28d63071a0e246b08d5f1816356201ec039007a0c3c1c2804f013640b4289409b870a02bc0518459070a0e2c04d838f00b2191477986170e5e3b2a04dc0591cc23112027c51f00b200e404d8385007a1914187804f1cc2144c30b872f1ab1026e1c2830f0072013c02c805b071e3bcc75d873503ee3aca027c059109a0e2c1c78ee48073026c01e830f009e0e2c1c780390afe3f9430b838507e200143978f988aff219404d404f8072026c01e830f009e3fb228ec15d0121013e1c286171d9219c201cc09b007a405c0278385013600e428e811f1d92375228ec09b007a0c3c1c2801d001a1474307906d208d14761c284bd0135013e187838f070a00f4027851d003a00348418f750afe0d7c18a81571cc218d41fe8d308a3b013c187838f070a398404d803d02ae14846b9851d1a7630a41fe819710b1147673086170a3a15342c9451d8c2e055c31a851d06222164698404f861e026c01c804f007915fe18c90828a3b) (ReplayFast.packedGroup 6 0x1ace84a84e505a2050c822820113c22e1452081cf0d65117622e8bb709ca2e72830c5e5148940ce35686d6973b11745c346b38d660872352c6cf0d491d362f8874c972311c42399032927f217449f827893d317bc807493f85b61aec163843304020872357c4df17391176357808517621abc22e8bb48e8b09b4830893e8e6b1cd4241445d88ba27a47f8852b0d5e2e843a289f493d31abc22e89e921020b6c57c8b9114a542ae168802521552e4629582fd0dae1c8443449e993ea2e842958745952a2e44529870b839e099423286f78bee1d1467445c98b921c7c241459989be27a2278c5f704ca1d1222ec1430a561abc2f4808505a213c431c8ff10e1629142d1845d0bc217940c988c3058a411482a82ed040215fc00d80b3079e3374218842d1dca3fec2cc8a951722294c37b87329d2b099474a46af8d5e021458bc4e516fd1abe35790948def09942fb86f68d5f43343578085148a17842f282d10286415400d90450afe0b1417685e90c721c2c2d181930d520f3c66e8431085a3b947f884e513c229f45c081cf162d43362728a40a19707344d450c986862cea863c11f1d9929d62728a74a187137427289d48d5f13c484a45998a561662110c1cf0d5e088285dc1cd0f3d42be0e782210d671acc241508f8b4e2962278c4f1148b050c1688c5d09b22c8c52246b38d661c9a5b7c4e509ba2dba3cfcce90f3e120a843c2651fdb073c689cdc909052e8e03085bc95b716f467782fc91a3344c2de473f84b62b6c57389bb11a2018c0e58d748beb2e8c4f585450de6423a2b2c52d0bea169c0f3856488972ba44dd85a703961cfa221c44308953afe0e68b1784ca3afa249c62520aa4114012849291bf0ccc1c14493805211b40de448f891e2c3424988da895312a458b848d11bd33be32686da973f037c08c4a4988520b8a483c41f05c51cbe83d86e6828b0514320c4e509ba28d2254c4890946241a247c48f095223d20a2ca3709be2922042c2d1010a051431c90912186050c320872f20aa42ec563c013158d1cbe0a182d10bca09d426c842907aa005407e8fae89e3050c16890ae83cb01140b44145810a0b440a290c3028619045cf84f116460794677872f18ca179413a84d908520f5400a83291fda3eba397c14305a202145cf826d0e5e40b25b6cd1b0aa918462bf828d0585051616881450c22050c3208b6d164631942f286a7948a1362308cb47028b421c04286a7218618440a24c6585ee0b12308d0910c22160c2d78589171213945b58b8118ca2c52861d0950d4d2db61688143173e0214136902d20aa11ac00980fd16d9421e84386a6a17b0d642ac50af8bca1cbe235905500261cba7f6d10b0ab11a9e0428fed0c72424435347398d621ce27f6cfed0d4d3fee2d38bb29fdb021484890af176a2dec7fd814509e2079467785830c26096c2d78bb30b4e3e4a677c59d05a23fb41aa835b097e33ba857c14321533fec5bd50a58b5e3ea284bc4e509ce28aa516ca3709d628b2827d04f09ca425a829c2f720a5425e2738b38a09f2de42758b5096a710a41ea4085810a25f635384e509ce2cea353cb7b09d62d4a320c14312fa135a0d5c1ab0c821a9c88c4fcb8a5e15625b6c2d11f952cf62458b3c968f2d1c5b64fcba0aa004c7d7c169017a024a6afc01300520d7a5b6cb6d09ce13745974c7f8bd614bc63f4cef85a22e7c2ce85550aae0d4c82790ae99c716740448cee97b7167400a808906b63b6a327c64f08f12e7e2f1853320a917fe27285fe8e5f03f4854408585a202140a181451646167428480ab015e0f3c21684310e5e13641a9835506b6175c2f085e508d600ac822857f037e16042c84b238152425a397c423079e0ffa0a2c59d028a337225fc06f00ea02840558ce2894f00e43bc4085810a12fc253401780e2005c85c470d8b8e33c22ffc4df173d12fe1ad82d1097e17fc82a813f01f917fe13a80fc897f0d6c56344a7964602141ad835506a642442ce82d1094e17fc1868bdb097d17fe0df8210897f0b44386859d21221cbc8578211014602bc73584590806057418682c6894f2c8c8488319010a151c168870d16460d541ad83532122126c18685ff0b22129c2ec82c5027e12fa253c72f215e006423684a68e5f009423690a48bff016c2bf82730585129e2f590a50e5e40dc02d805d0b66160224dc5ff0936129c480804f16d117fe6af8fcb0bfd12fe0428355096e3ebc08c9095097d428e26e8b70a12b139484a4faf8b3a2c8c04283551e8a31dc09d813f0afe428c2fe82110b2206fa6afcb6116f212545874b238c7a4242461c071004241522ffcb2309122e3a25fced91ec636bc73e8faf0506047c4614085a122167416880851c9a18f425f8edb217a02246af8c770bfe42940ea855b0bc6057482a4085810a167425f4085a12218f42ce82d11db601bc04480851abe430c139830d0585431608b829ea18702bc735845907fd42f616885e10bca11b42ad813f209912fe01480150a6212fa522c4290a1122c685e88b10932291285ec4ab092222b285dc2d120aa05a40098193012542a616890a902fa0b1285cc2c5058e01cc13950b780e201cc16344a78956124425388dca15f0b44139802b215704fc82a427384e609d401550a982d202f40d14edb9db61012540c5ef0be22a02853c32907a942962f5862504e6))) (q (q (ReplayFast.packedGroup 6 0x18dc2fd908109260b6c17789e1113211246a6815d0a1610a4200833b1a5a1c9c36e84df05fe26f22e4c13b08961722238c4710916129448645c9970e1724176c26d05d9149e47b849916bd112e12f813b04da420453a82db0896149c47189c08a4f149c37b81cf1721149e29581d71482073c2a087270e4a1cfa225c2d1027609b4042862514ea17a42fd84930c6e420417782db215611246a68a4502ba142c214840106760d3c23685e70a4e14fc39387210de61b7439d844b0bea0bfc26f8aea8897112c71b84df1519112e71b844a88c326b447284a3091a2c6a09dc13b08c2097a303c9eb13b9165e25084ad11e91186230846588ca122c252889e88cb274c24c889c88c31194230852b08e32d9c24c88fe88c311845198a73039e1eca232c48b094a24344569087117d11862f784991156073c807413b84be11944ff846108e211841688625027629d42f285d10d4a0fb431a4461978a14ac3038461170d11c604282d1028611c463285e50a363172238c18f010904ee24280850a4a04ec238891309be2e1a238cbc505a2050c632826314ba2e1c0e784711b911196232825f0b2e27744f288c1091227122cbc59715ea27822cbc0850f1a17643cf88991355119612f84650b2e238c460c0850f3e176453a88c08b2f11942cb89c304c63fb4503c70b1451270e232859714ea137c58f89058912128c48246f789be1bda385c489094622b237bca230912290a2cbc0850c6e0b44224879f1a9a17640c7859714ea0574285842905ee1004161833b0402270c5794465970a11941318fed148111965038b8514ea2dcc520852b0e162dac23284970dee22f2503cb85010a18dc16884490f3e35342ec818f0b2e29d40ae850b08520bdc20082c30676080452089c3839e327463487269357268485d89aa91c7281c486848911c522664e1889f091222624e1c4a3091a270a503c4a3091a2c624e0cb6711fe125c58849ad96d2240424b8b1291cb2394244890e92272dc45c5848d12251f1e7eb82788e9b00e43e3464184021902352c14309b119061de859a8b2f0214168864088df164c2bc445d8a56165a12fc25f089b065c042425f84be1134136846f14d211743a684df0d491d3626f8a3c88df2704226826d04c6097c525846f09be281a237cfed09be14ac4d685f10e9a11bc6504a078a56281c2f8900719421d3c2378746949729a422649ed82163b624e0c9c104bd1d9626f84eb1691117622e8a4a8d4b27747ba8a7a889b113412f89ed0d4a1d924f5c4df13d51a963528af589be27ba352c52b0d4a2bce26f8a4e93db2e144e0c9e10a561a94520476589be292c3b289ea8d4b073c352444d85a2097c0a182c505b641141008af300ee113427589c113da2e6c2f7901493db0b440a182c50a562bd44e889e713da117c1778b9c95eb0b440a19045040242bc1768a30938327045814a818bfa15ea4e0ca1d215e2702226cb85148242bc4f0425f84be1134042819704da29745c38a6908c214ac5e24a6984da179404282d10286317426c850100ea414a230c4df1716117c2304607949a137c51f444d8c0e1132533c0631afd181e04281970c0e2e145c188c189be2eaa303c085032e0214136826314ce2c8c26f86068f3f18dc25a8c928c0f293c54089ef039e1e7c53488c1068603b43034a6784da2bd44f045638b4e158a385c52b161a1c2c5334b83810a2c8e31b826d0bb2179462e851719252bd6520908714f92bce85582d120aa05a400980fc951b2bcc424c5a70b7117d62fa8af484bf097c2268b8709d62d7212fc25f109104ee168813b1645230e5c184df175121265c382ed0b93137c5d642ed810a063c4f6425f84be3fc417691130b92137c4f08b6b14fa119466e45c9951e2e344f78b730bee117c2e48a4e84bf2a3426f8b8509be021453a8b6b08ca2ed458a82d1010a2bb44f0884916d629d42f488c3032a063c6f285fb2102124c16d825f0416057418086d70db61c84398864d090616f4696833b08020ef48248c4104360e1c7084de594fa33762fb85c914812ed65da85a714fe2e022fac9eb0bea073c5254ca595521bfa5dac637096a35340bf81950a1610c412f8fa8951b021453a8bab16e62bdc5408b1f1bca2a2e3798e36950318dc25a8d4d02fe0654285843104be3ea42d38ba714ff17e45224a7585a2050c3c682c505de27b22e4c52b039e09942e44a458c6e12d42c3861885db0b440a182c505da27b616888c3010a050c82a8195003602cc1e784ff19b91e3604282d1028619060c78c6489e30d0c67f4461951a13c44f6444d85a2021431285a31d1d082e226844501650216105808517621394105808516fd082e1058a75215111765458f7513d5082e230845d041612ac24e88fe8417082c136845d08c241dc32084e514f61e344ee4607839e09f464e44618c82082c2f28a4508ba14ac1368607219e11844f0460789ba29fc86886068c83190453ad06104151ace83885408ce314d4338420b8d662ed410586b32151082e652845d0d66050c7a28a810a56082c53a4ca58d6642a422e8a750d660b440a182c505b632947fb8b7a994b27d457c81cf194929d63598a528d4b1a942a04607839e181c53a50d1892212745af50cf892212744e94dc99b92327237bc1cf04ca1bda53fc5ef0be229fa230c9ef08c22e764d4874d1361) (ReplayFast.packedGroup 6 0x6f60de82168d130e8c3614111a07a044227dc47b175213ec34486ea9bc337846f1437189020dc26f0d01f1bc1434e1d78ac8a1a3030c1024ff188160c8c1e348c181ba23027f1c06b049a42d2641c32d19053b8606d81169b730fac6dc4e99899e41226f7cdef1b820e3c7f14def870e0e2c6e94ad396022b4c16e8a989bd32a5c57e82dd159d379e462915711ad3426756821b1bdd248e7f9890290f321e4684892701da248a684c0e901d6268243cc89d10f203bc44a4c9999323a2a670cce11d320f946f44ce187ce0f7c6f34cdf87be3b820a7c5eb029d312625d8ce0984f11fc8184baf80960d8a5bec0b719bd294602285eb06523fc251bd0310bd22df451b8487092228fa51bcb7d0bd2294451b4b7d8bd617a45be8a37091607345d74b7d8bd617a4243849116f924666248d09184e24648184a5189162942867c32906c1001e003836c9e7f3cfc7b381f71b652506446898101da25027f9cd9d1fe6251a283c50713ca02ca440c881110a122444350af94fa2b0c16e8aec958b2b1454482dd15e142ae16a80fa99270d840148c92a153004c0148360a13f13b42778b34a12b0e742aa5087900213ac3fe486f80e201d426b806f0046003c336886ea103008c00f846c93cb02ac054807500e22792809c5a120250aee10182baa0ef17ac838c59f0b85418e2ce84bf06aa2ab26c6c07300e209b41644d319b1a34c410d8d74903f176440f42c780e601c416682c6a0c3098411f4c578b3a315a13bc029004e09da6dbc59d0aa935ce1238d730d5122f6013846909b236dc26948a5848e02fc04847418bd632fc3a08cc090f70d1469646b7914a22f4077887a86cb0d9435b505d817633225bec1cd16f9414e0e689928d6b17c435a48638096218c1b0503188e640c2828c5c504f140c68188a330bd62d8c2f481df16d141062f585e90b2540c62f58b63039a28ca387c6e50e1d28de2f58b75039a28da80ac1431e8915de2bb8b9a88ab0fbc0608454a01f143422b4ff187e60d8a685c3b70772342c7f6c3f918712c4605d8b10930b261407689449a1703041dc48ad915a221c07788f4923311fc23e8d0a8f1b1e3448c4fa98bfa0aa2730ce6107a907e688181f8830f0a8415281871186045a7bec1cf03bd3dd610782c89eaf07340ef4f3d8b3e155a79bc4390b7932c62188cb091a323442a24f0f8bd621441fe859f19a13be66d18f5703ee3cca776c1af18653b8619183c71dda0d2a5b8c5f10c0915762ce855c8d8710841c042bb85760b743614a55818a1492504c1c9039629524d7cb710b79266e4cd8a09039226ba4cdc1cd0396266a149c1f303de0a4c0dd410f819e043a76cd03518653a1606781329c7f12542f7860320ba42820a4c4c3029138562a88c9288ab107c22a4e11873a0dea6fec32508260dba6f2c02f00c936e620f90a69b6f06140a34d7f80d601a46fe4d3b9eba0a0c7d64cdd8b3e1552651c52f0b06155a0dbc1b703d93286213832f0705327667985b48b5b0ca45a9441d883a16b264ac0ed20dd1ace27f8f3709a5077e0ef85bf0d65077e651860483bb012c0ef81dc9927012c0ee4c6983d60752633c5e109aa136419b8b5287a710a41e9471389ee04cc849871298b3012c4e14c3d8c6e12d430c4bd382f201c4062909e97a3168412d4a8d82662a340324bb582ea11f44e04ba988323be25cec40d08fe3be25cdc413064a0db233ac0310ce90c1618683050c690af615e86d697230a041584b8b82860b441624b838072205a15ec6c505791dae077876a857b099c15e4b71992a18125b3c05b00b2178c2ea82a49693016471f45c98a5e017402d85c8966317f42c04b23811a308a58dc5a11a7529d62cf8a74963303045f84b1383ee36e2588c395006a0192581cf7121e9095e12b80b295eb41443924af39cfa36bc08f8ed895d7085c1234aad80de01d42024415882a13243f1401785a201c403980a917a2005a546d0930ca915f62fe857c94eb14cc0e8855694e703640b441bf837e085a534c17920c5292e7ac81f71b492916015813f2171290e0be8c64947b12ac5984295852a179a511c203043927ae79f8e1d04363e024f4c07100e641124e1c075138511c67be8e1504363cc20a0c14108e1279628484d693a700ec55649c5804a30f24e1c32900552706065810e937b0cd41e94691819a2f4c3488c5886fb10b41be4139827205ec07249ad88d605044d68b5309b126b626984d507aa050481b479f8f3e3a124d5c5fd1156179a489c03100c9243626b846c83f307240fc48e5839243ca471d0952151230e15288c181be179a455c26f1155123602d848c915709c401548999ec63cf40fb8dae90bb2b0c8798a408f670234201479f9dc2047c6db448f98ce123a3c6c91509e6244239fcf4f2082365a392c04901f91bde09e84d88a4f17ec29340d781ae03642f346a5855a186a303c0a70162068a2e4c5830bf215f2293c2710541124e15c8f0e891b016405682f5053d11c623584d488cb0b7442e425f88ca097c2518489122111965b58903092e2c52226d0032061112e352852684bf2c7424688e68277113412f813b05da1194303844b08e2230a232c25f02760bb424984650b92137c352c48b171917d621683b88b9314ac5208b6b039e27a2249c25f02760bb42e48493175a137c4ef449385da09b404282d10bd2)) (q (ReplayFast.packedGroup 6 0x1fb424a87f7916e401a24ac7f70942125441b47f7902e122c409448d80b601643fc87f716ce40b42464c3780ba016c02c8c3699f317e430e4c5b896a41fa3fcc0a304c202b402d805905ee341c3fc4c379a763b7a603c1db0e7d26f602d873e83cb01240f248f19e4e185c79848bd86aa36da39cc0e31f5d1c062b287390b7114ce0f88533035e155a2dbc3e30b6d1bfe0388cfa86e30d841af859d1f6d04460ba848102220dc237ec4cb085226f2161c2cf05851aa62f788bc89eb01ac033806d1c1112ae19084aa809f013c47844ab80ae106c859442f8c46179c20bc46b08d200aa072c5e101c9105667c8ec31bee0f9c77542538b42243a128c76312d508260bf8524835b010c0ed416b835a092c104410989560b2a00fc0732055000673f8e7b0002007c1d38e80803f39a46a280bb081e0e1473e851108821c0437e8657003e030c6a280bb00ba015474083a1085e39d47418b1104a6105c57986ef1cf205ec03584270d52399200fc16b02ea05c47198ee11c85000673d83851cee35140008e690176103c1c280c3003e11042868251186e42c40848c5b180e39ca084c06b00ce042473242518a1a030c02a848109ea13cc719913902f6303406480db033a39cc721815104a201a4844401f80aa1c0437f86fd21622aa461b84811c6644e400f80db1c8601a40b886ef04a64344741842b082a39e261bc385179e39d41d68e808003351405d840f1cfa11ec288800108821c0485886571cd230dc5cd80651d0639e45798075085643422dac47d021d10be2b6842f0b6944b605280b108b1449e2798b1ca24b44b430150cb8396432a891c4ef09d62592881c4ef11d1163e2c78fd2a12b13fc26b4e0780d6019c703506fa20607fa7f9c08d0b423b6a717c1cd1c5e1e1a7f8c1cd0f8d16064a08580857b04ac15e493d8c6624f271ac5c120dd351e2c28fb6857b0af417f4b6d9a8e048c71a4a5580de08fa51fc987094225a2491cff31246261c0748a40941b05ec448498594ea2db245cc3a5212922be7f88a10900f012c403449f893e23dc07788ae914f28347f888a6912329540cd46718ce2261407580e9147d19c6480889101de22e2072c0e50ce143e64c384e916f541e62f190f8a0db099c0e68d12a0af178c1388b6c947b129451e4ff19fe2254c076887c9fe303bc07488c6849b09441268f4c9fdb2dfc27689928bb317642e885df0bca06f245ec5f115110b9e0bb82e686e310641b843d187a222f24d6c025135904ee29d813a8fc7104c3f14fdd87be3fc27edc5cd224508ae11590569f8305ec86a4de5816e37925dac12117692ea623d8ba89bdf016c35440178046005a6a6c6371a9935fe0338d7e8303060483c4dc581823fb2522c2d11489230e13888c29b7f0b4c5754d538bf2354a4d6c01113591a460b78690802f003c00b4461895211826ddc26f20d90dee335837b080530e605e8c388a3b02f428e46d5808e1b52087c16d021d2f9620f8be485cf0954173469b899e1a6a3fbc5d70fed2de65bc8def07220e341c48dbe96f32de46dd8397072637126ddcfdb073236ea5bccb791fb91b463688fc0a24717542f185db1e95447e2ce844906aa0ffa88ec0850b42390288bc53b0b15332e0f78ccb0a66155a88ac5f9204e41ac7db51138866088a3a9c3bb0ea60ee2884c5871a2107060f581c0a20f042c6b34feb992e1812627c5a1189d27b624c89ec96f32de47f54b0f8b06213a586cbc30b4e2f1247cc59d07a20d4c20248dd85a2050c7d7459796d6129448844a9895212542cb44a9895212642528b0c8953236c24588dc891f123c2548b0f11f2125c5b044538a3e114a882c0c3034509de13b8332a1ff0b440a190548ab31c942ac426b84d631d23d1c1cd0f4543e60dd82a49e6714a479950eb8b7a193435d50bd839e428e390905b20a341442a04ee3875e11423e3c2670f8d36f66df83e31b793b0e67c8ee29a1301247588360947734247614941866640fa396c0130e5922d64a08a3b01d603bc45a4a3b91fa03a451d4095817a025204ec6e70caa0db404e80649fa30b7456e4675819a19d27bfc047008605a2796c0411e593dde02080909e970ccc1bf4ddf9eee3d2c0fb8dde9e670d1429f4cef8a5e161485e4cad81d22c0a62fc4490fc928d60318db2927b101c2018329016912ae7e882c286030c0467785b8893f127c4bd80e91469127e07580ed1279013e027849f094a12ac5b04b8f80ea10a46564b699e66385a48bc62d0c660c7224fc04f093e2e3a487c449080d127e027849f16d123c647889171202121c4874af395e6317c71981251ab5317e09181211a8923c64788ff711f123c624e8c5e91db23a4476849d11e132562eb85e505452de66f783951b8d29de2fd8c29054529be02d90ea8f67167c2ad468d819e1a32349ca6f09d629da347c265192a1d3c80445ff8bfe428c5bc42e98b421eca001c40f01720f8c26481330d261a3c1748663078a000c03e4f339efe086c79941099bc202fe05f8108a1ef0fbc04a50ed8a2e0fc2875c1af190543a61c2866aa1c7147c26050e1836e41ac12341bb837607ba3a1c40d070e1d0a869c0c5084a434a86fc5a104b9436e06390e8826f0adc09b450b8986142a81ec113207a2e6a86cd00d0afe0b2a86bc3a510bd410e137904320d9378e208825521690a5613880df0529) (ReplayFast.packedGroup 6 0x31623a6c00121b51d2e00089aa8e6f000462945078002141a12bc00104ad1c560008bd28e0b0004658468780022912334c0011385082e000820a8c97000445544438002110a139c00104e517b600090b88b93000462b45638002346a296c0011a4113de0008cbc894f0004609444f8002312a04fc001013d03e600080f881670004059436d8002113a015c00100550a9607780eb115109661a288d884a7313c09d40af89da02ba11ac5a118e10766022873683ab16840468246818f3fa47f084c91e3102be27589628147083c04680a306560cd461140a380020b44522802b058229ca02ec00119b63174107841680b705e40ad819a80b30a340db4039804a083c534401d83d62a0200dc0c7215900664608116801b36f469a4001a0fe006c00e800100b601640ea82ab001a1dbc3c284a714fe1dcc00c803908fe3aac0e687890b123b0201cc001003a0754155800d20fe129c53f87730072016c6b285891ee5006600d801d00ba016c78f81cd0f1216247b5400d801a000400c80fd007241fc00d80af032e1d9c051403983aa00e4000801d055600640068c5b0c2e1de440987d917061fb407e80ed02162d220eac1d50f2613dc83f41d58072007462d82590ef1006e000801d0c72006a0a3c52d0ac5049e6478dea815f000402c831515e502b67e18f630ac23f5200ec01d1986000427687a5032e41fa00dc00d0036051c0ea401d803a41fa051c05b020d0076056801d0146049c3b340a381460974093801b001a075400c879501ee1e640e48e46803b007400080af0cd2016c02c81d90b8617442e583090551076600080ad0b3e065c3dd87b71eae1e620a3c00105a619a4006801b185a1ed2057c01d000218ec334805b001a006c0a381d905a618d42cf80af180d0766051805b001a006c12e81d50e7d051e02d80590ba2172c15240af96ce02bc02e805b046a16cc79f8b310b15007600e80ad0f3a049e0cb8000815b0764158812706da02b43c487911eae1dba056c12703b20004129836d001a00640a880f71be602b418a8e46815b0034000801902a203dc33480a300b602b404885a10b862f240fb8c14815b000400c8151015a016c02c85c90c96051c63b826d05d608a47d485ec8c97000400d8f45042e0c5411f45c980020b4c334805b00b2170c12485d10b9644821b6c0010cd241da0ecc1d904a7049c00d800d185a0004334907103b5076600e81d909da1fba0ecc9bd00b6000402c830b053d049e0a8876702a2028c12e805b0032003400d81d501ee041e72b8d2f1a8500765c880a300b601642e487930a2e007442b810b1d6e356c0fb8ec71d5e3b7412e8233075e0eb41298df11dae3b4c1f38830803b121480383850002028c02d8059003a042c75b8d5b1dba07dc1d783ad1d8e3abc0cb8ed71da6097411982531be20f9c0ec401d8eae1a1c3a787050a1a017402c88370c960db4083801d1daa0a0c38a4107820e049a1b6c00101d6065c3d8401d8a1a000400c800d06da007473f4715800230dc18590208c97017402d80591d6e3d746c28f65020e047c1b6c41906d917263c984f78002003402c8af30032007212cccc30072205c00080a300ba016400c800d01fa1f6483f8af301da065c1e4864a803b065c07b4001800213dc887801c83b3209427687a6803b076400e4113a18e39ba00ec01d02261eac6d041138f56172200ec1d92182172486080591ab2430402d8d83015a076412c90c10146066c0ad8151003a13dc000805d1b3635ac23f81130502079c159858710a5044e067816d00ba366c01c8113207a19ec61d90930266130c73542598f26016443387152182096238ac125024607dc715425980b236220ecc01b003a00340ed84f70002162415a401da0fe1eac01c805d00b200740ec8d591f9a366a0eccda1003b00743c980010cd2006400d81d904b2047c2e48e6f22b230cc17f82b484b3016476641d9803a1e4c09181250002016400d85c91c621c54619401d83b21d340518259015a006c0cd801d0e06058c2e482111a6117263c9805b0b92048c79881f71ea9172602d80591d5a16c60fb8eb483b31d3405182590f2600e402c800d0036076440d81cb1aea3ab40918f30803b02b4051819b0e9a09643c98059001a006c3a5801d05a21cdc10a80939a6211c40918a3a803b1d2c000874d014609643c98669015e016400e800d00360ad42e48e8f0b3a024c1ea82110b6220845fd8d3089ef006c00684f700b6028c12c81d51df113de00084f70e2b0ad433480ad0146068c17f819a89ef016c0518261203a3be2231c2d11ca50db626f84f70e2a42c45e7836d08c611e23bfc601056917b62c58ef8892b17b42d38fea891b0b5c04685a104910bfe16b859f1d1d026604c8064800300043bf8001091a20343c887850bde122c7434001892a123440680ad00ba016400c800d05fe03f4579908321aa145c00087e710ae03b4325ce331cee120473f400180b2003400c80fd15e6145c02d87d70c9603b472c84eb0001192e02c805b0c951f5e02c800d003203f457984850fed0bfe406805b00b2006400687f90fb603f45798485106e40243ac86dd05fe0b6c14f87ef1dd2042c6ad81f71d6d192e3eb87e1053e402416d864a8ff31234423449580b2016c3fc829f05b6203424688230072205c24a8c4c8ff312344118039101a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16147e54ad3a2261aea16ecac505ba0da456949279272249c842894a96932cec79b8b14967b18243aa864d16ae21245ad4b338c121d5432689d49497292c79a4b3189de254a597c443080d2c8639b842e961301cc03780a120c105ae85f816a8a27144c6cd4ae7924e13ac4924abb86a61572534cf7f1f5d275e4eb84e7139108ce021823281cb178c07247538416100a2fac5f50ea50cb67bb8f2d014e2b9a0d4c32d035122ae45590f8882b29a4276841493ab256c2dc4929925213b427189d49253249c26f8928957313ac55d49cb89be272a433c867164d105626f898e801b2ae4006811f0829096646d825911c12c1e104819a95f319a4201498989be13b44c44af192b613947fd908a92b735845c248a5914a0902357c6af12b52bbe31b861c95d3188c31a4ae787060eca54ed11b17491a9e2d38bba879b1a9c26a4339879a0ce2260c59309822a72513cea3144e3762572c07904452b7e2648dd09573338464c8e88954b2a9455c83970726375255ccdc307323f92555c02706c12a967f38ffd072a376240cc43910312a7624d8fd294f729ec6c24a93846a164a548c63919f12a067b181231d6d29ee7ae838f1ec129e67aa8ecf1e6129de2a88c9294e73e1c7c2838b1b2d20f658f912716491b46018802f1bc116566c98ddb0b2a373a0f1c6d103c620f46d64a6d8b0634420f1c1e3070e369a534c98709c62dca532c92709de2722402c2091009298e0a19095089d27364a384ed1481256e4ad84e315c925864b084ed15d90f4613683d10c9506f60de81d48eaf123468e87e505d206c4039804b06521d5c3438eb8935b1124753498394fa13b44a748c1935a13ac2728b4e8d5f13b4460445d93062dbc35741ab98861174620824f0355269627284eb139926864d084e5134925762738ab09183137c4ae47f7918210022aec59d1dea1572245c8850916221a159c59705661fdc6ca8a628fef0acc53287f711a929961598a5b0be2180c3a7905b05663a545c24a15839a33a2159cd950565211e21a881885670acc53247efa10a24ba159c7f70566235a3c4c5510fc91a3e84289e085671fdc3c485f10c061d54370860105661a3c12d87ef0aca180450c8f8d1f22161425e47ef8be2180c3a7905b04ca428474a89ba8d1f287430087890566180434784bd108e2bc2347c5f10c061d5437085650d1e167c3a7905b0fdd1a3e574868f15dd27b6860848c8f1327b42f886030eb21b74181878893db1fdc2f886030e9e1c8424189ed039a28524f6c7f713d929865208a3b89d628c24f6c7890be2180c3a787211a5a0cec24181c30a561cc482d8a3b0c8207344f647898f122b9a522c7e50cd20ba250ac93309da285251dca3b137e421450b4a3b8906284e0e681cb133927b650984eb142926b659b84e716ed24d627184e112ed1e262f886030e9e416c4698e95142d0a9615287891269220e2768882908f0f844f641398232437406e813880bb33f402e45c98536172200ec537003918a601389ac853714c442342478c52189c14d8246945b0aac53b46a58c6e1a92389c1710e2523262c191148ceb049433a44fb883213ea001c171000517ce05e8f0e828f17cc0a3464183aa190459144a5945a122c25288c8945b231c24c8ab891d30d0c1a088e8809b02240264a27823e3bda512cb7f09ca2ec250fc97909c62d7a4e1ca7909ca2a424c1cb6f16e91ce631385e701ae1ce249bc8fb09da222a40dc4eb103508ce1198c78910713ac441425184a213bc2718b2e901b270c84f880c91b3236449c84eb126d236627684ef14551f6e3ed898309d625d23edc4ed09de2cda128c7630fb609423f7cf2b1a8d127609f802a8923124424e8ff68fdb23643f747b78f6e1fb45a6497f9dde36e41db47ef8fde25fa4e1d09f130126564ca84ed170126f684b8a2c935729c42758a7c930b2d542758b7e8d27261434949919526139453d498589ce1394536497b95f213945764973952a127453e496392b2261c275897692b313b42778b3a92932b7c27684eb12b1236627684eb12e1230600a808e9027204c53684ef1295204e27684eb12911fd63fa881287830f0410180791c1122ae27684e5132122a62f8826501da12946784867867e2d5242bc4eb09c22752429c2d70fe1166686185992049211e1a98db68547037c15148378a5e409c193909a906309b487f48258c764042411c41709a50ec61aa8449223e41241d84559a2161562410c6230fe1036606c87248ef3167c3bc481b893a2cf240bc0a70ea512465bd849116d5204e68c83ba901b13ac4b947f9988e118a3f7c4ef166506ee64a81ba8fdb13ac5ba47e785de02ca3f0c241035a09123edc4e112f5165e2cb848b0932240a3ecc42112811f5e61482a88f7707ac2be47b789ce139459947b585d21f9402590ce815f02bc8918b068f632c842738b088f573d5c52d47a79556139c55247a5962a13b44b442dd85ba298416e8fd115390b7655782dd14d51e7605380b103351e660e481cb144d1e5629487a2801b003469c83df07ce34da3c9ca6902d11e4651284e7143d075616b81d48b0317842f285808f130a947cf4785811e100200fc10b1dcd0006000801e8dff000437f442f800210ba20bc001082d039600080e48dab000436a4779800226123b9c00120ad1dbe0008b8e8ecf000464147578002) (ReplayFast.packedGroup 6 0xe40ab8522807302342cf8403037e338c5c1805d084e10ac4d687e5031e17ac16b8193007208942a8854b19e6347409a87571d7213e417f82f70146148415a874b0df61d847ec4225832627b201cc08d0b3e100c0df8ce3170601741e782d717f640dc47081d5007205a202ec195031e0b5c2cf85eb186a2ba428d814100ba2fec6b941bf8326181c112808d05ae17ac0df863d223a404c4108ad117b6009c07ec0fd0f2506fe0c98607044a0de414d81be844b0ba40628854837f418c11281930c0e06fc05a43798326162471e878913d908960c98bfb13d906fe0c98607063e05020c9c225037e0de42a88b230fca107c0c9818d0165155e3128e5b20c90de6246859f0bd6055c5f641bf844a023416b859f14ea0a6c1bc81bf002236fc2ab830d0d0d089603a80a10156065c42a41bf8bd6167c0df8d1d029a2fb20dfc08d0536074c53a859f044a06fa42ac2e916460d5422c41bf8bd604d40df83050d0d0af615e80e710aa43d215ec08d05ae0af40b4444388860ba2569d08503922b4a2a1c0ed0a8530ce7268e60984b15441ae45b18b6229e24e7ca2f0392273a504c4cf07a517d625a8d4d089217d22c7c4c30a05126e24d84b70b1d27de4fb8a09039a269a4fbca0913ed2aee3008abb010527d62fc89f4984714bc2c185f920d6426a0fcc1e703f2421260ec5fd0a5e0a6c6db835b213631a41b84c15839210de511843711c9304e1c786d094cf125c5334c0782ca0b625fdc1d303a200aa5f9c0cb18492f4e15685fb05691b463688064976f09cc1654a17817a3ce2509c05700da104c85a46e387ce0d2e1c3834a8a931524426434b8cc21b8c85883210e860d2c2af9116937f284c50b81c9137d2e462c18f3c947327640e48a38971f021483a4b8380de01d42014b7b9b5636c42648d6c953b2a745cb4b778b3a35225bac2d516df18ec62a4b6d839e099c6e445678a52159a5b3cb5f194a183a5afc40b07be1c6a5a7c6df0c1d2d260358cf6800f19e437284810832001c4144a69847629a2589c1251626048c71645b18a2611fc75685b11ab12cf67338d93023e3b12599cc851de51e7e3cf8b6d024a04846ae4aef9ce2289c09081251acd290e521900c955700445554aeb8c0e38f2573c5fb15dd2b066b68f15071e3c4a52ace191a660e3c70d4a5380a2015c6d44a3d91ce24741b48910945b05ec46548b18bae22c2439c0730fe621ca4fac5830c35013e0cb804e841f083c0e045c98b5e046a1bcca750056074c2e4433986f20ce24f9c62304690a8e15185e693bf17ec31b861a93bb3284361906907fd275e7ed90690aa90d4e1a9835b0c9524b64ef80ef125926ae246833b17d21f924d2c1cb039a26820ddc5fb0bd206ec14f4527934a149a44ac1cb039a225229cc0190a72045a4b9c26d05d628b47a2496f990a0f624a8c245049206c44b7491785aa0a7c48b8c6f02ba0912293c527218923a65db84e5170d232e61483cc916317842f281868dd31ba423c437b8cd60dec20244c18656432222dc9f509ca2782011d0cd14a5003e007802306c22ab21abc07314a9077e09582b28113022469e413f827e4112095c8e905aa077c142818d1162168404689510c0214ec15884c112e61d3c095831b21c2095c22d874d08860ba421382131356404c2c58ce482570a14046853b1a3a123410081c3109a23bc0d8910b005605a41ab812b1fe62f8c46549738c1218142f8897291971c84362848314b6394415f88cb1581238675887251db51d36872874d194e0ba2458c95111c2139445849cb8ba635ea4d5c1571e7522c65208f7d13c1077e41181c312a226ac0ef88b0935718243a7905b1046070c4d5872120a126ae4de8951832e23a2477c0291b1d23b63008a3d11d923864708a528117022c1b048e99eae27320d5c3bd035523867be89f49107220c8818884914f23bc47d833f11c109664748258838314dc0e040a380e6028a452c151114d1dce13787729047208c04189848f671ecc411cf5714c11ece04187ec86570d141a08b14859f1edc7ab89bc84a30b545744083859e272429788230f66167c6a389ab04a217ac04182d712c5020e6af8aeb008a0cac45282410106098246ccab109da2542410c2d710410b3e4e4852f10461ecc2cf8d4704a217f44d585eb0c4a09b41678bf3008a430412448239392208c2c289ab0c02096c418c2b51f21208e4d589c90c0212a4304874f20b61d5432682510bd614bc15a844d1046188c2fe826d030e258c0f588308b03029c60e858090af215c46c4823969213ac5188ab711ca2742334c66910451f5e13687d7058927262cb8b3309d62cf2444c2b51fa5127e24f88888bb717842ed9078935725f40cb8962934b05ec14f432b9abe0d7c10b832b1901070613781c08aaf17ac2ab85db0c6925be17582168d8321e47374251935609442f586c10b3e25bc1598157104a2d1a4b7c6c112fa188c2cf85eb0b860aca493c9a513ad1b0653085f10d82274427589e0924b137c4f048d9939627223b5c9dd09ca27ca3b1c1e71701094640982b311b217c413286050e9e416c4b7863b0ec61dac27782512142188c41d89c88ed71d8c159896f0c7617c4302874f20b617ac49382d30b3e2ba4128476392de17c4302874f20b6236413282b30ed617ac27587632142188c838892494cb29942768ae6969b)) (q (ReplayFast.packedGroup 6 0x47b083af00b608cc79f405b80023d8401e81631cb236140928f63075e3e42029c03d02c639640008f610a3e3d8c0928d84807b00047b082bd1b0a00f40ce851f1ec62a0409281651cb100f66c2817b00b63ada000c2bd00a6059c0cd81a300a600040c88d85007a41cc7fa8e590022047c08b8eb6807b323464582bd0002014c0d181910c7608ec01e82390e7d068e15e8053033a059e0bd8eb70002361402dc11f00b5014e0298f5d081a015c0008435057a322c646815102c6057472c8eff019a361453d811f024a3adc7b1817b034a068c115824d1eca059c86e85270975059e126817b02ce10d4606830d022e050441e83b5054e1cfa126c17b227e037c46585028457361405d8c8b191a09341828bed1eb22fdc7a68f910e7e1544115424d808a0af412641a58002058c72c8d85024a3d8c0b382bd191632342908635034a3d6c022824d8e460ff463d873e834b00040ae8eff02c639646c281251ec6145c7b285210a1a06947af84c916cd069664680011916059c31a8d850176058c72c815d1dfe03340a880531eba103402b83f519ea29a47a6873f17ee2f647ac418d885616a47b4416580820692029c00100a6016e1e58e5880a736140298f5b023e049475b8f6302f6016c080c3a71ecd016e6148eff1916437464688b1072a19ac5e58f5f085a3d9426d84c9163d014e0008c8b191a0f2c72c811f024a3adc7b1817b05ee0e7c86e88b120d2000e81c8f668003000418c8eb71b0a047c72c8f4f01f606348604001863200045408d84800309347ad8f4f06323adc0298e0101720af46458c8d1b0a047c72c804917b23d64000819b220a016c0a881650a2e148477f86351eca033c207800317ee3d7c7a68329045217b483a4001849a3d6c18c8eb71b0a047c72c80490002065c08040019e9e0c6c18c8eb719160af41268f5b1b0a047c72c8bd91eb205cc0298e01017232340ce815102b6404477f80cf00023d942078bf71e9a08a45c740018172019c15e8c0b1eba10345fb8f4d00021dbc7b48f5f04aa44ac6484319849a3d6c6458c8d226e39646c2812506323d8c7b384bd02f6045c013801121ba182c461854706c10c6689b8e59049a3d6c0928f6306270eb47b342c79ec62a0409291371cb1093670083e7067610d47a7824d17b20b1c860424d9b0a01445ec831d21820c4c18d8219181e19747ac8319191632341bc824d045218d21bccf590172019c377817302de051218ec2bd04b90b1e7ac807100e601d41638eff1e9a100415c87fc863310442078f690e0a3d9217bc0dd22710ba61d08f66857b030c7a74257a26e3ada0dec55110c5051677f8c291d6d017683389c508d9008e02e82191156021402e908b0046305456684e5158504f6168826d0286118c82282db040234aa044c42f20ea070202ec2e900ba17fc04488ab057a116c0c9814508b9017645583790112405415e845b011a16840c982d513ca04f42e7862b0ba2172c02e83151a3a12344a88c6f109a06346fc405d811a168416a818d037a095c1e7805d079906f64a8831c827b22ac1bc8089202a188c15e845b0b420b54574813d0bc217540de9035042e0c6c68e413d9156022422d82bd0b4202341bc82d515d20c644f2901505ee064c174813d01620f3c221849b06f617f4237413d9156022422d82bd0b420de416a8ae9063204f423285a1202a188c0c6830517da28b448b83cc88cb168416a8ae90c4602342688169060a0c6489b8c94827b279422d82bd011222ac23285d70bca11ac248848d027a095a248c2bd08b622ac591862301121d9c0d8813d04ae3472232c4d30dee14221bcc08911560af422d819305d2289409588e885d30de415e80890c7217a445582d50b32188c27c89f1223a0ba43b589a104ce26946894379857a02244f988e2857b022449383790d262d1c31188ab05aa0af431c87f10f6e1a1c4604379968e188c45582d5057a18e43f887b7118225cc2a5906d13790af682783790e9e416c23282bd0a9511965a388ab202a04ac34987b70106070c35a89bc86f3413c30286090bde23b440d84e716c10b3e0b482011d650af64de90f30386020c1674089811223a415e897a828b3d5c0a242bd8922365209ec8ab06f22c8a044c08908b5028e30b8fa08113238c31185e911560b5c4be803913ca02240a18be30eae17ec13689ed208a23bc4268f7f01461b52044c8e3115625f44f285a100720b5c4f688ef109a0af40158f7f011204f406281a2857b22ac4be803913ca27b447781c3057a188c2f481b1036a06bc0d98d1d19e6444417a82f71aa62bc423285fb0a720aa2232c9c30e6a264215ec8ab12fa27b445589e505021d5c15e81c3159a25ec23280228eaf00e416b814313da290c4778f7f04e50af62728281115642bc011897b057a2b0a3a6c5410a7e070c4d54687a17626f22a5c54b15722aca2a5c4e512b90de6455808d05ae04f40b4831f02821c9217bc74d091a423468e42e9936613944da42a5a17a3d22112c5f9097906fe0ab87f0826b17e430c40fd854a236c4b280e9144103e62cf81570bd618d407c80390b3e3edc53a82d3116a223c2d381ef1bbe327477c40f9807203ec2cf8fb71caa35540fb8ccb1cc5017617480f909a500e604682d70b3e17ac0df80390052009c00a88f9148a148c31280fc807306fc16b859f0bd6) (ReplayFast.packedGroup 6 0x1bfa048c387081a016e41484810d0244d45e7400780a600ec72c800100b6380418d8f5d01223d8407980b902a63bfc6c28a7b0da2194c6148eb7000e43b47b2409180a6107c1d4831880b7014c1898c6280a702447b280db1dfe05dc7008f63077a0af46c2805b1ec23d3c20f83ef028a08cc7ae839100a60544807823a80a711ec01d8e59000237143d98f5b08ea014c5d4409182ee380415e8c8b191a02441fa80f5011a0f5a07ac03b02ee380404883f31eb60af472c80db1dfe03341ee83ef1ec203d404783f519163234428851b004503d601d8e591ec611d401f83930002010c6c28f1d16221954321907b069a073407a4091812200545a940918b5a3d6c37e84290076396406d8eff019a05dc7008f6300020af46458c8d012205443ae867305ca0b8c3148c67098604cc0b6816f1d6e3d6414c81188303146422b40db83ba3d9406d8151098a009c34d40db83423d847b181771c0207747b28429099e3a947ad803b1cb2000406d8eb701961d7433986e5173a3a647ae40db83ba3d940c284cf085201d415e80db030206243f390c483bb0ef40d08f6100b7361405d805a83430af40bb8e0107de107c15b817702ba38020bbcf6300ea00ec72c80011b0a02dc0ee8f5d072237940bb8eff02a619d415380f304ae3d6a0bbc3bd02ee3d942679019034107761de81771eca36140ee8e991dfd0776197803b1cb2054c8748322834300ec72c815901e505de6c280b700b5056e1d28f6680b73d8c7af803b1cb23614018800100b63d841cc80650cb219fc0ad85111ebe00ec72c8001084e3d7423d8473095d056e7b1805b1ec236141cc80010076396401880650ca619e45da8eb700ea0af4102405b9ec6361415e841f02b6115c01d8e590062000415e8c8b191a0f741f783eb07da38047ad8397034a05440a98eff00b606820adcd85057a056c5f2839d02ee3d720adcf630076396401880011eb60e5c03286530dca2ea47ae8145865e435c7b341318aee0192079c03b1cb205140798f610076396401b800102623d8c0ad8329063a36140d2871907ba08641b0825d009607741af855107710d8601d8e59006e00047b081311ec6056c18e8d85034a0f74777425d84320af412e873e863b0e348748f5c82b704c47b18f610076396401b80011ebe0f8c6c28399034904c60798f61017200ec72c8037000236140988f5f07c632440d28661070a29ec33b832718163d9c0788f6502b6201c1bf903f096e3c7439f8583039a08346798a9d13e60d72098cd8501e63d8405c803b1cb200dc03b800106363d7453d8c13034a194c1ee8679087604c47b288291d6e44e461480df09aa41f2098c03b000202e403b831b1eba304c32d8699081a0ca403a851702620fc418e40f39ec200ec72c803700023d6c4e986610cee0d2423b80f2869300ec72c8145819603340a2432380ea00ec72c8037000237940d283dd2036282418ec4c3054e3bfa18dc39f0cd50c661f58452854f00ec72c8153019a194c17282a702650b7e01d8e591dfe054c6c280b700020af47ad88430cea3d847b1841f058f147c22b42a782e205bc7b28f5908520a9a15bc091002a0f5212bc4c30a0905de20f850d00ea147c12b81771eb20a9e27b8f4e84af3d8c27d8db91eb508ee01d8e59019a1064000847b0e26130c2828f5b17521cbc3ae415b9ece056c4038f61064e0ba43358f5f047641a415e8c8b191a3d3c12b82a706ba020c2c18b5c854f437c1bd425799122fc211dc3dd07c60d7c0228e0082b7056c7ad850d1ec2361400081a31ebe08e6080866a83472c448b48b5e82b700ec72c815b1d6e032c7ad8f611ec60e4c23a850d0002361458881a30caa196432d83bb20f619fc34c80f509662d7c7af8ca10b0a3d5c47d415b82f63d6c7b0850d0002322c6468d851622068c32d83bb0d322d7c7af8ca10ae215a400c413188520f4c75283dd1c0202e4220403b81f600ec0b18e00807700ec7ad81510046056c0c781971dfe095c000816d0262146428f8f651ec616d433d90931d0a130c26485051ebd04c66c280b700a2019c7b08f670262043c206840b1eba3d7c1d0866a82633d846c280b7000219743298c911bca3d7c1c2866b14f5043e0b680010cf20b94377867d02620b7c14082b705e23d6201dc03b016e3612067c42121f900ee01d8f63004605440008d851086147c7b0403b84ae043c23f847d1eba3d940ad842d0076054477f816d019e08e41ee807d0cba0b9409984c3078508e677f80cf02da00ec0a883e900fa197417281330986406c2638f5e821f008c01d81510002043c3758663047201f47ae83dd07ca3d7c80d84c302b63bfc0b6868c821f000481d810f02b63bfa11ccb9d17523d8428c8f64834b379405b8be083470004588865b0d322d7c3358f5e83272c441ef8323069219520b3c0010a061e347b241658846115a029c70f096100f61c8847f005f15dc6f240019b0a0b1c0008f6100a60af40008f610a3e00bc896819c805f00047b0851f007a38046c2802f016e0af4646815102ca2bac22c84510812108420f842507ba3d747af807d064a197436f83c71ece34545c78193152505960008f6100a70ebc7b3403d9b0a00047b0805307f600f40b18e591916323408f81251d6e3d8c7e0805b97da3d3a029c05300023d84228803d02c639646c281251ec6))) (q (q (ReplayFast.packedGroup 6 0x3d6663847881e7247c2d3891c81e3160c09a40db896a008a06aca7f0045034607e88b506d222b2066c231037d032e52a8ac102a63a4a05fc7e72009027686589f90392295a028c89500a102668808b9f0271024607580e9140502062ce86230bd600e4042882505da0aca020c04101aa058407b405b85ae023416781d480a72a642d38a9a807f167c3ba8ca31192012c8ad403b8b4e1c02019c3a120d100c60188033007e07340294033807e00ec12d805b01020e1401d803f0bde26bc7f584110c0a1d3c12d82b5112a3e442c583ad074e157c6cb8f851f0e294c019853d06420dbc37381cd0396071c3e0863f020a119c763874718520344786408184b6164c418405b856a225424c8f8c80a7072c4d1403f84b600fc0eb82b51e4e01446cb8123024a3b1c89b8e6880a322840e488b2807f00ec30487590dba00c418189be8063075c018403b83ae27dc018c25b056a3c9a017c16f1fc5002e3a58e9a800f01bc0398cd916d21f4a001c76314f90006001800b00020ba47ad4001805e3d8c0018385007639646c280310016001c7af800108ea064c0ad8f60805f000c080800a8007014401f8f61005e000c7ad8d85057a0e5c5648f6280a30004473403f800e3d7c0018f5b1b0a00041ca8b110346194c32a850d0dbe014c30791271ec900be0018f5b1b0a002c0038f5f000210842168f611eca0e5458881a3163a194c2798b4e8007002c193903f213241a46458c8d069200bc17b83e11162000a017c00b085a3d947088f610812157c75b803f005e3d3a01fcd8501763da40038f5f00da3d3468a824f1c761a2c20e402f801610b47b28eb702ea361405d8f69016201440038f5f00da00ec72c8001005e194c32b867905ca378c5f98f5905020c2c0c182f1026e3bfa017c00b085a3d9475b81751b0a02ec01d8e5900620144000891317b23d6412a8439041a02fc10c80811c01002e048805b02a2002c0bd8f5d0076396415e8c8b191a3614018802f070a0e4468b8f631ece147c86a90d31df60bec7b4803f0132380404e83dd07ee01f41268169060a19747b28c7d1eb21b2c14082e6813b02446c2802f1eba0e447b18f670a3e3b8a04cc51f07f23b8a01fc0b71c020fe4228402f80763964018809100b6054401f80071ebe3d74192805700da00046458c8d005e0274700907b02ba3bfc066863f01e23d3c0e28b191e3a010c121409194f63d8407a80071ebe00fc7ae8b9b226a196c048405b807e3d740038f5f00763964000805b1ec2361453d8031017604c202dc00b07c2016c28f800b1916323404c405b801605ec15e819c807f016c01f800b02f6322c64690dd013322c401d8f6302f6001c72c8001057a066c86e8c291e8a416477f84d90ce2122c225812f0949016e01f800b000e3d7c01d8e5900020af489c8c2901be0f2477f8f6509b6132424f403f801605ec0038f5f0076396400081511b0a00c401f9139069230a406f8eff00b6145c28f8f651ec229ec0b884c901762a3201fc00b1eba3d8c23d8f65007e004489f403f9ec6002c0bd803f0132437457384608133123c7b1403f9eba3d8c23d8f65001605ec6458c8d007e437461488b100b70f340b3403f82a2002c0bd8c8b191a146428d811701e60ecc0138e010be621441fe8362807b0b0410b400b9d6e3d740038f5f007639640008d85006200fc00580991735002e01f803b1cb23614018803d1d6e032c0038f5f1eba0c94209805700da00041c28a7b07223d8c7b390d31ed219b47b281751052002c33d8681034e2aa489a83c706e634542d5828f016e3d3c7008227042100fe01f8d85007a3adc7ae848108fe3d947b1805b070a19b453d405b8a2e05fc01d8e590062001c7af8f5d064a104c000805b1ec202ec03286530dca1b7c6fe87e3021e0f1a02dcf5d000e3d7c000901901b6130c1fc87e31c021be432b8de4807f00ec72c8d851d6e032c0038f5f1eba104c0008f5b1a2e016c01f8f6508fe05fc7b18517026630047b0413382fe001c7af841300022c4405d865318561b7c7ee860f021f169c26190e71ed1036e28b82bd02c900f601d8e591d6e032c0038f5f1eba104c00082bd07ba036c7b0803d1eb6345c02d8f650846060201fc03f179e026637591352076196c04c89c0807b3adc06d8f6107ba3d740878e011b0a001c7af8001026600f47b1410f9d6e036c7b08c8b191a043c7a7413387522fd2087c04504862c6206dc3dd000e3d7c15e83e307be38047ad80451872334428e81511dfe036c07ac0bb1b09036e0b6803b1cb2032c7ae80071ebe036c33d909d2126284c09984c91eca05fc25384311ed2093c7a782271e99036e21a803b1cb2032c0038f5f1eba104c02b806d000220a47b2817f1b0a29ec01880650456043c32940918076396400089131b09014e554858f0c1d001e02982bd01223804003841f07de0b1a003c0531ec2001c11c8f5c816b130c05a40078002001c7ad8d851622194c372865701760144029874301b63adc614817b1dfe01a407a81711eca10a41df40f5881a01d415e90b5031a02ca06dc3490002001c7ad8d851622194c33c82bd10521dbc7b24091800e02441c2866b1a2d024601d80071cb2024477f81531b0a3d6c01f8001034a0f7416f40918e2a014c6148eb721da3d9401d8e590196001c7ad8001057a3d840488f5d084e) (ReplayFast.packedGroup 6 0x1cb438881f10b623be409090d70d99064e82c863907c229fc0c981f3034a076e0908383088e1b320d2c05311de0bc20c9ca7f00a641640f9831501d60f8408ec5b120b2014c1888309023a064408588ef175e0db41d9410ba0b218e402980eb00460f84188810b01e2064c2ce8c5513ba07d2085c2cf00a6069445d905901d6008c1f08199062a08140ed82f1036e065c0858a7f03e226a4009808f0125042e103810b14ce2802085c10b1d59081e4cd8dcd0f32267a0d9c1571d1d0696102905901d6008c1f081db036609741038a7f1a9a11240cc8227034a32845e38015069e1e120d2c0fb034a31aa103c20704ba06cc01181db20b203ac1f080fb034a02746354227839a0c3c2768a38840f0974011866b040e1b342168ad503321fac3fb420780a609740d9802303b6416431c83e10bd21b0c42f85f90e3a055c199861904c6081c1788051126e09e435d86cf11ce228c68984f111fd06ce82c863901d6008c1f085e901e2064c2ce89dd03ea2094029802303b603ec2ce8639032603ac07889dd0bd207d418b825f03663cc20edc0eb0c7241640eb89c501e2064c2ce811913ba076c0fac6670c8a11fc32441db80a616742f48d4a8367072436040d19f4639c457780d0834b37d404890bb111d04862168bc70b0e1c5a089c0fb221627140ab9012820b08f442840ef8216266a075c0ef0c7217e430c858720b22c740758113039a041403188bf04ca09e435d86cf0a8a0d0c47a410581d6044c16780ef0c7217e430c858304ba416408281d7039a34fc04882b710f10416102905904ba03bc31c85f90c3203ac0898587163a041429590bb0f460b7c45f4105950e04145a14113859e03ac07786390bf218642c38b1d0b060974484898b00c603a431c85f90c32160c4848587163a35442518b6281d7097407d80eb01de18e42fc86190b0e2c7445d806314661c2c6a840eb84ba24ec07588ba81df03bc82c805304ba06940d981c303b6079c4268119107e1c440fa822702420c540894227834a416417641f581de416412e81a50366070c0ed81e7109a046441f87111a82397c716812305d9076e50288bf05be09ac54140ef81de0a9a0d9c25d01f64164029825d034a0bb418a81b312760b94075c0eb146506ce82c805304ba06cc07781a507c20bb418481db062207d44c58a83167e03a40f387711bc21aec03c86e113c607cc60b82c083eb07d475f894c83eb14a407487a283b726345238a85172603a40e68e2b1c960a0c0f98e44834b41641f082bd0c72162430c85d5034a41640298f3d044e097407d81b3062a07d417841a5a0b2014c0d289c50232097415e858901de06cc18a81da844f22ec12b890a83b703ec7388e1715de21e4443807911d5069631c82bd0b1209f430c40ef857a18e40778589034a1862077c0ef03ae097438881b592460b9a077d05907c241640f980ee83670af412e863920b206d40f981b2836b162430c8d0b0baa22f43fa859f1e7a22e440b8f3883670974113871103ae213447789430086076c0d981b5142e014c82c811904ba17a44f9846d05da2bbc30689230a1e179a113c25d044e0ba4077c25d00a6416407d82f1117622fc443890b121223d40f381cd01de3912178c31504610ba682c811921ba00440528205011d089e82c83e104ba30e402982bd04ba4164174831514f2089c176c8bb117e242c75f890885d31c7419642e78a1e08d2172c1f3020d044e092811281231adc048894b01da24c2163c54f0b190af64888b1d057a097482c8063058e0b7c0f3905903e604866c3812107c2355a16fca0501d22532167c25d01f50b1e58e806304ba03ec12f8d50858318e43f8856517290af658e825d1216018c523890b131a03a458e80fb16ca128c6a842b784ca04da153cb4109d62d9211dc1cd04750a6e37d906915490a660e4906f04fd09760cb802283eb07d404989e684af22fc0fc889e823b42dc08e405380a6416450582571522416412e428f909a442a029c25720b22a4412e86392046416454482990b1229ac14782570c72416454490230b1229ac1b48a9100a50a6682c8a9704ae093c3ca428f891229f2029cfc31952014c7ea427d8ba620ea12ec1e703e6000212bc023032e2a444ca424f804609360cb89228487358c6eb84811b8d08ee0e489e284732dac2758b448467262450f4231844e29e2115c879020d089e5898d88841b120c52d41a1834205743ce41d5914617a431b8c4f11ce0834809810f03aa3fc43c3839521d50836002810e840b16840ab8c7083bb1c7c358856683ab231c276887c838f1ae43a88d2504f100fe01f8ca2838b1c840e68364837f37d41c28341068609644b580e91455064e2c48192834b175445e41a182f2129a0cec6230aad064e53f85f4817302e4648405580aa2d220c6c535067105de2ea81768183030487b41898a6e1eea0c2c52f1721060e319873883032ab4597417b8bd62c820bbc5cd0bb505d667e866882e3012c53b416f8b063f2a01fc58318460a6c01f906682cf0b444f4849d20a9059607d8e8082c3018c6c5415b86a2340a0a9c6110fad05167688da3023e39c209cccf317b904de0e4906f214104d60e6827d0a8904ce73d86171d3904c66cb86171b4504be031810f839a07fc851869c820b0d040e68fd71429040684785b881ef2fbc687838b1a01)) (q (ReplayFast.packedGroup 6 0x51e5278185028e07244f74185a08e18143a7905b16e609fc0768914828f3d5c5d28b73028e113201fc03f175a06140d28ba4830b293c48a8063007e2eb40d786090eaa1a840c281c303fd061601f8bad035e18243a78385010615745b9833b01da193c71a870c828f00e4276898e807f06b448a8063028e06fc0c28b0f149e2a3c132803f0b3e04dc4f7403f870a06fc0c281ad028e2c3c01f41bf828e06b42c18a35122906160a381ad149e24540d78b73055a03b45c6845f037e06142cf81c30eea0cec07a41bf828e06b42c18385183a11320d6cba5122a06bc52781cd0a862dca0b0c1ad1749051e0a380631229051e0a38ba5021e293a0a3cba702c216745a58bab0872169c2dd873d0dea051c5c64161837e058400f8617122a018c5d385af1756169c6da41bf95ee245403185e9035e06fc5d0863703ba10d421c8b4b02ae18d40fa825b19e608dc49e41f5826236820eecba315ed076e1688e8e837f10f45d14161922a018c0b08a8f109e06fc5d3859f175616bc12d85a71f55058648a8ba702c2167c4f781f9149d05860f382810a6605820dfcba7070a2e344eb836a835f24145b941ad96e606760ce8bad034b3d5c527419d949e06740e681a5004611dc53f826b174d067658f8343033a073c4f784152006168416b84e503662e820cec5e90f8e06720d2c5e91fe206765658023082a113431b825283273de410d8f26824f2ddc041406d985e2f240918c1080d7039c02d406994b628bc4a28a4d141e0f044d3400990ea002403487330ea2019a034c00900d201b4035859b0b7e22dc302411d85121842034c00900d2181400485ef10b501a64078069024e0b4c004812b10da047431d886b09ce20d401c84e90f79047608e87f0824f0024095874f0d8a049c3e887c30326020c3e087cb196a13b426f87c50f2e02043e741938e9e416c0e18ce90f8101a640780690e9d049e3a786ad18c101a636287e9196a2024175884b09da137c3de846310c1019e2cb8608801300243de84ed1095002643b802300d201b4035800905ae04747478067045e049c0ae8f04824f0b5c08e8e8f045e17a431b901305fe01a40358eef024e292483e82e3120e0f640588525004e057408b84b51e063c040c98ea8824f17a431b811d20263bbc16b8e8f045e0bfc034806b0c52049c26785ad0a02045c7548f0300d601a4780819314fe12d42d78f091e1611fc4ad84eb1055064e034806b08aa3c1c1c38d690ef62044091881d1e11049e31b811d0bd2404c0ae819d0325019e2f48637023a404c17f806700d6049c6bf84f51dde381c0d284cf1c1a30a46f6848110b5069627a8eef1c0e18dc033806b149241f44838e051c1614941c384b5103a2042093c06700da049c16b811d1d1e08a4709412785ae0474747822900d2019c0938dfe833b241c779846909a9049e08e85e90c6e404c09381431492241c0c9c19d0a49049e0c984d1099e30a42f48637023a404c6538c6f05fe049c359819d896a0692093ceef00ce429c1ea83371dca21c40ce81ad035e049c6fd41af80ce11f42408e211c3e389425a895b0ec20d0c43641ad905613ac41c419d9c06389c2b08e228327396c183411d80da019c03586250e1204745fe819d1811047687787088013019c03580090e1243c48778bfc8013002408e81af09d6212a08ec7e907ba18dc2f481ad0c6616740c981bf0239064e31981930f9506b63f486370bd2019c7478e4110a2301c0d68de101da212a0dfc25310d906b6033806b0eda1ddc65a86c90866087a08ec11d0eda1df462a81ac823b03b408e87c50ff631540df41ad835a06fe033806b01da088408e8802835f019c035880b0f92087c81983028013008c0cb8008833b3ae40ce41a58bd20bfc80981a5102a2114420882718860d0476441a580da01ac2758811105a31b44174009804621dc0d28157001206fc11a84eb035d06fe2768796835f13b43d441a5804621dc00487dd0f021f2c3d680e9023a1ffc31284ef046a209a004c0091095064e62a884503262102004c7e909da086431d81a50ed20b5400484eb0efa31540d6c78f03261e2a0d2c4ed00ce01ac076822101da047427581970f421ee43d48625059a2dba004c06b0e1243c4004419380ce01ac62186ab12d904763638cb4821739a4763811f1b2d03f689e824881d700ac1398f7481a3307c610863481231b8c6074053835e06b200fc023032e41641f0811d021603ac31c905900a603c41ae888301a203f404881bf092e007a068c10b023a220c07d80af01a203aa029c11d00a62e2436186cc80a7042c029880c81a3018c24b8d5080a7042c44180eb00a604740c981f501f617a418a83110a46069416380d0834b014c07d905903e60bc20c9c05301f6047408580eb20b2064c6af81f1034a239c14d8369184a0c5428941a580a6042c1788315184a2bba0c9c11d02162de40574121839a246a08eca7f00a618e482c8315062204742c486190ba61fc409081a503e6419c77c41218c72014c08e810b0b1218642eb831514fe0ee428c897f09a616bc2c4810b1f56400c4ad411da0b229fc0f9905900a603ac1f08315023a014c09081931176065c18a8a7f01d641641b381f3034a23bc0838091116a37d42fb81e7039a077463a41a594fe18e40ed4121832e014c18a90590c7203ac1f08a7f0e3a) (ReplayFast.packedGroup 6 0x1c005801d0432307401b859d0c4a17ac29785fd04da179c83389c519da15442368081011210bc0218405079e134482586250bfa02fc802828d0b01007600e807d00e1022631285fd002607ac0d88581011e101c202841f09a202fa03ec007183a17f400580570c020ad401b4071803a17f4005805700ce1d6436e807114ca1fe442b4071937213ac4dd40378c0200dc03e405781923d4200ec5fd0a5e015c0058d8d0bd609b4038842f003a00e420a407183a2083a00ec5fd0a5e002c1368d8d00ae17ac04181d1085e1132005c597005e019c3a7905b003a43cc0e48071001600e4492800b000e02244238d048113002c2ce852f005e019c3a7905b003a43cc0e1855b06a601c401c835b0bd617f483a81c1085e27ba00ec00b00e200e44db801d039200ba00ec02f00e2002c033808900ce1d3c82d801c8113008c3aa86a1116e07fc550800516e9002e044802f00ce1d3c82d8083038643cc0058ab0811300bc033874f20b6020c0e190f3000e13ac40c8aa680e300bc033874f20b601c404181c321e623642758b3080e3001c254802f00ce1d3c038859d0112416c04b80b88197055c83b40b98b3a14bc0e1855b06a60d6c2f58ac3130e138c2fe80670e9e1b1482d90f502aa03a415f8201038210bc47b4097838617ac03788010f5e43d40e481590f9a008c27e85c31611022627687bf00ce13b404b84df01121d6436e830312c102262ce852f00e2070c2ad835b0bd6055c1a98023017241dc04482328173167429780710386156c1a98023005e099c1ad80070bd641dc04489291c7e259a044c5fd0111025e2ce852f00e2070c2ad833b09da255422f88af0c9d01c601780670e9e416c87988af04fd001e04b80710a5e049c0038e4d005e17f405c862504da31fc0649067138a11b4065904d02862522065c02f012e14bc09380070bfa393403880b901920b444a440c984da0bac16681528173019c3a7905b038643cc06484a5017103268798aa109d62a7a05cc0670e9e416c0e190f304f223342e08d91038643cc13f88a50046065c4a94097805e019c3a7905b0a5e049c0e190f31c9a025c6c69086812f165c2c2859f029a14bc0ad812703a2015c01780670e9e416c0e190f3000e17ac3a58779082e40a414a80e3029a180415a8f45119a289c83b84ba80e3001c17d877e80d326a45118a10805f008c530806905b600bc2ce85eb00ce1d6436e8070805f188c0174071948213b417e8947104a2872034ca61005e01a401c852f00ae17ac2fe809707a201c421740978fbe13b43cd40718c4641dc2fe860103d60ad41504069805e01a41368b8b139901a64d4802f0c46167430085eb14b641d44e68a11104a080c12d82b51ef100be0178a4080af074c58d8082805f137c0b0401da1e6002e13f80ed1199002600484aa800f1614726852f0bd617f467380cb003a06242be800b034a2d346a38cef1e7a0d44319857f000e158c325874b01c6035c0c1846b20aa3a0404b896f00d227ac496400b8b0a0074005802f084a14bc0df402f8a5e161400e857d1f8e062400583b9005e0ed200ec00b06ee16ca005c0cb0b0a14bc2fe875f003a002c1ce8cdd18063e42005c5851f9e0dd4297857b1c9a3bbc02b839f0015015e2c28fc91c9a14bc66e85551f7a15fc31683df0fe627d45ac400b8a5e16142bd8ce70bd619bc1dd835910e6002c2b180df01ae2bcc490402f8b0a36cc1d485531f9e00bc7e4842b186500be05d840d0b0a015c1c2855f1bfa0c9437386eb21622aa432f903b017209b43b985d9052e01c47c08fb1005e3c5a05cc58519ce14bc2f585fd18fe03242b181a900de130c70e83c50b6e01e405c40c999ce0a0406480df01c6035c76e8f171d0205b408f810c8197032c2d28597192e1822065c52f0b0a39341c2853b0bfa3f642bd875f06ee0dd40658db31f9e10442cb8fd3073e33747de857f07aa00d43f98cdf1f91032e1d185971fa501f62fe852f04da18942f58186806f17f47a8826d208215d42c9825b038e01f42c981c70bfa3d4401b826d0106032c0388073002e0b2c16d8167095a12843c141678c121d6436e886f0211032e2c98037010615741ad856b1576189413685fd2082179c0e3857503d600ac07182a301ae032a084c2fd0d5d032e177808306b617f47a8825b03d609b42bf816720aa008c0ec820b14aa032c0c9892e80fb33b403e40378b2607142fe8f5104b627fc2fe8f510aea3e1c0f0810905b600dc50d82fd15b61b641c7869f03f904262c98cb904da31fc2fe8cb70a5e0a8c2ba81eb04da164c65b857f21b21d14038900b0c660b4403e810913323c9c77a817b09de0d6c4e7407d997227145378a72806f096c01b81c903d615d47938e1514e500de12d8b05006e157c2c88f90806f00041368bc30bfa0a8416d81c905fa1b5c82d86db0c9a1ab4140821d044609fc0f48159006e1a5c32f8f370b7a10fc03e41c7838e07162fe8f51038a160c59641c7945217f47a889c715ba07240e38e36838b096c7c841bf8bfa16cc2bc41af84ca24fa0d6c1c915c906964fa862d1945028e0518fa2833b018c1cd81c50de1016e02d86510605051e100901681b7036c00f403f828e2eb40d2803f163e2dcc0ce8ba50b12008c1d8844c834b051c5d6803f01b62c7a0b0c161028e2eb42fd803f163e16240c2cc3d0045)))) (q (q (q (ReplayFast.packedGroup 6 0x167c04441879f763ed42648f1083072274275889a83032de41d9806080970d740258aab0b422be2089c1d5114101ae87990f5038601aa004c009022505f60048276820b0024082417b80121f620bac009116105ce0048b3282db002464d416b80123d2a0b3c0092071058600488248033002400c415b8012094a0aac0092239054e0048bf8829f00244a041478012410a09ec00914dd04be004874a82570024149412780123b6208ac009202504460048850821b002414e41098012230a06bc00901ad040e00488de81ff002464040fd801236ea073c0091c81037e00485c281a7002419940d18012148a064c0090bcd02ee144881e812f025c01181970565025e4c1809700c202ec01184a10c121d3c82d82b3019613b405fc7ef128d02ee53e80970be218143a7905b0566290434780cb004502de2608060812f0acc04b812b152e246c4548b7e813f137c5bf40978c02164c0308601056228d445d409180c2018c1568d5a80f7078c030406d809e347a032c1cd0191016e097806080b3016c58140578686018202ac5890bf630f2029c009189d013e0e690a2808f07342a14035839607fa016c39300c10026016862f009e18c42f5800900a6075c3f081a700260914477884d013e157c03685e919922f5c64f8c87196e41746698593070a00d465f8741075a29445d78ccd198a02340238caf01fe44d460d865b122500d62af804f0bd200d402a8cc10e861bb432382b1050207a202ac385049617ac0eb82190abe013c2f4856d074e33546668411008e019432986a30d2a015488c81e905c20a0465d8309055d011e02785eb024a0a3c60d402d80da013c2f585e900ae075c0d89129043230b4016804b008e33245eb8bff197e306c60783e7072a334c1a5806116fa330409283a71999015e0048053809e025c5eb4009809e17ac2f480090b16334a004c55f00da013c318862f19a633245eb85750ade02ec6608cd5071e014c02b8bff012209040db8cb700b20a4465d8c3f04aa05cc004807b017e32fa048c04f00da334c2ba8cc11992014c63985eb0139015e0278cd31992014c639838f00c217ac31885e90c5e01dc124803113ee208c5c18407075a015c0114053809e17ac2f480b7029e014c0eb8cbf005a2ffc10c8090817f294466240b78096053a036c06d01a6111c011409798e6013c0fb8c8680db01b406980b7017e025c062852c812f0eac02786310c5e090406885eb0bd218bc0be84a7012e27da069c04f0bd617a42c98cd2816f02dc02780d3075e334a069c0b70bd2438a05bc06d009e02dc63940d1809e31ca05bc04f17ae03440278cc101be013c05b83ab19a502de04f80d101be039c02783b7197e0e142af804f197607dc65b8c870ade335406980b70796306c51b90310a3211ec66740d384aa106c0278009185605cc0928c3f1836034c08a40e7809e333206fc0d10bd617a406f85931a4d037e0278bd700c2013c1c88cc081a302fc2f585e9074a164a05fc04f19a502de02780b717fd027e0278cd30bd617a42c5406d81a2037c027806d074a334a036c04f01ce334c06f8385017e17ac2f483af19d621342c5855f01fa0ac48858281013e040c48c810900da04446184109823e04446138d2281fb17ac14780fd009e306a07ec5eb109a037c1d791390bd231446228475024a165c48040f78a32008a073c0df0bd62f7c5f783af109a2f9c0738bcd01ee2f24818847b227e2faa07bc5eb051d039e2f5847f20620a3c5e440df80c2410407b85eb084223bc81f40d18096013c2f586310c5e075c4778c2d06c60fe407e40bf996e013e318862b0c5e013c07d90c1062a248c068404fa18217a418a8197009e312204bc181104502062d38bbc80f31a9c5dc406180c22ca458e8a2900f22c9c04080230c6e17a458a84eb09da02fc5858969007e094c3118aaf2026025c4e340798102008c4738a290c6e01e4651877501e2070c19d8485162a03b422f80f48193428c7a4405b81ce016a030c061010218e403c85e9017e00fc12887a4817f137c58a406195ba2cac0308848812f305459540898c4a076a03cca29012e2c9c2ce807901122b642758aec811318cc3138097164e18b43f889c7039202243198627012e2c9c31687f1138e16745858b2b086e13bc5578969035e138405cc143007d02263198627012e2c9c31687f1138e16745858a6b039202242778969027a02be270803e812f025c4e38079054a2b7204bc5a1161613ac58a4079965602bc2ce86330c5a189c3f88097145229ac4e38b0b15a6139c03c8b25032e25a2057c097164e28a485d8a6a812f025c2cf8b27010216844b980af032e1ec43d3906d0f21025e040897301132cac5148aaf182a271a040c7a5165a008c0cb8add116e019a03ec25b1e4d01c625e8888801f003c2248b8280bb064c70740578332064410587530ede1b32021c42505f100de0b581e8805f162461e401d8b0617e4352400b8566001e2fe80670e9e416c2f5852f005e002c312826d0bce007410c80070106070c13f80e700ba258c16881431efe2372003c5fd0016007410c8057000e096c2ce85970c4a17ac297826d0bce00dc2ad8abb06b6010c0e0807108d610bc25f8b8302ea01bc28a847080e309b403387590dba420423680e3208a2edc16882db0211010e017801d00ce1d3c3568146806f) (ReplayFast.packedGroup 6 0x442412e80fb1a8a018c48d4135800e093c536910904ba040c3d185c50a5603ec09a8e490656015c0eb8101166d050628f8022827f097412681648207001c06d81028277018c6aa4103800e22ec031801f0276185c08180fb097209346aa413b800e040c07d801f0972093445d811f80c63512081c007003e065c25c4101800e03ec0da40df9a8a07e473b404980920dc2068c0631ba902fe6aa8063112502be83480ae815719ac81f80a9004e02aa030c061018e3f92030c0bf1b8601846e540c79fde07f46ea40a98416031c0f180a8817f078c0fc8fde80eb01d40c340af81a23f1a04fc0d70e49020e54588648103001c2fc80d30396059a03bca4b1f0615d40f68be9215201ea03acb7b03fa037a038cd9703be3e1202cc1030301005e1c18180800f020c12e8083015e005c040807500e200e413380071a26070c02c80be80eb005c03b8081182a01c200bc09f00ea005a015c1b3005503ae6bb8eaf023e3922045c35d0cd63844193808a81bf3f1478984c91f7d03461038db28197032c6d381f91f65032e03081e31b5102ce1068e74815705e40a440a99e363ffc2648ff881433cbc04bc1d91ae902160ec8da880f3192c0644017812e005a03ac62d016601e200bc0b90c4a021403a80a1015202ac00b821b02c2141a042c085089e18940b082d1016602c40db806904361794213842b058a319482a82db028e04ec18080be810b0214059c0b30172025e26f80968167037c31280cb000e0b4405985a1011a03440b4840708060cec39283bd027e08040408ec9188102ce08080cb000e01c4059821b00d20ef42f282c9010208042958c410e661bcc43440b381be065c00b80eb032a02ca075c2d1058a179422781b700d102ce06f8197002e06dc0c580b281bf05040aa80df0c79032e06580390201032e06582d10c4a03ac3f8851b0c79032e1688625019602e407587f103ca10a40e385e5061a0b120f2c0eb032e0c7a065c1970072032a075c0b905a2086c033806900ea178419a859f01d62fec0f2855a843702e401f420f87ce303c886871a8203138426f8100835706ac453420d9a8a07f473b420b9bba2b7c6b8420783f23f3a102c4bd044a186a065c4dd09c2032a030c38700c1080e1c6806083fb0e2c03041f9871e01820f4c39100c1078e1ca806083bf0e5c030406380c601820eec4a300c1076e1c4806083b30e6403041d3892e01820e8c36900c1072e261846c807f135c01f41c789b200fa0e2c4cb007d06de27f803e836711a401f41b188d600fa0d6c623007d04fe168813e835714ec12c41a78a5e17f40054083810613b404b415994322bec551906d15fd050e14d8060827f09d409f40af815e13ac04b4007800e2efa0a0c007209d04ee0038b0c8203001c59c40cb800e2d4205fc007160902be0038b5c813f001c56b4097800e2e1a041c007133102060038bc480f3001c09d9091177d01de00389fe80e3001c52e406989aa00fa033c141007d00c604080788017189413680c8800f008c01880690b3a001c1aa890f00ee393400580670e9e1d54356864d015e020c0e48222800f025c3008031000e16442cb809f032e01c2057c10114b5027e018800b00d2027c3a78066813f1ab482d809f09da278403589cc813f416c356892f132e12544ca8e4d147e273405f860911ca405c4a788b712ae080463b8960801701a4018803900ce1d54326800b132a27542768495132d002e01880cb001501a60188069000e2722041c9fd092a27ea034c0310106070c0348a710d6a28c2034c09f0062188c15990770106070c03480af0b2e1aa4301874f0d5a416c674894f035a26c2057c09f0062188c15990770106070c0a185970d52449435a8a5e80d3027c0188623056641dc04181c31416296c2778b71128e1d3c0a186ad00d1027e01f809f0566065c49a409f8062001c0578b5b092a2d5a035c1c904fe056411140318062069c7f640318062069c0cb8bb1034e2c5a018c601006206ac0d3806b013e00fa035c2b300ce1d6436e874f0d8a416c0d38afd14ae0bf403582db08c62b3a0d5c1a7130906a65de89f9159e305452b414382860b447bf875a834f077c0d884df007e019c3a78721035206cc0db81c50a7e11dc01181a70a82070c3d982d7067a0d1c275873120b60a1410c8ab716b620cc518827b04d206ac53141c589d606a403387590dba14ac55a8ae309da25d43fc8764836f06c427581a9104606a4033874f0e4206c40d981c309062ad426f803f202a13b44ba41b3835206c40d984eb16b506ce0d480670e9e1c840d8905b1a5a21ec23b90f5146106c67ab8a4081171684201808b07fd06a67ab81a8835f33ac58441a980ce1d3c3908a5b1a5a0cec10681c30e62069c29586411399069e033874f0e421eac865848282eb17740ba41a589a600fa0ced053128d066625a801e81bf189401185a101bd064e2b585730191064609c801f0b25011e25a80610c6e011c05b833f11e62d5403180ed12c61134410829913a1011e02380f589d623ca023c485032203b42e380f501da12140c885c708f21c1c369826712b207240234191890a064451d80ed047209ec22f86e90d79064625a8061090a290459d8063087204dc1cd819d13c21bc45bf905b0b3e09ec49182d70365011e25a8061090a018c023839b08722d544e88977156e)) (q (ReplayFast.packedGroup 6 0xb40ec8da681a33ee40f18dae8187080c0fc8dae814b038c07080c88147040c0ec8d9680f30a1401140298466008a010c021005207d40fe80a28053076c0ef8d9a804336647cb81e91f35004e01480a7207e03140098143002608f40c4818a8027008c06880a7018a0604854854d0aa2004c01080250e6e357c05e8157018602940148233032a100c13480b50052008400981c501ae089c03c40d783e6062c39f40d1818a035c0c0404f809e2602063c289032500160118103000a067407881b501f63ac4068837f018e3f9457a8d09007206e47d340d18206001407881b5033a08cc06880499d622bd4004804881a3067456380fb01a205bc0cc870281a3040c00280f1036a067407d828f1e8e3f9406881ab0fca0142078c005033a03c40818665053209640c082331d620df42924259846608dc04fcd090a8e027a078c23301e234240c085251d622b520b0c42d0bca053a06bc1cb215101de12c805704c5016605b8b7e802f035c885400580ee0674002866500b2040c14780fb1d6235f40b082351b3e06e408a8e2902060a540e381b5002d044e0288f2e80ef06740028077038e375203bcac703dd007e00f8076800f044c0034159803e056202ac055000d06be00f81ae8547007c4024047808e001a017c02f000d024600f80908543007c16e40898112001a00ec007003e00720fac1f5000d0a7600f905e8537007c5ea419f803e067a051c0a3000d03c607880068343007c0d041d583aa001a0b7c16f000d04e600f8138826304c40034299803e2f4a14bc01f15d50a5600f8cf28527007c888429193be001a142cae7000d0a0e4fa8006837706ec003427d803e27b213dc01f158909e600f8b0684ef007c3ce427591e2001a139c2ff000d09a600f889084cb007c5064263803e37a2130c01f0d4a001a12ec01f1bcd096e00f89be84b3007c8574257803e327212acca3000d094e61e800684a3007c5e8424f803e181a126cd53000d092e772800684933a3c0034245803e2fa2120c621000d08f633780068477007c16c4239896a001a11bc619000d08d63098006846718dc00342298c16001a113c5fb000d08962fc80068447007c4af4221803e2a7a10fc01f15d9087600f8ae08437007c17a420d803e0bca105c01f04c1066e00f819a840f007c4674201803e21fa0f6c01f11a9079600f88d683a3007c50e41cb8b06001a0e3c587000d06e600f825a836f162400341b58c2e001a0d9c61f000d06a630e8006830b007c4ce4147803e225a095c01f15f9049e00f8b008247185400340d9803e2a8a02cc0070b123752002c007000a06140a34005800e067408186170b12161c0d9814700b23bb466b81b905220a340028f2f1ef63e540918051058608fc46680410925001600f800519e604ac0f780d90052005a091cfa502463b2a02cc007003e040c2c3860d0c2e3d4c67980590352049a02cc0050bca036402c4127800e007c08188bb0b12183400281271e4207345d188d2836706740fb8007003e162414790c11e5d06a67b68123226e3aea0c2c5fb0309035606a8006833b069473641339c9e001c00f8e6d036604cc0d485870b1206d40e68a4114b214a42de873b0e4213b4799819d0e9a28c20dac01f000e04cc0d48587193a3a842c480308367007c12d8e6c8353001c00f81330206008c5e98c3c8267001c74f813303523a440f48d4e835306a483480071d3e15d472e85830352353c19390011a1906a60038e9f02663a2c0ef8d4e834b007c8604199800e18dc3328852832f013c4bc418b803e0ab20c3c04f1109059600f8c0482c33dbc0fb8dd482ab001c0818dd50c2e374a0a3c01f055a040a09fc01f09da24ca09dc04f127104d61fe8110821f1c9468480070c16151c06b4103803e43047c5407d803e01f2050c01f03ae027412d80a101d104060d48d8100c622ec45188cd16da247a074c01f03ae027412d8f30809f008c01dc06b1482001c00f8a7d009e2dfc00e8b8100762e12027c00704ca28540e6804f1de2043c35d873b17021b3c2de8a7f03c61512055c7eb0cd640fc19880ab034901ae520801f01d22bb4481806b00ca1fb2035c007003e2bb40118637195a0c0c36b86ad20b6013c03589d900a62af2074c00700460154481801f16d62bb407481d301b7018c3428302817f001c031813b1a8a185c6a84099803e2bb40328a40803f008c04c8903000e0664126801f01b6185c0cb80fb0275026612784eb09da02fc04c80070046007c06d8617027e075c02881008133001c06d801f020602fc01181990c2e13b427582ab00c604fc0eb813504760c3c04c899a827f001c011801f01b6185c0a682ab020608d40cb8971102642ec3ed4135800e007c06d8617020339540cb80fa817f001c011801f09da040c05f859d008d026604c9106817f001c00f80db0c2e05340cc8e8f02c242ac05f40db849e001c12e80fb01b6051c0118007026a097407d8101003e066409f8d45029239dc0e884ed1119051e003813504ba03ec080801f028e23f40118199027e07446a28e77029300cc3448e7503c639ea0a3c00704ba03ec06dc0db023d04d65b5800701b6097407d802309da093408f88868203093c0038103026a0734536910904ba040407d811f11f5040608181c9039a13b40038a6d04ba24ac08087ec826b04d4003824f14da) (ReplayFast.packedGroup 6 0xde33390fb0c8900ae000802305ae08640e381cb0abe089c1ae802b008601a4312826d0112031c07e81670552000c21a817300d600dc01e822f02d100de1408063006d01ae0ee81d316c601b451940698046071c0e5835d008600ac16b8219044e01ac03880690bc615a41548003053a0be2021c1c70ada010c00140718002072c0f580c7034a189c3f0406984963bbc034406b831e0b5c11381a5043631bc15485df049208b41184069838e018c0e381cb0abe0a0401b81dd00c302645bf4037967a165401b8d868057000416b8023005605a403480b90bc2089c2ee80a50bca071c0e5835d031e08d4030808101ee018c12f82431b8202dc5cb40698002178411385dd05ae008c01581690bca071c0e58235099a1494122804302f6092c0f08c6f047e070c03181fb0d3a416c1ae825f10ba029c6e0402b8002008c16b85dd049217940e58235031e05440d781c7020a0684043822f208a070403481b1005501a61ae828100c20be414e879f04be018c59e8d510d2235ba030c525000610b428540558316000201dcd791e82077c7a1402f8002062c276806a803b000407d82990432248c00e8023037200bc01d8054805f00bc02ec0631a8501560eb830f1c8d01060358884803b22ec4918041003900ee276803a80830724013cf7104fd007610f801d004b13b4100401d8046000407d8923043e04fc10c818b0392007402a81b903ae391a00ec21f03ba02fa00dc0630261005e014823680170004136823b05120a2c13785df115608540058249000203ec1368289051616740eb823101f622ec46681071bea41b4447400b81f60254049822a800700040c081b500c100060118003047200040058017052a006c2228103010a365a00dc00304720d7400d40178016008c000801d034a005a00ec0030472218c00d4017802e01cc037835700ba1f5200bc023089e009a005c003004608e400b82910002163410982270aea15a42b680790016007412688ef0e7e0a4c10d807c803b005c1138079001602c414e807c8003005c109801d0046000c11c8233044e0a0c0128001070205ac058826d003201d2000c0230466084c000804110a6248a020c02304660a0c0018239037202a40dc8023000608e451e8f86804f248c000402584660a0c00b8291000608e42f08fdb02ee14c42a38c29227e0104034401d802e008c1488003047208cc0138213003a0a0c1bf802500e232ac0814025804a005c11381ef0211007600b80030472084c13882910b1a2134555801d00f21cfc0b3824500f5007600b800304722aac148858d0aea006e655807a8003008c0568091035e000414780170046000c0568091035e000475882390522163400d8575207e0a5439f401b8006008c0568091035e000411c8d0900f6091400e4001800608e400b82910b1a01dc00b8e490522000c11c8d451cd207dc14a8293000215d400d80df020502b6048801700460a44001823904660a0c109885301f6351408f8149147a39da048c091004502a60318d96814f015c43340a3822a0d72048c0170522000c11c81b9197239a40878eb11b2e3e140f181fd0206217c7c3408583f23e1a03ec019053d01e60ba801680eb005c14e81ba808330a408b8075016202d201fc0a9007d005e00b8b9f0232009406e8157008201e40c981f080f3005c86e81190082000c00b8b9f01ba055c11480c90526152439f40718b1a151c0654041802e43741498f90803f1ed40eb40178046000c1198239002e03ec00f8283040a010403888bb00ee0484724407791de06f40598d451cea217c0f1810280e3005c07d8041000608e408f4041802e248a00fc003002e03ec11c89231d0235140a48003002e248c07d823901be147c08140178426005c00f804100e201dc1228f9080e302240018239046612140de854d06ba014c12882750216014200fc01f034a365c00181030472078c7c2401f8a3e000a00ecd971f0e07f47c240178006147c10680030472040c00b807100ee06f403c801d003e0d7413d825d04fa024407780ea80f30834001823920d201e46d482a11b4901e610680030472018c0fc825d1f5901de001823904660814057407180e206947c84071800608e408180cb041a084c114817d06fe00740d28f8300ee09740318da6802f000c109823904663ac402080cb06fe40fc11282050aea029c1058569002e1cfa020c003158e08e41198af51a12043c004828303e23cfa019c5a1080d000e0208033018601c40d98241044e07cc000807903ce2a2454a8487000501e65d98b991532121c3b14071804600cc0db804101860a140f9800100e2079c5058a97039a09ac2398002808300cc7e981b70186008c142804100e32eec54c8bc121762962020c0410066030c011828503e6095c14a8085015900ce0208033048a040a019c023048201c40194041808201c61128029035101060208f8d00f201c47c3407983d2365a020c0790082296409381b700ca2eea03cc24100450106020807903e501062d78f8d0e7e3e447c980d11b2e01c40db83a5074223bc0818f8508220e0c03e8219085a109c7c78f890a222d9c0d1820f099204947078f0d008239a2038c0a300e210843a440d180023e4c2b08f8680fb075c04e807c8187071c11e408587020e0c0db88ef113100ce06880c3006602147e140d181a2))) (q (q (ReplayFast.packedGroup 6 0x36740148e2f119a056c07a400f8f2a002e00780010016072c52c400f8002002c0db801d0002001c2af800f0b1a429400e8001000e008c2af800f0372095c6948273139900762d38a5a80271634000400f8002002c0db800e8017002c52b400f940e2902005c1d10002002c00781c71352020c52c400f9482015c0058001000e14ec074809d135223440ec800e8017004c000800b038e074452c8a8b1d79004e005833b14820d14518802318be2732005c00b00ae2902005c8bb1482000400580070a76018c0ee89cd0cce028c6e0400f99fe216401a400d836e0002004c0071ee209fc23984771e621cac7cd400389d60872000c00f1176000400180230466240c009800d118a089c11b8047007203e40048923019a39c2009c9030466228c00988c5123e0aec46684ed09d6224c84888f28027228c48182331176089c11b801d008e07242ce80e7003e2332001c003001e000410f8023029a09cc0124003804608cc007821f09da080400084eb040e424402d88ba8003008c0008013001e22ec119891b02b6000c46688a3039e007e21b891e800708cc10c82d70b4207544e582528003008c007800104a60d740d58f9d052a04e400180050701004e007818709da003c449401184e6008a007c001001e000400881a50025006e27081ac803309cc07d401783ba004a00ac1b90027018c0fa401184be003e1298022801b0a0402a400185320002005c2350001001e0da8000800b0004003800f001a071c0e5835d000a002c80f8d9903b23e62005c001000a00340da81c70396001c1ae81a51f350016000800d036a071c002800b03c601fa005c005001a072c0e38007001e055403181aa800b00340e581c7000e003c016800508ea0162003c157000e002c00681c701f6069400e8013002222ea003c023001600340e381cb01f6069400e801310f201740034013800200340da81c70016008c11a800f04f2004c15181a5002a072c0198863042e08fa00ac001001a071c00781cb046a03ec0d2801d00a6075c43c805d002d002e02a8001001a071c0e58015155608d408a8171001e06d4112809f002e44e4005401783720144089809704e90056000800d036a071c0078181046a04540e5866b003e10040b1815d0316000400681c7036a003c0c081b90396089400a833102a6034c07f800b050e41d402888cd1dfa3c9415c803a802b0004007800d038e08d40da8ad5207e1494127400f800200340e581c7001e06d406280cf03220d74010400f801e005c00a400f8002003465981c7086a072c0da800f03ae006479881df1ae9003e000800d0396075c0e38cb3001e108421a80190fd63ca200ccba304b5003e000800d038e005400b8cb3036a008400681c7052e111400a81cb07ee003c22740178002003411a815702290056000800d038e0a5c0c5866d086a072c11a81b504ca03ec00588bb008213b4036888a801b005c0a0800c80070ed4001400d8046006400b822504a6145c00a866b0036022c1ed803f185206840158c1900c2011c45d800d146100ae00b822504a6145c00a866b0032006c045803f07b60534130826d029e09dc05c84df205d006e0008017044a094c00a8019024612140eb801b00920d748548aab0e5206e489c804504222da40eb80610056096c01b8e54805700ac02188ba8057019c003401b802e089412980150cd6145c00c814d007e05e40d084010036052c0af85a30491006e129826104da053c13b85a3011100560008225002e094c00c8123000600ac00d81b9029a098405d816d044a094c19d82611df2005404e8100806f06140768146805700041128253002e048c00180490032053413080bb02da00ac086804506ba062400e887900a6085c0d2823e805704cc6aa81f91d2d006e854835d022a023402582468033008c00080370a5e005c091822504c2094c28b818f0a3e013400c82d1023a069c2be8331213500660008123044a094c02681b904c2121400c805f00362334096830300561b5c82d88e50305006e0dc801a80cf03b406d405f843e016c03180ed02521a0c82d90f509be13ac0d6802b0441016e4668147182a07b2015c52f044a16745c18db706a609540158836809b053442940198a5e089445d8a4109be06b4033885300321564021c1b9028900de2978017044a22ac0cf827704c2094c28b80ab037d005e11280168057271409e400b838e00ac0dc800b003a004643c805c801700440e5802b038e179400580a0802b0004168811c8017000401581cb03ae06e4005828d0461002e02181c7052e11140c780c50016072c01581d70372089c1548def089e024c3ea4011800200dc01581cb03ae06e40638230801700040e58037046a00ac02181d7038e01bc0d080bd00b6002c026811101ca0fec0018575002204bc0c6844f00450046001822700be058429281648017000405e81a10396075c0dc8235044e22ac047800b0536066c0088015055205fc10480c70182243202dc0bd026a026a021c001038e072c1ae80370056010c011819503ae06e402d80cf0041016e0e381cb06ba000c2ba82308087072c0eb81b9038e089c13b82f900160d740a78002805700040e382350396016c015827705f20d740d2804303ba248c7d28d5103c63a3202dc037022a00f449180631aa1010e09d805b16fd00f60ee81d3032d) (ReplayFast.packedGroup 3 0x140098001043e00240e380028013007400b8009001e264c2af85af00622614014811b0229007600b8009003a007c011800d1102157c13985af01e6046a00fc01d001200342af81dd0046007c139895b0b91007e006803c803b00040038009001a005c00e80630046199c13980fb1246354200ec0230002001c33382731125005e0a8802e8013003c0dc800913f22784451800d002d0026007800b0392002448d8b7f025603b401340098016072400e86bb0db609fc00480ed0606087a004c00b03720004481800903c9007600686a10c9a07fc0318849123d003e005800f0abe3c8c390873b13a9003e005800f01da)) (q (ReplayFast.packedGroup 2 0x13c01c801100362cd2003c1dd002a077400580ed0046001400080070cce006405f4003805200040958003043e00240078057038e004c0ad815880270004095821f001e015c0e3800909da088a007c029001604ac0e680010006087c0048ff10a8a1c9c35f8005038e03640ad8e390445001600280128007) (q (ReplayFast.packedGroup 1 0x160068001800a00040e58009123a00140058063004600040e58009000e013c00781b913b604dc0e482671aea2afc1638088801f001400081cb0012) (ReplayFast.packedGroup 0 0x2035400480051776001400580650005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28699 : (runProg 6 (evenMask 217) (s28699,get4 s28699 0) p28699).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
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
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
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
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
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
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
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
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h46 h52 h56 h63 h64 h68 h76 h80 h84 h87 h90 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s28699 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4384 u106 106),(R Z7849 u52 52),(R u1 Z3 1)⟩,⟨Z1023,(R Z5315 u90 90),Z1023,Z1023⟩,⟨(R Z1972 u110 110),(R Z6060 u24 24),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3071,(R Z6961 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z271,(R Z4739 u76 76),Z271,Z271⟩,⟨Z1341,(R Z5474 u107 107),Z1341,Z1341⟩,⟨Z2207,Z6392,Z2207,Z2207⟩,⟨Z3430,(R (R Z7135 u28 28) u52 52),Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z4866 u76 76) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R Z5646 u63 63) u127 127),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,⟨Z2431,(R Z6622 u52 52),Z2431,Z2431⟩,⟨Z3691,Z7335,Z3691,Z3691⟩⟩,⟨⟨(R u71 Z742 71),(R Z5016 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1816 u107 107),(R (R (R Z5782 u63 63) u106 106) u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2665,(R (R Z6804 u52 52) u68 68),Z2665,Z2665⟩,⟨(R (R Z4011 u76 76) u106 106),(R (R Z7650 u28 28) u52 52),(R (R Z4011 u76 76) u106 106),(R (R Z4011 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4498 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5353 u90 90) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),(R Z6132 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3123,Z7018,Z3123,Z3123⟩⟩,⟨⟨(R u71 Z318 71),(R Z4778 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1389,(R Z5511 u106 106),Z1389,Z1389⟩,⟨Z2256,(R Z6452 u24 24),Z2256,Z2256⟩,⟨Z3512,Z7166,Z3512,Z3512⟩⟩,⟨⟨Z550,(R (R (R Z4903 u63 63) u76 76) u127 127),Z550,Z550⟩,⟨(R u1 Z1663 1),(R Z5689 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u80 Z2499 80),Z6688,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3776,Z7496,Z3776,Z3776⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z5198 u90 90) u106 106),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1847,(R (R Z5822 u63 63) u127 127),Z1847,Z1847⟩,⟨(R u126 Z2818 126),(R (R Z6835 u24 24) u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4067,(R Z7714 u24 24),Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4567 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1124,(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),Z1124,Z1124⟩,⟨Z2052,(R Z6192 u24 24),Z2052,Z2052⟩,⟨Z3321,Z7052,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z364 71),(R Z4805 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1487,(R (R Z5547 u106 106) u117 117),Z1487,Z1487⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6506 u24 24),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3572,(R Z7225 u52 52),Z3572,Z3572⟩⟩,⟨⟨Z632,(R Z4947 u90 90),Z632,Z632⟩,⟨Z1724,(R Z5720 u107 107),Z1724,Z1724⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6735 u68 68),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3830,Z7531,Z3830,Z3830⟩⟩,⟨⟨Z859,(R (R Z5246 u63 63) u127 127),Z859,Z859⟩,⟨Z1879,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1879,Z1879⟩,⟨(R u57 Z2941 57),(R Z6859 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4191 u90 90),(R Z7749 u28 28),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4647 u63 63) u127 127),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z5431,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2089 57),Z6260,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3375,Z7104,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z430 65),(R Z4843 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1565,Z5603,Z1565,Z1565⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6554 u28 28),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3633,Z7261,Z3633,Z3633⟩⟩,⟨⟨Z683,(R (R Z4990 u63 63) u127 127),Z683,Z683⟩,⟨(R Z1762 u106 106),(R (R Z5754 u106 106) u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2632,(R Z6759 u68 68),Z2632,Z2632⟩,⟨Z3881,(R Z7592 u28 28),Z3881,Z3881⟩⟩,⟨⟨Z917,(R (R (R Z5276 u63 63) u106 106) u127 127),Z917,Z917⟩,⟨(R u46 Z1926 46),(R Z6004 u68 68),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2961 121),(R Z6890 u24 24),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4278 u90 90) u107 107),(R Z7806 u52 52),(R (R Z4278 u90 90) u107 107),(R (R Z4278 u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4419 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1046,(R Z5321 u90 90),Z1046,Z1046⟩,⟨Z1977,Z6080,Z1977,Z1977⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6976,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z291,(R Z4743 u76 76),Z291,Z291⟩,⟨Z1369,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1369,Z1369⟩,⟨Z2244,(R Z6408 u24 24),Z2244,Z2244⟩,⟨Z3441,Z7146,Z3441,Z3441⟩⟩,⟨⟨Z500,(R (R Z4870 u76 76) u107 107),Z500,Z500⟩,⟨(R u80 Z1638 80),(R Z5659 u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6638,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3713,Z7339,Z3713,Z3713⟩⟩,⟨⟨(R u71 Z749 71),(R Z5021 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1820,(R (R Z5792 u107 107) u117 117),Z1820,Z1820⟩,⟨Z2706,(R Z6815 u68 68),Z2706,Z2706⟩,⟨(R Z4026 u76 76),(R (R Z7691 u24 24) u28 28),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4518 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1106,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1106,Z1106⟩,⟨(R u71 Z2018 71),Z6144,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3199 126),Z7037,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4787 u76 76) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1393,Z5524,Z1393,Z1393⟩,⟨Z2260,Z6468,Z2260,Z2260⟩,⟨Z3524,Z7176,Z3524,Z3524⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4929,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u65 Z1692 65),(R (R Z5701 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),Z6700,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3784,(R Z7514 u24 24),Z3784,Z3784⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1855,(R Z5833 u117 117),Z1855,Z1855⟩,⟨(R u56 Z2832 56),(R (R Z6841 u28 28) u68 68),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z4079,(R Z7729 u24 24),Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4586 u63 63) u106 106) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,(R Z5390 u90 90),Z1128,Z1128⟩,⟨Z2067,Z6206,Z2067,Z2067⟩,⟨Z3328,(R Z7085 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z387,(R (R Z4817 u76 76) u107 107),Z387,Z387⟩,⟨Z1498,(R Z5562 u117 117),Z1498,Z1498⟩,⟨Z2310,(R Z6514 u24 24),Z2310,Z2310⟩,⟨Z3594,(R Z7241 u24 24),Z3594,Z3594⟩⟩,⟨⟨Z647,Z4955,Z647,Z647⟩,⟨Z1734,(R Z5728 u117 117),Z1734,Z1734⟩,⟨Z2590,(R Z6740 u68 68),Z2590,Z2590⟩,⟨Z3837,Z7561,Z3837,Z3837⟩⟩,⟨⟨(R u20 Z875 20),(R Z5258 u106 106),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1895,(R Z5958 u68 68),Z1895,Z1895⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6866 u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4211,(R (R Z7757 u28 28) u52 52),Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4670 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1245 57),Z5446,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2126 121),Z6276,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3384,(R (R Z7118 u24 24) u28 28),Z3384,Z3384⟩⟩,⟨⟨Z452,(R (R Z4849 u76 76) u106 106),Z452,Z452⟩,⟨(R Z1579 u63 63),(R Z5612 u106 106),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6568 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3645,(R Z7270 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5001 u63 63) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1773,(R (R Z5759 u106 106) u107 107),Z1773,Z1773⟩,⟨Z2642,(R Z6767 u68 68),Z2642,Z2642⟩,⟨(R Z3975 u76 76),(R Z7596 u28 28),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩,⟨⟨Z943,Z5285,Z943,Z943⟩,⟨(R u46 Z1942 46),(R Z6016 u68 68),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6896,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7815 u52 52),(R (R (R Z4311 u63 63) u90 90) u127 127),(R (R (R Z4311 u63 63) u90 90) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4471,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R (R Z5339 u63 63) u90 90) u127 127),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u7 Z1987 7),Z6102,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3114,(R Z6985 u24 24),Z3114,Z3114⟩⟩,⟨⟨Z295,(R Z4749 u76 76),Z295,Z295⟩,⟨Z1375,Z5488,Z1375,Z1375⟩,⟨Z2248,Z6424,Z2248,Z2248⟩,⟨Z3447,Z7153,Z3447,Z3447⟩⟩,⟨⟨Z518,(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),Z518,Z518⟩,⟨(R u80 Z1644 80),(R (R Z5668 u106 106) u117 117),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2459,Z6652,Z2459,Z2459⟩,⟨Z3729,(R Z7354 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z5041 u63 63) u127 127),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1827,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1827,Z1827⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6821 u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨(R Z4042 u76 76),(R (R (R Z7695 u24 24) u28 28) u52 52),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4546,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1113,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1113,Z1113⟩,⟨(R u71 Z2023 71),Z6158,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3206 126),(R Z7042 u24 24),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4792 u76 76) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5532 u106 106),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2266,Z6484,Z2266,Z2266⟩,⟨Z3531,Z7207,Z3531,Z3531⟩⟩,⟨⟨Z620,(R Z4937 u90 90),Z620,Z620⟩,⟨(R u65 Z1700 65),(R Z5710 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),(R (R Z6720 u24 24) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3803,(R Z7518 u24 24),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5221 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1865,(R (R Z5842 u63 63) u127 127),Z1865,Z1865⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R Z6845 u28 28) u68 68),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨(R Z4086 u107 107),(R (R Z7739 u28 28) u52 52),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4598 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5401 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2077 u120 120),Z6218,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3341,Z7091,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4828 u76 76) u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u126 Z1536 126),(R Z5577 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2339,(R Z6524 u24 24),Z2339,Z2339⟩,⟨Z3611,(R (R Z7246 u24 24) u52 52),Z3611,Z3611⟩⟩,⟨⟨Z652,Z4968,Z652,Z652⟩,⟨Z1741,Z5736,Z1741,Z1741⟩,⟨Z2602,(R Z6744 u68 68),Z2602,Z2602⟩,⟨Z3860,(R Z7581 u24 24),Z3860,Z3860⟩⟩,⟨⟨Z897,(R (R Z5267 u63 63) u127 127),Z897,Z897⟩,⟨Z1902,(R Z5968 u68 68),Z1902,Z1902⟩,⟨(R u121 Z2953 121),(R (R Z6872 u52 52) u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4231,(R Z7763 u28 28),Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4707 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1277 121),(R (R Z5463 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2147 46),Z6352,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3390,(R (R Z7126 u24 24) u52 52),Z3390,Z3390⟩⟩,⟨⟨Z461,(R Z4857 u76 76),Z461,Z461⟩,⟨(R Z1600 u87 87),(R (R (R Z5624 u63 63) u107 107) u127 127),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2401,Z6584,Z2401,Z2401⟩,⟨Z3653,Z7284,Z3653,Z3653⟩⟩,⟨⟨(R u7 Z720 7),Z5006,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1790,(R Z5766 u106 106),Z1790,Z1790⟩,⟨Z2647,(R (R Z6777 u52 52) u68 68),Z2647,Z2647⟩,⟨(R (R Z3988 u76 76) u90 90),Z7627,(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨(R Z967 u84 84),Z5292,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1956,(R (R Z6024 u52 52) u68 68),Z1956,Z1956⟩,⟨(R u57 Z3022 57),(R Z6907 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4332 u106 106),Z7827,(R Z4332 u106 106),(R Z4332 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4486,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,(R Z5347 u90 90),Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z6124,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3118,(R Z6994 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R u7 Z304 7),(R Z4772 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1379,(R (R Z5502 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2252,Z6440,Z2252,Z2252⟩,⟨Z3501,Z7158,Z3501,Z3501⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z4888 u63 63) u76 76) u127 127),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u80 Z1651 80),(R (R Z5676 u107 107) u117 117),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u80 Z2489 80),(R Z6668 u52 52),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3756,(R Z7375 u52 52),Z3756,Z3756⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z5056 u63 63) u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1836,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1836,Z1836⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6831 u24 24) u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4058 u90 90),(R Z7707 u24 24),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4555 u106 106) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1118,(R (R Z5376 u90 90) u106 106),Z1118,Z1118⟩,⟨(R u56 Z2042 56),Z6180,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3303 126),Z7046,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4797 u76 76) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1461,(R (R Z5542 u106 106) u107 107),Z1461,Z1461⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R Z6496 u24 24) u28 28),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3566,Z7219,Z3566,Z3566⟩⟩,⟨⟨Z626,(R (R Z4942 u90 90) u106 106),Z626,Z626⟩,⟨Z1706,(R Z5715 u106 106),Z1706,Z1706⟩,⟨(R Z2556 u117 117),(R Z6726 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3826,(R Z7524 u28 28),Z3826,Z3826⟩⟩,⟨⟨(R u65 Z851 65),Z5236,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1869 u68 68),(R Z5853 u117 117),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R Z6853 u68 68),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64)⟩,⟨Z4099,(R Z7744 u28 28),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R (R Z5411 u63 63) u90 90) u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2081 u120 120),Z6244,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3355,(R Z7097 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z422 65),(R Z4838 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1547 u90 90),Z5587,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2346 u110 110),(R Z6536 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3616,(R Z7253 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u46 Z670 46),Z4980,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1754,(R Z5748 u117 117),Z1754,Z1754⟩,⟨Z2610,(R (R Z6753 u24 24) u68 68),Z2610,Z2610⟩,⟨Z3864,(R Z7588 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R Z913 u84 84),(R Z5271 u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1922 u117 117),(R (R Z5988 u24 24) u68 68),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2957 121),(R (R Z6879 u52 52) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4266 u90 90),(R (R Z7768 u28 28) u52 52),(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨Z267,(R Z4734 u76 76),Z267,Z267⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5467 u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2160 u58 58),Z6372,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3422,(R Z7131 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4861 u76 76) u106 106),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R Z5637 u63 63) u127 127),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R Z2425 u63 63),Z6604,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3665,Z7289,Z3665,Z3665⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5012 u106 106) u107 107),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1803,(R Z5772 u106 106),Z1803,Z1803⟩,⟨Z2660,(R Z6797 u68 68),Z2660,Z2660⟩,⟨(R Z4002 u76 76),(R (R Z7633 u24 24) u28 28),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩,⟨⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R Z5302 u63 63) u127 127),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,⟨Z1963,Z6048,Z1963,Z1963⟩,⟨(R u121 Z3046 121),Z6912,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4366 u63 63) u127 127),(R Z7835 u52 52),(R (R Z4366 u63 63) u127 127),(R (R Z4366 u63 63) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4399,(R Z7852 u52 52),(R u1 Z7 1)⟩,⟨Z1032,(R (R Z5317 u90 90) u106 106),Z1032,Z1032⟩,⟨(R Z1974 u110 110),Z6068,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6968,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z287,(R Z4740 u76 76),Z287,Z287⟩,⟨Z1358,(R Z5475 u107 107),Z1358,Z1358⟩,⟨Z2212,Z6400,Z2212,Z2212⟩,⟨Z3433,(R Z7136 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z493,(R (R (R (R Z4867 u63 63) u76 76) u106 106) u127 127),Z493,Z493⟩,⟨(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R (R Z5649 u63 63) u117 117) u127 127),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6628,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3696,Z7336,Z3696,Z3696⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5017 u106 106) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1817 u107 107),(R (R Z5784 u106 106) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2694,(R (R Z6807 u24 24) u68 68),Z2694,Z2694⟩,⟨(R (R Z4012 u76 76) u106 106),(R (R Z7688 u24 24) u28 28),(R (R Z4012 u76 76) u106 106),(R (R Z4012 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4506,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z5355 u90 90),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u71 Z2012 71),Z6136,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7019,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1390,Z5516,Z1390,Z1390⟩,⟨Z2257,(R Z6456 u28 28),Z2257,Z2257⟩,⟨Z3517,(R Z7168 u52 52),Z3517,Z3517⟩⟩,⟨⟨Z555,(R Z4921 u90 90),Z555,Z555⟩,⟨(R u1 Z1666 1),Z5691,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u80 Z2500 80),Z6690,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3778,Z7497,Z3778,Z3778⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z5199 u90 90) u107 107),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1849,(R Z5824 u117 117),Z1849,Z1849⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R (R Z6837 u24 24) u52 52) u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z4068,(R (R Z7716 u24 24) u52 52),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4570 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1125,(R (R Z5382 u90 90) u107 107),Z1125,Z1125⟩,⟨Z2057,Z6200,Z2057,Z2057⟩,⟨Z3323,(R Z7058 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4806 u76 76),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1495,(R (R (R Z5550 u63 63) u106 106) u127 127),Z1495,Z1495⟩,⟨Z2295,(R Z6508 u24 24),Z2295,Z2295⟩,⟨Z3589,(R Z7227 u24 24),Z3589,Z3589⟩⟩,⟨⟨Z635,(R (R Z4948 u90 90) u117 117),Z635,Z635⟩,⟨Z1726,(R (R Z5721 u107 107) u117 117),Z1726,Z1726⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6737 u24 24) u68 68),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3832,Z7535,Z3832,Z3832⟩⟩,⟨⟨Z864,(R Z5249 u107 107),Z864,Z864⟩,⟨Z1888,(R (R Z5868 u63 63) u127 127),Z1888,Z1888⟩,⟨(R u57 Z2945 57),(R (R Z6861 u52 52) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4195,(R Z7750 u28 28),Z4195,Z4195⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4648 u63 63) u127 127),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1235,(R Z5439 u117 117),Z1235,Z1235⟩,⟨(R u57 Z2091 57),Z6264,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3376,(R Z7105 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4845 u76 76) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1574,(R Z5604 u117 117),Z1574,Z1574⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6560 u28 28),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3635,Z7266,Z3635,Z3635⟩⟩,⟨⟨(R u80 Z689 80),Z4991,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1763 u106 106),(R (R Z5755 u106 106) u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2634 u52 52),(R Z6760 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3915,(R Z7593 u28 28),Z3915,Z3915⟩⟩,⟨⟨(R u20 Z921 20),(R Z5279 u107 107),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1928,(R Z6008 u68 68),Z1928,Z1928⟩,⟨(R u121 Z2962 121),(R Z6891 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4286 u90 90),Z7808,(R Z4286 u90 90),(R Z4286 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4427,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1047,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1047,Z1047⟩,⟨(R u7 Z1981 7),Z6084,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3105,Z6977,Z3105,Z3105⟩⟩,⟨⟨Z292,(R Z4745 u76 76),Z292,Z292⟩,⟨Z1370,(R Z5484 u117 117),Z1370,Z1370⟩,⟨Z2245,(R Z6410 u28 28),Z2245,Z2245⟩,⟨Z3443,Z7147,Z3443,Z3443⟩⟩,⟨⟨Z503,(R (R Z4871 u76 76) u107 107),Z503,Z503⟩,⟨(R u80 Z1640 80),(R (R Z5662 u63 63) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6642,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3715,Z7342,Z3715,Z3715⟩⟩,⟨⟨(R u71 Z751 71),(R Z5023 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1822,(R Z5794 u107 107),Z1822,Z1822⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6816 u52 52) u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨(R Z4027 u76 76),(R (R Z7692 u24 24) u28 28),(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4519 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,(R (R Z5363 u90 90) u106 106),Z1108,Z1108⟩,⟨(R u71 Z2019 71),Z6148,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3200 126),Z7039,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4789 u76 76) u90 90) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1427,Z5525,Z1427,Z1427⟩,⟨Z2261,Z6472,Z2261,Z2261⟩,⟨Z3527,Z7202,Z3527,Z3527⟩⟩,⟨⟨Z599,Z4931,Z599,Z599⟩,⟨(R u65 Z1694 65),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),Z6708,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3787,(R Z7515 u24 24),Z3787,Z3787⟩⟩,⟨⟨(R u1 Z817 1),(R Z5212 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1856,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1856,Z1856⟩,⟨Z2838,(R (R Z6842 u28 28) u68 68),Z2838,Z2838⟩,⟨(R Z4082 u106 106),(R (R Z7732 u24 24) u52 52),(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4587 u63 63) u106 106) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),(R (R Z5393 u90 90) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2069,Z6208,Z2069,Z2069⟩,⟨Z3333,Z7086,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4822 u76 76) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1499,(R (R Z5565 u63 63) u127 127),Z1499,Z1499⟩,⟨Z2332,(R Z6516 u24 24),Z2332,Z2332⟩,⟨Z3606,(R Z7243 u24 24),Z3606,Z3606⟩⟩,⟨⟨Z649,(R Z4956 u106 106),Z649,Z649⟩,⟨Z1735,(R (R Z5731 u63 63) u127 127),Z1735,Z1735⟩,⟨Z2596,(R Z6741 u68 68),Z2596,Z2596⟩,⟨Z3854,(R Z7566 u52 52),Z3854,Z3854⟩⟩,⟨⟨(R u20 Z877 20),Z5260,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1897,(R Z5960 u68 68),Z1897,Z1897⟩,⟨(R u121 Z2949 121),(R (R Z6867 u52 52) u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4215 u106 106),(R Z7759 u28 28),(R Z4215 u106 106),(R Z4215 u106 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4671 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z5453 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),Z6280,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3385,(R Z7121 u24 24),Z3385,Z3385⟩⟩,⟨⟨Z453,(R (R Z4850 u76 76) u107 107),Z453,Z453⟩,⟨Z1580,(R (R Z5613 u106 106) u117 117),Z1580,Z1580⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6572,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3647,Z7278,Z3647,Z3647⟩⟩,⟨⟨Z705,(R Z5002 u106 106),Z705,Z705⟩,⟨Z1779,(R (R (R (R Z5760 u63 63) u106 106) u107 107) u127 127),Z1779,Z1779⟩,⟨Z2643,(R (R Z6768 u24 24) u68 68),Z2643,Z2643⟩,⟨(R Z3976 u76 76),(R Z7616 u52 52),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨Z958,(R Z5288 u117 117),Z958,Z958⟩,⟨Z1951,(R Z6018 u68 68),Z1951,Z1951⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6904,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4319,Z7823,Z4319,Z4319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4474 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5341 u90 90),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u7 Z1990 7),Z6104,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3115,(R Z6986 u24 24),Z3115,Z3115⟩⟩,⟨⟨Z296,(R (R (R Z4750 u63 63) u76 76) u127 127),Z296,Z296⟩,⟨Z1376,(R Z5490 u117 117),Z1376,Z1376⟩,⟨Z2249,Z6428,Z2249,Z2249⟩,⟨Z3449,Z7154,Z3449,Z3449⟩⟩,⟨⟨Z519,(R Z4881 u76 76),Z519,Z519⟩,⟨(R u80 Z1646 80),(R Z5670 u106 106),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u46 Z2465 46),Z6656,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3752,(R Z7355 u28 28),Z3752,Z3752⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z5046 u63 63) u127 127),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1829,(R Z5802 u107 107),Z1829,Z1829⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6825 u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨(R (R (R Z4046 u63 63) u76 76) u127 127),(R (R Z7696 u24 24) u28 28),(R (R (R Z4046 u63 63) u76 76) u127 127),(R (R (R Z4046 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4549 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1114,Z1114⟩,⟨Z2024,Z6160,Z2024,Z2024⟩,⟨(R u126 Z3208 126),(R Z7043 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4793 u76 76) u90 90),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5535,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2268,(R Z6488 u52 52),Z2268,Z2268⟩,⟨Z3534,Z7210,Z3534,Z3534⟩⟩,⟨⟨Z621,(R Z4939 u90 90),Z621,Z621⟩,⟨(R u65 Z1701 65),(R Z5711 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),(R (R Z6721 u28 28) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3805,(R (R Z7520 u24 24) u52 52),Z3805,Z3805⟩⟩,⟨⟨(R u65 Z845 65),(R Z5225 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1866 u68 68),(R (R Z5846 u63 63) u127 127),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R Z6846 u28 28) u52 52) u68 68),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨(R Z4088 u107 107),(R Z7741 u28 28),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4602 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2078,Z6224,Z2078,Z2078⟩,⟨Z3351,Z7092,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z415 65),(R Z4832 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1541 126),(R (R Z5580 u63 63) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2342 u110 110),(R (R Z6526 u24 24) u52 52),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3613,(R Z7249 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z657,(R Z4969 u106 106),Z657,Z657⟩,⟨Z1744,(R (R Z5737 u63 63) u127 127),Z1744,Z1744⟩,⟨Z2605,(R Z6745 u68 68),Z2605,Z2605⟩,⟨Z3861,(R Z7583 u24 24),Z3861,Z3861⟩⟩,⟨⟨Z909,(R (R Z5268 u106 106) u107 107),Z909,Z909⟩,⟨Z1919,(R Z5976 u68 68),Z1919,Z1919⟩,⟨(R u121 Z2954 121),(R Z6874 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4248,(R (R Z7764 u28 28) u52 52),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4716 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1279 121),(R (R Z5464 u106 106) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2149 46),(R Z6358 u24 24),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3412,(R Z7128 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z462,(R (R (R Z4858 u63 63) u76 76) u127 127),Z462,Z462⟩,⟨(R (R Z1601 u87 87) u127 127),Z5627,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2402,Z6588,Z2402,Z2402⟩,⟨Z3656,(R Z7285 u52 52),Z3656,Z3656⟩⟩,⟨⟨(R u7 Z722 7),Z5007,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1791,(R (R (R Z5767 u63 63) u106 106) u127 127),Z1791,Z1791⟩,⟨Z2648,(R Z6793 u68 68),Z2648,Z2648⟩,⟨(R Z3990 u76 76),(R Z7628 u52 52),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z5294 u117 117),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1957,(R Z6028 u68 68),Z1957,Z1957⟩,⟨(R u57 Z3032 57),Z6909,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4334 u107 107),(R Z7828 u52 52),(R Z4334 u107 107),(R Z4334 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4490,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1082,(R Z5350 u90 90),Z1082,Z1082⟩,⟨(R u7 Z1996 7),(R Z6126 u24 24),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3119,(R Z6996 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u7 Z305 7),(R Z4773 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1384,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1384,Z1384⟩,⟨Z2253,(R Z6444 u52 52),Z2253,Z2253⟩,⟨Z3505,Z7159,Z3505,Z3505⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z4893 u63 63) u76 76) u127 127),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u80 Z1652 80),(R Z5678 u107 107),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u80 Z2490 80),Z6672,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3757,(R Z7390 u52 52),Z3757,Z3757⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z5193 u90 90),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R Z1844 u52 52),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6832 u24 24) u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4060 u90 90),(R Z7708 u24 24),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4556 u106 106) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1119,(R (R Z5377 u90 90) u106 106),Z1119,Z1119⟩,⟨(R u56 Z2044 56),Z6184,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3306 126),Z7047,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5544 u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z6498 u24 24),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3568,Z7222,Z3568,Z3568⟩⟩,⟨⟨Z628,(R (R Z4943 u90 90) u107 107),Z628,Z628⟩,⟨Z1712,(R (R (R Z5716 u63 63) u106 106) u127 127),Z1712,Z1712⟩,⟨Z2560,(R (R Z6729 u52 52) u68 68),Z2560,Z2560⟩,⟨Z3827,(R Z7526 u28 28),Z3827,Z3827⟩⟩,⟨⟨(R u65 Z853 65),(R Z5237 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1870 u68 68),(R (R Z5856 u63 63) u127 127),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R Z6856 u68 68),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64)⟩,⟨Z4114,(R Z7745 u28 28),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R Z2082 u120 120),Z6248,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3359,Z7100,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4839 u76 76) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,(R Z5588 u106 106),Z1553,Z1553⟩,⟨Z2347,(R Z6538 u28 28),Z2347,Z2347⟩,⟨Z3617,(R Z7254 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u80 Z679 80),(R Z4981 u106 106),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1757,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1757,Z1757⟩,⟨Z2611,(R (R Z6754 u28 28) u68 68),Z2611,Z2611⟩,⟨Z3866,(R Z7589 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5272 u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),(R (R Z5990 u28 28) u68 68),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2958 121),(R Z6880 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4274 u90 90) u106 106),Z7798,(R (R Z4274 u90 90) u106 106),(R (R Z4274 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨Z268,(R Z4736 u76 76),Z268,Z268⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5469 u106 106) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2194,Z6376,Z2194,Z2194⟩,⟨Z3424,(R Z7132 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z4862 u76 76) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1606,Z5638,Z1606,Z1606⟩,⟨(R Z2426 u63 63),Z6610,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3670,(R Z7290 u52 52),Z3670,Z3670⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5013 u106 106),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1813 u107 107),(R (R (R Z5773 u63 63) u106 106) u127 127),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2661,(R Z6798 u68 68),Z2661,Z2661⟩,⟨(R Z4003 u76 76),(R Z7638 u24 24),(R Z4003 u76 76),(R Z4003 u76 76)⟩⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R Z5306 u63 63) u127 127),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z1966,Z6052,Z1966,Z1966⟩,⟨(R u121 Z3048 121),Z6916,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4379,Z7843,Z4379,Z4379⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4402,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1038,(R (R Z5318 u90 90) u107 107),Z1038,Z1038⟩,⟨(R Z1975 u110 110),Z6072,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6974,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z288,(R (R Z4741 u76 76) u106 106),Z288,Z288⟩,⟨(R Z1364 u28 28),(R Z5476 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2242,Z6404,Z2242,Z2242⟩,⟨Z3434,Z7141,Z3434,Z3434⟩⟩,⟨⟨Z497,(R (R Z4868 u76 76) u107 107),Z497,Z497⟩,⟨(R u80 Z1635 80),(R (R Z5652 u63 63) u127 127),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6632,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3708,Z7337,Z3708,Z3708⟩⟩,⟨⟨(R u71 Z746 71),(R Z5019 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1818,(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127),Z1818,Z1818⟩,⟨Z2695,(R (R Z6808 u28 28) u68 68),Z2695,Z2695⟩,⟨(R (R Z4014 u76 76) u107 107),(R (R Z7689 u24 24) u28 28),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4514 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1103,(R Z5356 u90 90),Z1103,Z1103⟩,⟨(R u71 Z2013 71),Z6138,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7021,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4784 u76 76) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1391,Z5521,Z1391,Z1391⟩,⟨Z2258,Z6460,Z2258,Z2258⟩,⟨Z3519,Z7169,Z3519,Z3519⟩⟩,⟨⟨Z561,Z4926,Z561,Z561⟩,⟨(R u1 Z1672 1),(R (R Z5692 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2501 u110 110),Z6692,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3780,(R Z7501 u24 24),Z3780,Z3780⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z5201 u90 90),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1850,(R (R Z5827 u63 63) u127 127),Z1850,Z1850⟩,⟨Z2825,(R (R Z6839 u28 28) u68 68),Z2825,Z2825⟩,⟨Z4074,(R Z7723 u24 24),Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4575 u106 106) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1126,(R (R Z5383 u90 90) u107 107),Z1126,Z1126⟩,⟨Z2058,Z6202,Z2058,Z2058⟩,⟨Z3325,Z7082,Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1496,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1496,Z1496⟩,⟨(R u46 Z2299 46),(R Z6510 u24 24),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3591,Z7234,Z3591,Z3591⟩⟩,⟨⟨Z644,(R Z4950 u90 90),Z644,Z644⟩,⟨Z1729,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1729,Z1729⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6738 u28 28) u68 68),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3833,(R Z7550 u52 52),Z3833,Z3833⟩⟩,⟨⟨(R u20 Z866 20),(R Z5254 u117 117),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1893,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1893,Z1893⟩,⟨(R u57 Z2946 57),(R Z6864 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4199,(R Z7751 u28 28),Z4199,Z4199⟩⟩⟩,⟨⟨⟨Z163,Z4650,Z163,Z163⟩,⟨(R u57 Z1239 57),(R (R Z5442 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),Z6268,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3380,(R Z7108 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z436,(R Z4847 u76 76),Z436,Z436⟩,⟨(R Z1577 u63 63),(R Z5609 u106 106),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z6562 u28 28) u52 52),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3642,Z7267,Z3642,Z3642⟩⟩,⟨⟨(R u80 Z690 80),(R Z4992 u106 106),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R Z1764 u106 106),(R (R Z5756 u106 106) u107 107),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2635 u52 52),(R Z6761 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3931,(R Z7594 u28 28),Z3931,Z3931⟩⟩,⟨⟨(R u20 Z924 20),(R (R Z5281 u107 107) u117 117),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1931,(R Z6012 u68 68),Z1931,Z1931⟩,⟨(R u121 Z2963 121),Z6893,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4294 u90 90),(R Z7810 u52 52),(R Z4294 u90 90),(R Z4294 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4466 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1049,(R (R Z5330 u90 90) u106 106),Z1049,Z1049⟩,⟨(R u7 Z1984 7),Z6092,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3106,Z6979,Z3106,Z3106⟩⟩,⟨⟨Z293,(R Z4746 u76 76),Z293,Z293⟩,⟨Z1372,Z5486,Z1372,Z1372⟩,⟨Z2246,(R Z6412 u28 28),Z2246,Z2246⟩,⟨Z3445,Z7148,Z3445,Z3445⟩⟩,⟨⟨Z514,(R (R (R Z4872 u76 76) u107 107) u117 117),Z514,Z514⟩,⟨(R u80 Z1642 80),(R (R Z5663 u106 106) u107 107),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2454,Z6644,Z2454,Z2454⟩,⟨Z3716,(R (R Z7343 u24 24) u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u80 Z787 80),(R Z5024 u107 107),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1823,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1823,Z1823⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6818 u24 24) u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨(R Z4030 u76 76),(R (R Z7693 u24 24) u28 28),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨Z35,Z4531,Z35,Z35⟩,⟨Z1109,(R Z5366 u90 90),Z1109,Z1109⟩,⟨(R u71 Z2021 71),Z6152,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3201 126),Z7040,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5527,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2262,Z6476,Z2262,Z2262⟩,⟨Z3528,(R Z7204 u24 24),Z3528,Z3528⟩⟩,⟨⟨Z606,Z4935,Z606,Z606⟩,⟨(R u65 Z1695 65),(R (R Z5707 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),(R Z6712 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3789,(R Z7516 u24 24),Z3789,Z3789⟩⟩,⟨⟨(R u1 Z823 1),Z5214,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1858,(R (R Z5837 u63 63) u127 127),Z1858,Z1858⟩,⟨(R Z2851 u63 63),(R (R Z6843 u28 28) u68 68),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨(R Z4083 u106 106),(R Z7734 u28 28),(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4590 u107 107),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u7 Z1143 7),(R Z5395 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2071,Z6212,Z2071,Z2071⟩,⟨Z3335,Z7088,Z3335,Z3335⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4825 u63 63) u76 76) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1530 126),(R (R Z5571 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2334,(R Z6518 u24 24),Z2334,Z2334⟩,⟨Z3609,(R Z7244 u24 24),Z3609,Z3609⟩⟩,⟨⟨Z650,(R Z4957 u107 107),Z650,Z650⟩,⟨Z1738,Z5732,Z1738,Z1738⟩,⟨Z2598,(R Z6742 u68 68),Z2598,Z2598⟩,⟨Z3858,(R Z7568 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u20 Z879 20),Z5261,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1898,(R Z5962 u68 68),Z1898,Z1898⟩,⟨(R u121 Z2951 121),(R Z6869 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4216 u106 106),(R Z7760 u28 28),(R Z4216 u106 106),(R Z4216 u106 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4691 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1274 121),(R Z5454 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6284,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3386,(R Z7123 u24 24),Z3386,Z3386⟩⟩,⟨⟨Z456,(R Z4852 u76 76),Z456,Z456⟩,⟨Z1582,(R (R (R Z5616 u63 63) u106 106) u127 127),Z1582,Z1582⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6576,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3649,Z7279,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z716 7),Z5004,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1787,(R Z5761 u106 106),Z1787,Z1787⟩,⟨Z2645,(R (R Z6769 u28 28) u68 68),Z2645,Z2645⟩,⟨(R Z3983 u76 76),Z7623,(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z5290,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1953,(R Z6020 u68 68),Z1953,Z1953⟩,⟨(R u57 Z3020 57),Z6905,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4322,Z7824,Z4322,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4475 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1074 u117 117),(R (R Z5342 u90 90) u106 106),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1992 7),Z6118,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3116,(R Z6988 u24 24),Z3116,Z3116⟩⟩,⟨⟨Z297,(R (R Z4768 u76 76) u90 90),Z297,Z297⟩,⟨Z1377,(R (R Z5493 u63 63) u127 127),Z1377,Z1377⟩,⟨Z2250,Z6432,Z2250,Z2250⟩,⟨Z3498,Z7155,Z3498,Z3498⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4882 u63 63) u76 76) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u80 Z1649 80),(R (R (R Z5671 u63 63) u106 106) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2485,Z6660,Z2485,Z2485⟩,⟨Z3753,(R Z7357 u28 28),Z3753,Z3753⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z5050 u63 63) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1831,(R (R Z5803 u107 107) u117 117),Z1831,Z1831⟩,⟨Z2735,(R (R Z6827 u52 52) u68 68),Z2735,Z2735⟩,⟨Z4054,(R Z7700 u24 24),Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4551 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1115,(R (R Z5374 u90 90) u106 106),Z1115,Z1115⟩,⟨Z2030,Z6168,Z2030,Z2030⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7044,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z334,(R (R Z4794 u76 76) u90 90),Z334,Z334⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5538 u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2285,Z6492,Z2285,Z2285⟩,⟨Z3563,(R Z7216 u24 24),Z3563,Z3563⟩⟩,⟨⟨Z623,(R Z4940 u90 90),Z623,Z623⟩,⟨(R u65 Z1703 65),(R Z5712 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),(R Z6723 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3823,(R Z7522 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z847 65),Z5228,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1867 u68 68),(R (R (R Z5849 u63 63) u117 117) u127 127),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R Z6847 u28 28) u68 68),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨Z4092,(R Z7742 u28 28),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4603 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5406 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2079 u120 120),Z6232,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3352,(R Z7093 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4834 u76 76) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1542 126),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2344 u110 110),(R Z6530 u24 24),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3614,(R Z7250 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u46 Z659 46),(R Z4970 u107 107),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1750,(R (R Z5742 u63 63) u127 127),Z1750,Z1750⟩,⟨Z2607,(R (R Z6746 u52 52) u68 68),Z2607,Z2607⟩,⟨Z3862,(R Z7584 u24 24),Z3862,Z3862⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5269 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),(R Z5984 u68 68),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2955 121),(R (R Z6876 u52 52) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4252 u63 63) u127 127),(R Z7765 u28 28),(R (R Z4252 u63 63) u127 127),(R (R Z4252 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1280 121),(R Z5465 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,(R Z6360 u24 24),Z2151,Z2151⟩,⟨Z3413,(R Z7129 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z464,(R (R (R Z4859 u76 76) u106 106) u107 107),Z464,Z464⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5628 u117 117),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2408,Z6592,Z2408,Z2408⟩,⟨Z3661,Z7287,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z723 7),(R Z5008 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1794,(R Z5768 u106 106),Z1794,Z1794⟩,⟨Z2649,(R (R Z6795 u24 24) u68 68),Z2649,Z2649⟩,⟨(R Z3994 u76 76),(R Z7630 u52 52),(R Z3994 u76 76),(R Z3994 u76 76)⟩⟩,⟨⟨(R Z969 u87 87),(R (R Z5297 u63 63) u127 127),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1960,Z6036,Z1960,Z1960⟩,⟨(R u57 Z3033 57),Z6910,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4342,Z7829,Z4342,Z4342⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4491,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z5351 u63 63) u90 90) u127 127),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R Z6128 u24 24),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3120,(R (R Z6999 u28 28) u52 52),Z3120,Z3120⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4774 u76 76) u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1386,Z5509,Z1386,Z1386⟩,⟨Z2254,Z6448,Z2254,Z2254⟩,⟨Z3509,Z7163,Z3509,Z3509⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4897 u63 63) u76 76) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1654,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1654,Z1654⟩,⟨Z2497,Z6680,Z2497,Z2497⟩,⟨Z3763,(R Z7491 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z5195 u90 90),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1845,Z5817,Z1845,Z1845⟩,⟨(R u126 Z2815 126),(R (R Z6833 u24 24) u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4062,(R (R Z7710 u24 24) u52 52),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4562 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1121,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1121,Z1121⟩,⟨(R u56 Z2047 56),Z6188,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7048,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4803 u76 76) u106 106),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5545 u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z6500 u24 24),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3569,Z7223,Z3569,Z3569⟩⟩,⟨⟨Z629,(R Z4944 u90 90),Z629,Z629⟩,⟨Z1720,(R Z5718 u107 107),Z1720,Z1720⟩,⟨Z2570,(R Z6731 u68 68),Z2570,Z2570⟩,⟨Z3828,(R Z7527 u28 28),Z3828,Z3828⟩⟩,⟨⟨(R u65 Z854 65),Z5239,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1871,Z1871⟩,⟨(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R Z6857 u68 68),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64)⟩,⟨(R (R Z4119 u63 63) u127 127),(R (R Z7746 u28 28) u52 52),(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4636 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z5417 u63 63) u90 90) u127 127),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2083,(R Z6252 u24 24),Z2083,Z2083⟩,⟨Z3372,Z7102,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4840 u76 76) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1554,(R (R Z5597 u63 63) u127 127),Z1554,Z1554⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6542 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3619,(R (R Z7255 u28 28) u52 52),Z3619,Z3619⟩⟩,⟨⟨(R u80 Z680 80),Z4983,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1759 u106 106),(R (R Z5752 u63 63) u127 127),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2612,(R Z6755 u68 68),Z2612,Z2612⟩,⟨Z3868,(R Z7590 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5273 u106 106) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1924,(R (R Z5992 u28 28) u68 68),Z1924,Z1924⟩,⟨(R u121 Z2959 121),(R (R Z6881 u52 52) u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4275 u90 90) u106 106),Z7799,(R (R Z4275 u90 90) u106 106),(R (R Z4275 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨Z269,(R Z4737 u76 76),Z269,Z269⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5472 u63 63) u106 106) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2196,Z6380,Z2196,Z2196⟩,⟨Z3425,(R Z7133 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z4863 u76 76) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R Z5642 u63 63) u127 127),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R Z2427 u63 63),Z6616,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3689,(R Z7309 u24 24),Z3689,Z3689⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5014 u106 106),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1814,(R Z5777 u106 106),Z1814,Z1814⟩,⟨Z2663,(R Z6801 u68 68),Z2663,Z2663⟩,⟨(R Z4007 u76 76),(R Z7639 u24 24),(R Z4007 u76 76),(R Z4007 u76 76)⟩⟩,⟨⟨(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52)⟩,⟨Z1969,Z6056,Z1969,Z1969⟩,⟨(R u121 Z3059 121),Z6920,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨Z4380,(R Z7844 u52 52),Z4380,Z4380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4408 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1044,(R Z5319 u90 90),Z1044,Z1044⟩,⟨(R Z1976 u110 110),Z6076,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6975,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z290,(R (R Z4742 u76 76) u107 107),Z290,Z290⟩,⟨Z1368,(R (R Z5477 u107 107) u117 117),Z1368,Z1368⟩,⟨Z2243,(R Z6406 u24 24),Z2243,Z2243⟩,⟨Z3437,Z7145,Z3437,Z3437⟩⟩,⟨⟨Z499,(R (R Z4869 u76 76) u107 107),Z499,Z499⟩,⟨Z1637,(R Z5653 u106 106),Z1637,Z1637⟩,⟨(R Z2451 u127 127),Z6636,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3712,Z7338,Z3712,Z3712⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5020 u63 63) u106 106) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1819,(R (R (R Z5788 u63 63) u106 106) u127 127),Z1819,Z1819⟩,⟨Z2700,(R Z6814 u68 68),Z2700,Z2700⟩,⟨(R Z4022 u76 76),(R (R Z7690 u24 24) u28 28),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4515 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,(R Z5357 u90 90),Z1105,Z1105⟩,⟨(R u71 Z2016 71),Z6142,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3197 126),Z7035,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4785 u76 76) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1392,(R Z5522 u106 106),Z1392,Z1392⟩,⟨Z2259,Z6464,Z2259,Z2259⟩,⟨Z3521,(R Z7170 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4927 u106 106),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u65 Z1689 65),(R (R Z5697 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,(R Z6694 u52 52),Z2507,Z2507⟩,⟨Z3783,(R (R Z7512 u24 24) u28 28),Z3783,Z3783⟩⟩,⟨⟨Z811,(R Z5206 u90 90),Z811,Z811⟩,⟨Z1852,(R (R Z5831 u63 63) u127 127),Z1852,Z1852⟩,⟨(R u56 Z2826 56),(R (R Z6840 u28 28) u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z4078,(R (R Z7725 u24 24) u52 52),Z4078,Z4078⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4582 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1127,(R (R Z5385 u90 90) u107 107),Z1127,Z1127⟩,⟨Z2061,Z6204,Z2061,Z2061⟩,⟨Z3326,(R Z7084 u24 24),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4816 u76 76) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1497,Z5561,Z1497,Z1497⟩,⟨(R u46 Z2304 46),(R Z6512 u24 24),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3593,(R (R Z7238 u24 24) u28 28),Z3593,Z3593⟩⟩,⟨⟨Z646,(R (R (R Z4951 u63 63) u90 90) u127 127),Z646,Z646⟩,⟨Z1732,Z5725,Z1732,Z1732⟩,⟨Z2589,(R Z6739 u68 68),Z2589,Z2589⟩,⟨Z3835,(R Z7559 u52 52),Z3835,Z3835⟩⟩,⟨⟨(R u20 Z868 20),(R (R Z5257 u63 63) u127 127),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1894,(R Z5956 u68 68),Z1894,Z1894⟩,⟨(R u57 Z2947 57),(R Z6865 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4206,(R (R Z7752 u28 28) u52 52),Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4654,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5444 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2099 57),Z6272,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3382,Z7114,Z3382,Z3382⟩⟩,⟨⟨Z440,(R (R (R Z4848 u63 63) u76 76) u127 127),Z440,Z440⟩,⟨(R Z1578 u63 63),(R Z5611 u106 106),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z6564 u28 28) u52 52),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3644,Z7268,Z3644,Z3644⟩⟩,⟨⟨(R u80 Z692 80),Z4994,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1765,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1765,Z1765⟩,⟨(R Z2637 u52 52),(R (R Z6762 u52 52) u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨(R Z3974 u76 76),(R (R Z7595 u28 28) u52 52),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨(R u20 Z926 20),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1937,(R Z6014 u68 68),Z1937,Z1937⟩,⟨(R u121 Z2964 121),Z6895,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4306 u90 90),(R Z7813 u52 52),(R Z4306 u90 90),(R Z4306 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4467 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1054,(R Z5338 u90 90),Z1054,Z1054⟩,⟨(R u7 Z1986 7),Z6100,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3107,(R (R Z6982 u24 24) u28 28),Z3107,Z3107⟩⟩,⟨⟨Z294,(R (R Z4747 u76 76) u117 117),Z294,Z294⟩,⟨Z1373,(R (R Z5487 u63 63) u127 127),Z1373,Z1373⟩,⟨Z2247,Z6416,Z2247,Z2247⟩,⟨Z3446,Z7149,Z3446,Z3446⟩⟩,⟨⟨Z515,(R (R Z4874 u76 76) u107 107),Z515,Z515⟩,⟨Z1643,(R Z5665 u106 106),Z1643,Z1643⟩,⟨(R u46 Z2456 46),(R Z6646 u52 52),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3725,(R Z7348 u24 24),Z3725,Z3725⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z5035 u63 63) u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1825,(R Z5800 u107 107),Z1825,Z1825⟩,⟨(R Z2716 u84 84),(R (R Z6819 u28 28) u68 68),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨(R (R Z4035 u76 76) u117 117),(R (R Z7694 u24 24) u28 28),(R (R Z4035 u76 76) u117 117),(R (R Z4035 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4539 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1112,(R Z5371 u90 90),Z1112,Z1112⟩,⟨(R u71 Z2022 71),Z6154,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3204 126),Z7041,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4791 u76 76) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5531 u63 63) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2264,Z6480,Z2264,Z2264⟩,⟨Z3530,(R Z7205 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z609,(R (R Z4936 u63 63) u127 127),Z609,Z609⟩,⟨(R u65 Z1698 65),(R Z5709 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),(R Z6713 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3801,(R Z7517 u24 24),Z3801,Z3801⟩⟩,⟨⟨(R u65 Z840 65),Z5216,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1861,Z5841,Z1861,Z1861⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R Z6844 u28 28) u68 68),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨(R Z4084 u106 106),(R Z7737 u28 28),(R Z4084 u106 106),(R Z4084 u106 106)⟩⟩⟩,⟨⟨⟨Z88,(R Z4594 u107 107),Z88,Z88⟩,⟨(R u7 Z1145 7),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2074,Z6216,Z2074,Z2074⟩,⟨Z3337,Z7090,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z398 1),(R Z4827 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1535 126),(R (R Z5576 u63 63) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2336,(R Z6522 u24 24),Z2336,Z2336⟩,⟨Z3610,(R Z7245 u24 24),Z3610,Z3610⟩⟩,⟨⟨Z651,(R (R Z4965 u63 63) u127 127),Z651,Z651⟩,⟨Z1739,(R Z5734 u117 117),Z1739,Z1739⟩,⟨Z2599,(R Z6743 u68 68),Z2599,Z2599⟩,⟨Z3859,(R (R Z7578 u24 24) u28 28),Z3859,Z3859⟩⟩,⟨⟨Z882,Z5266,Z882,Z882⟩,⟨Z1899,(R Z5964 u68 68),Z1899,Z1899⟩,⟨(R u121 Z2952 121),(R Z6870 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4223,(R (R Z7761 u28 28) u52 52),Z4223,Z4223⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4706 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1276 121),Z5457,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2141 46),Z6292,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3388,(R Z7124 u24 24),Z3388,Z3388⟩⟩,⟨⟨Z459,(R Z4853 u76 76),Z459,Z459⟩,⟨Z1591,(R Z5620 u107 107),Z1591,Z1591⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6580,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3651,Z7283,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z719 7),Z5005,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1788,(R Z5762 u106 106),Z1788,Z1788⟩,⟨Z2646,(R Z6775 u68 68),Z2646,Z2646⟩,⟨(R (R Z3986 u76 76) u90 90),(R Z7625 u52 52),(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5291 u63 63) u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1954,(R (R Z6022 u52 52) u68 68),Z1954,Z1954⟩,⟨(R u57 Z3021 57),(R Z6906 u24 24),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4330 u106 106),(R Z7825 u52 52),(R Z4330 u106 106),(R Z4330 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4478 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5346 u90 90),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u7 Z1993 7),Z6120,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3117,(R (R Z6990 u24 24) u52 52),Z3117,Z3117⟩⟩,⟨⟨Z298,(R Z4771 u76 76),Z298,Z298⟩,⟨Z1378,(R (R Z5498 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2251,Z6436,Z2251,Z2251⟩,⟨Z3500,(R Z7156 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4887 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1650,(R Z5673 u107 107),Z1650,Z1650⟩,⟨(R u80 Z2487 80),Z6664,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3754,(R (R Z7360 u28 28) u52 52),Z3754,Z3754⟩⟩,⟨⟨(R u80 Z800 80),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1833,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1833,Z1833⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R (R Z6829 u24 24) u28 28) u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4055,(R Z7705 u24 24),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4554 u106 106) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1116,(R (R Z5375 u90 90) u106 106),Z1116,Z1116⟩,⟨Z2041,Z6172,Z2041,Z2041⟩,⟨(R u126 Z3302 126),Z7045,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1447,(R (R Z5541 u63 63) u127 127),Z1447,Z1447⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R Z6494 u24 24) u28 28),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3564,(R Z7217 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z625,(R Z4941 u90 90),Z625,Z625⟩,⟨(R u65 Z1704 65),(R (R Z5713 u106 106) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),(R Z6725 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3824,(R Z7523 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5234 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1868 u68 68),(R (R Z5852 u63 63) u127 127),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6852 u68 68),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z4098,(R Z7743 u28 28),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4614 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1222,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1222,Z1222⟩,⟨(R Z2080 u120 120),Z6240,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3353,(R Z7096 u24 24),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1546 126),(R (R Z5586 u63 63) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2345 u110 110),(R Z6532 u24 24),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3615,(R Z7252 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z4978 u63 63) u127 127),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1751,(R (R Z5746 u63 63) u127 127),Z1751,Z1751⟩,⟨Z2608,(R Z6751 u68 68),Z2608,Z2608⟩,⟨Z3863,(R (R Z7586 u24 24) u52 52),Z3863,Z3863⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5270 u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),(R (R Z5986 u24 24) u68 68),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2956 121),(R Z6878 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4254 u90 90),(R (R Z7766 u28 28) u52 52),(R Z4254 u90 90),(R Z4254 u90 90)⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4731 u63 63) u127 127),Z247,Z247⟩,⟨(R Z1282 u90 90),(R Z5466 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u46 Z2154 46),(R Z6364 u28 28),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3415,(R Z7130 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4860 u76 76) u106 106),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5631 u63 63) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2423,Z6600,Z2423,Z2423⟩,⟨Z3663,(R Z7288 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5011 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1797,(R (R Z5770 u106 106) u117 117),Z1797,Z1797⟩,⟨Z2658,(R (R Z6796 u28 28) u68 68),Z2658,Z2658⟩,⟨(R Z3995 u76 76),(R Z7632 u52 52),(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩,⟨⟨(R u20 Z973 20),Z5301,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1962,Z6040,Z1962,Z1962⟩,⟨(R u57 Z3034 57),Z6911,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4350,(R Z7830 u52 52),Z4350,Z4350⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4494,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5352 u90 90),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R Z6130 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3121,Z7009,Z3121,Z3121⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4775 u76 76) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1388,Z5510,Z1388,Z1388⟩,⟨Z2255,(R Z6450 u24 24),Z2255,Z2255⟩,⟨Z3510,(R Z7165 u52 52),Z3510,Z3510⟩⟩,⟨⟨Z548,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),Z548,Z548⟩,⟨Z1659,(R (R Z5686 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u80 Z2498 80),(R Z6684 u52 52),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3775,Z7494,Z3775,Z3775⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z5196 u90 90),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1846,Z5821,Z1846,Z1846⟩,⟨(R u126 Z2816 126),(R (R Z6834 u24 24) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4064,(R Z7713 u24 24),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4566 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1123,(R (R Z5380 u90 90) u106 106),Z1123,Z1123⟩,⟨(R u56 Z2049 56),(R Z6190 u24 24),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3319,(R Z7051 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4804 u76 76) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5546 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6502 u24 24),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3570,Z7224,Z3570,Z3570⟩⟩,⟨⟨Z631,(R Z4946 u90 90),Z631,Z631⟩,⟨Z1723,(R Z5719 u107 107),Z1723,Z1723⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6734 u68 68),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3829,(R (R Z7529 u28 28) u52 52),Z3829,Z3829⟩⟩,⟨⟨(R u65 Z856 65),Z5241,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1876,(R (R Z5862 u63 63) u127 127),Z1876,Z1876⟩,⟨(R u57 Z2939 57),(R Z6858 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4120 u63 63) u127 127),(R Z7748 u28 28),(R (R Z4120 u63 63) u127 127),(R (R Z4120 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z4646 u63 63) u127 127),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R Z5430 u63 63) u127 127),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u57 Z2086 57),(R Z6256 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3373,Z7103,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z428 65),(R Z4842 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1564,(R Z5598 u106 106),Z1564,Z1564⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6548 u28 28),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3620,Z7258,Z3620,Z3620⟩⟩,⟨⟨(R u80 Z681 80),Z4986,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R Z1760 u106 106),(R (R Z5753 u106 106) u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2613,(R Z6756 u68 68),Z2613,Z2613⟩,⟨Z3875,(R Z7591 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5275 u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1925,(R Z6002 u68 68),Z1925,Z1925⟩,⟨(R u121 Z2960 121),(R (R Z6883 u52 52) u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4276 u90 90) u106 106),(R Z7801 u52 52),(R (R Z4276 u90 90) u106 106),(R (R Z4276 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨Z270,(R Z4738 u76 76),Z270,Z270⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5473 u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2198,Z6384,Z2198,Z2198⟩,⟨Z3427,(R Z7134 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z4864 u76 76) u106 106) u117 117),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5643 u117 117),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2429,Z6620,Z2429,Z2429⟩,⟨Z3690,(R Z7322 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5015 u106 106),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1815 u107 107),(R (R (R Z5778 u63 63) u106 106) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2664,(R Z6802 u68 68),Z2664,Z2664⟩,⟨(R (R Z4010 u76 76) u106 106),(R (R Z7641 u24 24) u52 52),(R (R Z4010 u76 76) u106 106),(R (R Z4010 u76 76) u106 106)⟩⟩,⟨⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R Z5312 u63 63) u127 127),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,⟨(R Z1971 u110 110),(R Z6058 u24 24),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6921 u24 24),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,⟨(R Z4383 u106 106),(R Z7846 u52 52),(R Z4383 u106 106),(R Z4383 u106 106)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28699 ok28699)
