import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s37329 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391829) (lf 96766150443016) (lf 155653)) (node (lf 57727112224777) (lf 1035913683047710748) (lf 1044936279760633894) (lf 57727112224777)) (node (lf 99135754527527676485861384) (lf 14227767348) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16644907208) (lf 134699570216972) (lf 16644907208) (lf 16644907208))) (node (node (lf 1269899) (lf 85771235524636) (lf 90169349013516) (lf 1269899)) (node (lf 11879702699) (lf 1008900880973791272) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 8265060181606887161914) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 1130514567479771162) (lf 974947) (lf 974947))) (node (node (lf 14161207443) (lf 119856096297012) (lf 882802288551657492) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 1117009263874179112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967005335) (lf 954873078876897352) (lf 14967005335) (lf 14967005335)) (node (lf 2056379) (lf 1130525563401519142) (lf 2056379) (lf 2056379))) (node (node (lf 14966579355) (lf 14228185172) (lf 130853024677926) (lf 14966579355)) (node (lf 106115557171377) (lf 954857685714108460) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345490641) (lf 136354475212896) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309863) (lf 1130517868833275972) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204363) (lf 3514795) (lf 8560027915313891016712) (lf 1204363)) (node (lf 129204361715875) (lf 102265050841116) (lf 8560262124484747264048) (lf 129204361715875)) (node (lf 50033081294923) (lf 16643981364) (lf 50033081294923) (lf 50033081294923)) (node (lf 129207851638955) (lf 134701180551188) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112711552868493) (lf 1116978478823964700) (lf 7969759128750899150860) (lf 112711552868493)) (node (lf 91880723694654925561987088) (lf 837769590141796392) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1712209) (lf 8486511182484352008250) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 16845930564) (lf 2023651) (lf 2023651))) (node (node (lf 5972877321) (lf 1035927979182309430) (lf 1044949469739221012) (lf 5972877321)) (node (lf 103916399648923) (lf 15435874344) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120967257) (lf 9150639012831959007304) (lf 8120967257) (lf 8120967257)) (node (lf 141303889002688) (lf 1103509463463952426) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12013854883) (lf 1117015860944044043) (lf 111063425695806) (lf 12013854883)) (node (lf 14161633475) (lf 9150638997438796218412) (lf 14161633475) (lf 14161633475)) (node (lf 59930430971941) (lf 134699301371912) (lf 59930430971941) (lf 59930430971941)) (node (lf 3211569) (lf 1103496271471706186) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 101164197134344) (lf 4630814725)) (node (lf 11068532859376786292772) (lf 8633995046589074866204) (lf 936856480001867844) (lf 11068532859376786292772)) (node (lf 129207314768067) (lf 8634031089679745056822) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315497005) (lf 134705744510996) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187975) (lf 126453166161960) (lf 11006148628) (lf 1187975)) (node (lf 12282388643) (lf 102261292744744) (lf 12282388643) (lf 12282388643)) (node (lf 1008921229322190992) (lf 112163071557696) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023543) (lf 1103478676735262756) (lf 2023543) (lf 2023543))) (node (node (lf 120407194837147) (lf 12483387450) (lf 90170288537626) (lf 120407194837147)) (node (lf 1564735) (lf 6863008545114027376684) (lf 1564735) (lf 1564735)) (node (lf 50033349713947) (lf 126457528238156) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227913) (lf 1103500667773452336) (lf 3227913) (lf 3227913))) (node (node (lf 94569074278532) (lf 15704342539) (lf 130855440597066) (lf 94569074278532)) (node (lf 117111478853765) (lf 1008908577555300404) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608643239) (lf 101164197568520) (lf 128108608643239) (lf 128108608643239)) (node (lf 3244351) (lf 1103512766159634536) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2751537157) (lf 3187075) (lf 1044909887320539144) (lf 2751537157)) (node (lf 8707709976289488486564) (lf 123155772080156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124496039062568972) (lf 7379562422871689527354) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1076488969238724782) (lf 1103496267982045206) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3288473613) (lf 1008900880973791243) (lf 855774093314916372) (lf 3288473613)) (node (lf 11437512780695877238806) (lf 109957874253864) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698569875) (lf 1035933474257403968) (lf 14698569875) (lf 14698569875)) (node (lf 141303956299993) (lf 1130534359360454692) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1279038238836817932) (lf 112159514984524) (lf 936849887898239002) (lf 1279038238836817932)) (node (lf 7084410014100092207262) (lf 864785693166534700) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1576312102422429726) (lf 128657088397396) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3293463) (lf 138003608961118) (lf 3293463) (lf 3293463))) (node (node (lf 100617059360931) (lf 1116978477548240924) (lf 792723699068698660) (lf 100617059360931)) (node (lf 48933166964805) (lf 981894675969933364) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731273269289) (lf 1103512759717183496) (lf 57731273269289) (lf 57731273269289)) (node (lf 3293511) (lf 74771488473096) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548883) (lf 3539285) (lf 111059801817096) (lf 548883)) (node (lf 10920940892388331913224) (lf 819740900799725596) (lf 8560262118987189125158) (lf 10920940892388331913224)) (node (lf 128107668906181) (lf 1117012562409111604) (lf 128107668906181) (lf 128107668906181)) (node (lf 61030076801067) (lf 1130514566540247052) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 24740957921293) (lf 954848891969896476) (lf 12349177868) (lf 24740957921293)) (node (lf 11745452199) (lf 1116987273641295912) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 8043735281518988918842) (lf 6375989323) (lf 6375989323)) (node (lf 1007699) (lf 16845668388) (lf 1007699) (lf 1007699))) (node (node (lf 29139004465171) (lf 136348502523956) (lf 12348604436) (lf 29139004465171)) (node (lf 136352328261814) (lf 1035947767908483112) (lf 136352328261814) (lf 136352328261814)) (node (lf 135254427451542) (lf 8265123239698251857992) (lf 135254427451542) (lf 135254427451542)) (node (lf 2056429) (lf 1103478677137915946) (lf 2056429) (lf 2056429))) (node (node (lf 1335331) (lf 1008926172627337306) (lf 11811733552) (lf 1335331)) (node (lf 1153027620231151800) (lf 8486484153190006341676) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589619408) (lf 1117021358502264932) (lf 140752589619408) (lf 140752589619408)) (node (lf 3522857) (lf 1103512763743715396) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597587) (lf 3424613) (lf 7674593206973476683784) (lf 1597587)) (node (lf 8633859947400709554314) (lf 864776897073512476) (lf 111063023042630) (lf 8633859947400709554314)) (node (lf 58829979607107) (lf 8633913996089433210934) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224435015574619766954) (lf 134701985955860) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 112711552966797) (lf 94567328481320) (lf 8560081960708442816524) (lf 112711552966797)) (node (lf 105564995961004) (lf 981884780365135912) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510223433) (lf 12483067962) (lf 6510223433) (lf 6510223433)) (node (lf 2056403) (lf 16845979722) (lf 2056403) (lf 2056403))) (node (node (lf 1269787) (lf 900822184887795723) (lf 96767089967126) (lf 1269787)) (node (lf 102816351084699) (lf 819749693805723692) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711885013) (lf 954875277900152908) (lf 16711885013) (lf 16711885013)) (node (lf 3227907) (lf 101166881923120) (lf 3227907) (lf 3227907))) (node (node (lf 8338730055520019054755) (lf 126453166162020) (lf 127556100358206) (lf 8338730055520019054755)) (node (lf 55530505150531) (lf 900819985864507444) (lf 55530505150531) (lf 55530505150531)) (node (lf 107598678058756990325784612) (lf 1130488177992351752) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3391797) (lf 1130525565817438282) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 999900281473581064) (lf 11074117765)) (node (lf 97318390292645) (lf 8265096193911231774748) (lf 8560226106682844512324) (lf 97318390292645)) (node (lf 8634058124478226456714) (lf 8634058111277509328950) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 130307833036972) (lf 16442900502) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1302667) (lf 1105960) (lf 1507348) (lf 1302667)) (node (lf 837769598262853778) (lf 12482723880) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6107603027) (lf 9150539929242110165056) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 138001058660388) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407194820755) (lf 954873077803057163) (lf 107762474844186) (lf 120407194820755)) (node (lf 34638576148527) (lf 8264961094718503436332) (lf 34638576148527) (lf 34638576148527)) (node (lf 12765696388194831515674) (lf 8265123246295321624660) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195149) (lf 1130534360165761072) (lf 3195149) (lf 3195149))) (node (node (lf 1368103) (lf 16644137080) (lf 127558247841886) (lf 1368103)) (node (lf 918844288368394372) (lf 900825483422728244) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1071984270166999206) (lf 1130511267736879112) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3408193) (lf 7010393326728413020168) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 8560262102494514708488) (lf 79791760605864921497911300)) (node (lf 8707709976289488437388) (lf 10469802012) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871749) (lf 864793389747929146) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449944113) (lf 1130534358420930582) (lf 7449944113) (lf 7449944113))) (node (node (lf 5436219409) (lf 1053936880133685292) (lf 936838887815544852) (lf 5436219409)) (node (lf 105015777091735) (lf 954875276826345512) (lf 105015777091735) (lf 105015777091735)) (node (lf 12544308436063486623764) (lf 8634112159970596012096) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 136904835801273) (lf 1130500274633703462) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 103364630364300) (lf 13690830859) (lf 91270471270436) (lf 103364630364300)) (node (lf 864796144030826654) (lf 7527172396562072010796) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321423) (lf 1117012562409193562) (lf 15101321423) (lf 15101321423)) (node (lf 3195163) (lf 1130511271360757822) (lf 3195163) (lf 3195163))) (node (node (lf 1035923583015338118) (lf 774704904525938716) (lf 8560081973902582349860) (lf 1035923583015338118)) (node (lf 57729796874311) (lf 1117002666804314164) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500738633) (lf 16845471756) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195211) (lf 5682272789415183171592) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 6125057697579801018376) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 7379535384781250838556) (lf 1044936280029069354) (lf 90068884478223274941366282)) (node (lf 119311039013001) (lf 15033172020) (lf 119311039013001) (lf 119311039013001)) (node (lf 109412288167125515646877738) (lf 1130525561656688652) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 80999653353768227677749252) (lf 981870490002604060) (lf 114358605185036) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 105557411659816) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 116560715481146) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 16443113520) (lf 679987) (lf 679987))) (node (node (lf 46732801187861) (lf 837769595577647158) (lf 107756837699604) (lf 46732801187861)) (node (lf 1531963) (lf 123152013983784) (lf 1531963) (lf 1531963)) (node (lf 53332287332425) (lf 1008916274405441608) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105533) (lf 1130507971483648042) (lf 2105533) (lf 2105533))) (node (node (lf 6644097059) (lf 1053962168901124186) (lf 12752191550) (lf 6644097059)) (node (lf 1597507) (lf 1008900881242652716) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 136355146301546) (lf 7181492323) (lf 7181492323)) (node (lf 3260715) (lf 138002668585030) (lf 3260715) (lf 3260715)))) (node (node (node (lf 872488965) (lf 3359079) (lf 765686708141637640) (lf 872488965)) (node (lf 1417261) (lf 7822320292945868685340) (lf 127555697705030) (lf 1417261)) (node (lf 99740291233317385788735498) (lf 8633977046484216512566) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742821) (lf 107760394469396) (lf 7315742821) (lf 7315742821))) (node (node (lf 7527046286980976582794) (lf 112155286634507) (lf 693636807732150292) (lf 7527046286980976582794)) (node (lf 1466419) (lf 1053942375476805672) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 128655343566906) (lf 123709085573321) (lf 123709085573321)) (node (lf 1728691) (lf 16846143582) (lf 1728691) (lf 1728691))) (node (node (lf 50029725442067) (lf 981886982677020730) (lf 114359276273686) (lf 50029725442067)) (node (lf 9224218816401005428890) (lf 954857684640104492) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709622493385) (lf 1008918473428697164) (lf 123709622493385) (lf 123709622493385)) (node (lf 3318163) (lf 1103489672657010736) (lf 3318163) (lf 3318163))) (node (node (lf 55528357437477) (lf 1138788) (lf 127556503011396) (lf 55528357437477)) (node (lf 55531042086981) (lf 1008906378532012084) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616135) (lf 1130493675550572552) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522869) (lf 1130525566220091472) (lf 3522869) (lf 3522869)))) (node (node (node (lf 188423) (lf 3252619) (lf 882780298453483528) (lf 188423)) (node (lf 103915460059277) (lf 9150539909450900865052) (lf 8781695128555888640080) (lf 103915460059277)) (node (lf 44535388921925) (lf 123157516910646) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503516619794991923246) (lf 1130496975025029142) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433735) (lf 819749699509993516) (lf 13556596756) (lf 1433735)) (node (lf 11363716796102272647188) (lf 1008911876090232872) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1745107) (lf 8486484164185122619456) (lf 1745107) (lf 1745107)) (node (lf 16577781943) (lf 137999715713060) (lf 16577781943) (lf 16577781943))) (node (node (lf 8043492070650799079562) (lf 1035937874786959432) (lf 118757591285786) (lf 8043492070650799079562)) (node (lf 11732412989545260630046) (lf 8043618180232095678508) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 120410684874907) (lf 8634085149367948017748) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162383) (lf 12349038662) (lf 3162383) (lf 3162383))) (node (node (lf 56628003282983) (lf 837755296490520604) (lf 7969741127546529169444) (lf 56628003282983)) (node (lf 56629748359235) (lf 1008911876090232884) (lf 56629748359235) (lf 56629748359235)) (node (lf 1908841) (lf 1130514566271811592) (lf 1908841) (lf 1908841)) (node (lf 3522881) (lf 9126969352) (lf 3522881) (lf 3522881)))) (node (node (node (lf 109960357789828) (lf 3539325) (lf 936825693675880460) (lf 109960357789828)) (node (lf 4228259887) (lf 136349911810076) (lf 4228259887) (lf 4228259887)) (node (lf 130306155323533) (lf 105565599039546) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315529777) (lf 765696607303057434) (lf 7315529777) (lf 7315529777))) (node (node (lf 11879456905) (lf 102263909990452) (lf 792724797103849492) (lf 11879456905)) (node (lf 100617327796375) (lf 1035940071326973992) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098997070630109380) (lf 128655746220096) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9187586568371679461560) (lf 1130511269750145062) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2080595991) (lf 116554944118795) (lf 111061680865316) (lf 2080595991)) (node (lf 21475369022) (lf 109962706092076) (lf 21475369022) (lf 21475369022)) (node (lf 1008928926708908190) (lf 9150639022727563657306) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440925) (lf 1130517868430622782) (lf 3440925) (lf 3440925))) (node (node (lf 26940786663461) (lf 837755296490618908) (lf 1044936279626416164) (lf 26940786663461)) (node (lf 57729259986953) (lf 1035940071326974004) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032745) (lf 1130494775330652172) (lf 8121032745) (lf 8121032745)) (node (lf 3375437) (lf 7674521149379438624776) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 7010501413119470108680) (lf 1138823)) (node (lf 129204361732267) (lf 8264979100320919928860) (lf 936849889374634032) (lf 129204361732267)) (node (lf 1044949476249731208) (lf 819252) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130307900137643) (lf 134700240912404) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 86321394720901) (lf 85771235917852) (lf 7453223273088327909388) (lf 86321394720901)) (node (lf 35737416605737) (lf 123151745187880) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966972619) (lf 8634058113476532584506) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 2056376) (lf 2007267) (lf 2007267))) (node (node (lf 12282224791) (lf 981884780365135883) (lf 999906875724562452) (lf 12282224791)) (node (lf 11585104751532957909034) (lf 128649974808616) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 5973385289) (lf 1117002666804543560) (lf 5973385289) (lf 5973385289)) (node (lf 1153058959936815292) (lf 1130514568553513002) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 11476967587) (lf 14630871130) (lf 13960151120) (lf 11476967587)) (node (lf 5570617411) (lf 1053936877919043628) (lf 5570617411) (lf 5570617411)) (node (lf 15772442819) (lf 138001460928574) (lf 15772442819) (lf 15772442819)) (node (lf 3457325) (lf 134705744511046) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409392645) (lf 3441003) (lf 792708305905909768) (lf 1409392645)) (node (lf 59926403964965) (lf 109961632350236) (lf 1044949475108126800) (lf 59926403964965)) (node (lf 129206375243971) (lf 112162400469046) (lf 129206375243971) (lf 129206375243971)) (node (lf 893005) (lf 134704133701652) (lf 893005) (lf 893005))) (node (node (lf 253959) (lf 116557561364520) (lf 855766396733407252) (lf 253959)) (node (lf 3959873587) (lf 918836583665713192) (lf 3959873587) (lf 3959873587)) (node (lf 123709085524113) (lf 109964048269376) (lf 123709085524113) (lf 123709085524113)) (node (lf 958549) (lf 1103473179177041956) (lf 958549) (lf 958549))) (node (node (lf 85232590831888008332066826) (lf 1035930178205564986) (lf 6494001593950499291158) (lf 85232590831888008332066826)) (node (lf 12685107357) (lf 1035922479140732972) (lf 12685107357) (lf 12685107357)) (node (lf 1117015867454554312) (lf 1053954470105088076) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3514795) (lf 1103492971191943216) (lf 3514795) (lf 3514795))) (node (node (lf 88253503491431971867082756) (lf 15436177510) (lf 15570108486) (lf 88253503491431971867082756)) (node (lf 117111478853827) (lf 900822184887795764) (lf 117111478853827) (lf 117111478853827)) (node (lf 65428391780423) (lf 1130496974085505032) (lf 65428391780423) (lf 65428391780423)) (node (lf 3440955) (lf 1103509466550960216) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1237127) (lf 3449251) (lf 909801896486158344) (lf 1237127)) (node (lf 130304007577741) (lf 9150566931048665137180) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 8634112154473037873206) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407344877742) (lf 138001058545686) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1695919) (lf 954857684640038923) (lf 747687700647411732) (lf 1695919)) (node (lf 34638307581975) (lf 1116998268757737512) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794259) (lf 8486511185782886891584) (lf 1794259) (lf 1794259)) (node (lf 1693419988264583272) (lf 1103500666968145956) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1286173) (lf 13422911560) (lf 828755800259641370) (lf 1286173)) (node (lf 106115691372719) (lf 102266124582956) (lf 106115691372719) (lf 106115691372719)) (node (lf 1126020317460381850) (lf 1117009263874310228) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293455) (lf 114361558327376) (lf 3293455) (lf 3293455))) (node (node (lf 88859811084653856798556166) (lf 981870486713860124) (lf 7969759141945038684196) (lf 88859811084653856798556166)) (node (lf 12027736546106405347334) (lf 1116998268757737524) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8121032807) (lf 1130522262853320712) (lf 8121032807) (lf 8121032807)) (node (lf 3227973) (lf 792708304429285384) (lf 3227973) (lf 3227973)))) (node (node (node (lf 221195) (lf 774704900767711243) (lf 828747003226963980) (lf 221195)) (node (lf 7449468971) (lf 864785690750451752) (lf 7449468971) (lf 7449468971)) (node (lf 1062962225558880396) (lf 900822186766958650) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657385143260282928) (lf 1130507970409906202) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1812111379) (lf 116557292929076) (lf 936839987327189012) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 1008922871206674472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564352151) (lf 918844281857867848) (lf 14564352151) (lf 14564352151)) (node (lf 1007707) (lf 1130514568285077542) (lf 1007707) (lf 1007707))) (node (node (lf 6375596055) (lf 1117009264881107028) (lf 12349390886) (lf 6375596055)) (node (lf 106115691421873) (lf 8633995055385167888428) (lf 106115691421873) (lf 106115691421873)) (node (lf 193520556818520) (lf 1117015860944076896) (lf 193520556818520) (lf 193520556818520)) (node (lf 3309861) (lf 134703328313412) (lf 3309861) (lf 3309861))) (node (node (lf 57727649128487) (lf 954848888547082268) (lf 828759099599880230) (lf 57727649128487)) (node (lf 48933166948361) (lf 1008922871206674484) (lf 48933166948361) (lf 48933166948361)) (node (lf 136355080093896) (lf 1130500272888872972) (lf 136355080093896) (lf 136355080093896)) (node (lf 3539277) (lf 828747002958528520) (lf 3539277) (lf 3539277)))))) (node (node (node (node (node (lf 286725) (lf 3424597) (lf 12349145096) (lf 286725)) (node (lf 57727649128457) (lf 1116978477548339228) (lf 7969876236634862157862) (lf 57727649128457)) (node (lf 119311039013061) (lf 1008926169741606964) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925227) (lf 137998105100300) (lf 1925227) (lf 1925227))) (node (node (lf 1400971) (lf 819740903416971292) (lf 91268860657676) (lf 1400971)) (node (lf 11879702695) (lf 94564711235624) (lf 11879702695) (lf 11879702695)) (node (lf 6376005711) (lf 918836585276473402) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 1130525562596212762) (lf 974931) (lf 974931))) (node (node (lf 12013756563) (lf 123154631229492) (lf 936845484885409812) (lf 12013756563)) (node (lf 136902151184567) (lf 14227767336) (lf 136902151184567) (lf 136902151184567)) (node (lf 135254830153938) (lf 8634031099575349706824) (lf 135254830153938) (lf 135254830153938)) (node (lf 1007725) (lf 1103509463195516966) (lf 1007725) (lf 1007725))) (node (node (lf 12819095703) (lf 14227767307) (lf 111062083518506) (lf 12819095703)) (node (lf 141300197695665) (lf 8634031084182186917932) (lf 141300197695665) (lf 141300197695665)) (node (lf 123709958062288) (lf 1053968763756265572) (lf 123709958062288) (lf 123709958062288)) (node (lf 3326247) (lf 1130522266879852612) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335435) (lf 3539297) (lf 6494001586253917896712) (lf 1335435)) (node (lf 129205167055019) (lf 7822284264148849655836) (lf 107764488126532) (lf 129205167055019)) (node (lf 50032947060803) (lf 8264979114614571089974) (lf 50032947060803) (lf 50032947060803)) (node (lf 9224444023324234498250) (lf 134701314785300) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 95118293049477) (lf 10469212171) (lf 8560054939110678544396) (lf 95118293049477)) (node (lf 106114751783085) (lf 864791188308672552) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750395977) (lf 123157785346106) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023635) (lf 2007110) (lf 2023635) (lf 2023635))) (node (node (lf 5972860937) (lf 1053942377691824182) (lf 1044953867785797652) (lf 5972860937)) (node (lf 105015911276715) (lf 1117021358502264872) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901705) (lf 128656283091016) (lf 8120901705) (lf 8120901705)) (node (lf 3162371) (lf 1130531061228175402) (lf 3162371) (lf 3162371))) (node (node (lf 15235080355) (lf 15033491552) (lf 114361960628286) (lf 15235080355)) (node (lf 15235375299) (lf 128654404042796) (lf 15235375299) (lf 15235375299)) (node (lf 57731139018789) (lf 74775045242888) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244337) (lf 1130517869235929162) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9463472261) (lf 3408241) (lf 909828288926007304) (lf 9463472261)) (node (lf 11068532859376786292748) (lf 9150503880653881835548) (lf 972885277557702724) (lf 11068532859376786292748)) (node (lf 8634058124478226456770) (lf 9150539923744552026166) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15906726093) (lf 127551604064276) (lf 15906726093) (lf 15906726093))) (node (node (lf 1302673) (lf 128649974317067) (lf 11140382740) (lf 1302673)) (node (lf 12282388627) (lf 1035930175722176552) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229322158224) (lf 8043735284817523802176) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147495) (lf 792723702625468452) (lf 8121147495) (lf 8121147495))) (node (node (lf 102814874558611) (lf 954868679756480523) (lf 91269800181786) (lf 102814874558611)) (node (lf 35738356244535) (lf 7527091331768779194412) (lf 35738356244535) (lf 35738356244535)) (node (lf 12765696389844703002698) (lf 9150639015030982262860) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3293449) (lf 1130525564072607792) (lf 3293449) (lf 3293449))) (node (node (lf 11074289796) (lf 15704612970) (lf 118761215164496) (lf 11074289796)) (node (lf 117111747289221) (lf 102261292744756) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407277777063) (lf 138001058430984) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277119) (lf 1130534363923857512) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2751602697) (lf 3219847) (lf 1071931485487415304) (lf 2751602697)) (node (lf 8707655931444491223180) (lf 1035913683048103964) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124497688531337228) (lf 7822284280641524072506) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449976913) (lf 1130517865746268182) (lf 7449976913) (lf 7449976913))) (node (node (lf 5435957261) (lf 1008900883859898412) (lf 882795691481792532) (lf 5435957261)) (node (lf 101717107957927) (lf 1035937872303685672) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 1053947873035321408) (lf 1744981) (lf 1744981)) (node (lf 141303956299961) (lf 1103475378334548006) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 156132597465100) (lf 1053954470104891403) (lf 7674755346455666966554) (lf 156132597465100)) (node (lf 864796144299327662) (lf 8486367059599694495788) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101321435) (lf 136353669906516) (lf 15101321435) (lf 15101321435)) (node (lf 3408153) (lf 134705745166440) (lf 3408153) (lf 3408153))) (node (node (lf 127005875298467) (lf 10469310492) (lf 7453277329477995986980) (lf 127005875298467)) (node (lf 57729259987013) (lf 1008916274136809524) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032805) (lf 1130534357481406472) (lf 8121032805) (lf 8121032805)) (node (lf 3342663) (lf 936823494652624904) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548899) (lf 3359067) (lf 114358336749576) (lf 548899)) (node (lf 1400875) (lf 8486322014807327686684) (lf 828759099868315690) (lf 1400875)) (node (lf 119310502109321) (lf 14630469684) (lf 119310502109321) (lf 119310502109321)) (node (lf 61030076604459) (lf 1103496267310956556) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 42333143965709) (lf 954848888546885643) (lf 107761535320076) (lf 42333143965709)) (node (lf 12819226795) (lf 11543085096) (lf 12819226795) (lf 12819226795)) (node (lf 7449731147) (lf 8265096210403906191418) (lf 7449731147) (lf 7449731147)) (node (lf 1007667) (lf 16443031590) (lf 1007667) (lf 1007667))) (node (node (lf 3557007381) (lf 1105972) (lf 114361557975060) (lf 3557007381)) (node (lf 16644513974) (lf 1053962166686400552) (lf 16644513974) (lf 16644513974)) (node (lf 135254830153878) (lf 981894676641169480) (lf 135254830153878) (lf 135254830153878)) (node (lf 2056381) (lf 1130500274902138922) (lf 2056381) (lf 2056381))) (node (node (lf 2617548835) (lf 119853479051275) (lf 111062486171696) (lf 2617548835)) (node (lf 1153027620231151792) (lf 8634058105779951190060) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1859683) (lf 15704342628) (lf 1859683) (lf 1859683)) (node (lf 3162411) (lf 1130534361507938372) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597603) (lf 3457381) (lf 7969741112153366380552) (lf 1597603)) (node (lf 8633913991695816810634) (lf 8486367050803601473564) (lf 114361557975110) (lf 8633913991695816810634)) (node (lf 99739700883462732043010058) (lf 102266795671606) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9224444022773874507946) (lf 16443179028) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 6346382602072256233604) (lf 9060122664) (lf 909828289194442764) (lf 6346382602072256233604)) (node (lf 97318457409680) (lf 1008906378532012072) (lf 97318457409680) (lf 97318457409680)) (node (lf 101553310987325458780586000) (lf 8634112156672061128762) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056371) (lf 16443375696) (lf 2056371) (lf 2056371))) (node (node (lf 32437673631771) (lf 900822189384204346) (lf 12349259798) (lf 32437673631771)) (node (lf 9224227824150620029098) (lf 837764092583641132) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101272265) (lf 8486457149184428113996) (lf 15101272265) (lf 15101272265)) (node (lf 3252619) (lf 138001058758704) (lf 3252619) (lf 3252619))) (node (node (lf 1351717) (lf 128649974808587) (lf 13153910852) (lf 1351717)) (node (lf 46734412161093) (lf 918834384642424884) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076771388835266596) (lf 16442785800) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424565) (lf 1103509465611436106) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221601413) (lf 3539313) (lf 1044936277747367944) (lf 13221601413)) (node (lf 97318390292621) (lf 954848889621086236) (lf 972891874627551302) (lf 97318390292621)) (node (lf 8634058123378647646346) (lf 119858981978166) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1957999) (lf 16845553686) (lf 1957999) (lf 1957999))) (node (node (lf 1433739) (lf 327691) (lf 12751192084) (lf 1433739)) (node (lf 29140480991253) (lf 918839882200645672) (lf 29140480991253) (lf 29140480991253)) (node (lf 5704933443) (lf 116561118134336) (lf 5704933443) (lf 5704933443)) (node (lf 2040055) (lf 1130507971080994852) (lf 2040055) (lf 2040055))) (node (node (lf 120409073901723) (lf 981894679258415176) (lf 10335338522) (lf 120409073901723)) (node (lf 96111964126363120197550110) (lf 819749696892747820) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245066955) (lf 981901273710936148) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 104465953677374) (lf 3244301) (lf 3244301))) (node (node (lf 30239321546787) (lf 774704900767809564) (lf 6494001601647080685604) (lf 30239321546787)) (node (lf 954873085387358340) (lf 918839882200645684) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1108013067185963174) (lf 134699301781512) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3440961) (lf 630578719320277000) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79174032212100) (lf 3441021) (lf 9395404812) (lf 79174032212100)) (node (lf 1433647) (lf 126454307012636) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 8486367067296275890234) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449747505) (lf 16845586458) (lf 7449747505) (lf 7449747505))) (node (node (lf 9731940489) (lf 1116987274916986924) (lf 972867685371379732) (lf 9731940489)) (node (lf 135802505339063) (lf 981896874993221672) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974708232082422267924) (lf 9150620994035402981440) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9445854497302812360920) (lf 138001058676774) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 103364630364300) (lf 981901273039798283) (lf 96768029491236) (lf 103364630364300)) (node (lf 860289795624386718) (lf 7822320301741961707564) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101321375) (lf 14630551642) (lf 15101321375) (lf 15101321375)) (node (lf 3277083) (lf 138001460543550) (lf 3277083) (lf 3277083))) (node (node (lf 1035927981061849222) (lf 9150359765465805717532) (lf 909828290805055524) (lf 1035927981061849222)) (node (lf 44535120453641) (lf 13422362676) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500738601) (lf 1103472078054785036) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244363) (lf 82472499068936) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 6272631650169745866760) (lf 1204357)) (node (lf 90068884532267570048622602) (lf 7527109337371195686940) (lf 855785096081817648) (lf 90068884532267570048622602)) (node (lf 128107132035209) (lf 126450683117620) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407546245347) (lf 1103509461450686476) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 81000833945388945089052676) (lf 1008892084880637963) (lf 118756651761676) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 112155286732840) (lf 16040583343) (lf 16040583343)) (node (lf 14027448523) (lf 8265123232001670463546) (lf 14027448523) (lf 14027448523)) (node (lf 111830139851395718072385586) (lf 16845766704) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237015) (lf 918834388870463542) (lf 909834881834975252) (lf 1237015)) (node (lf 34638576115739) (lf 1117015860944044072) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526963769429) (lf 8634085142770878251080) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007277) (lf 1130511270018580522) (lf 2007277) (lf 2007277))) (node (node (lf 3422904355) (lf 1117012563684425818) (lf 13154844740) (lf 3422904355)) (node (lf 4765294659) (lf 8634085127377715462188) (lf 4765294659) (lf 4765294659)) (node (lf 15772475619) (lf 137998105485324) (lf 15772475619) (lf 15772475619)) (node (lf 3309867) (lf 134704670638150) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409359877) (lf 3457383) (lf 7969759126551875895304) (lf 1409359877)) (node (lf 26941055131685) (lf 8043681221830785957916) (lf 936859785516154954) (lf 26941055131685)) (node (lf 120410416455883) (lf 109963377180726) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742797) (lf 138001863180308) (lf 7315742797) (lf 7315742797))) (node (node (lf 253969) (lf 116553870016519) (lf 10066509844) (lf 253969)) (node (lf 3691421747) (lf 12214255656) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556937) (lf 136351925076026) (lf 123709085556937) (lf 123709085556937)) (node (lf 9224480056518695862450) (lf 16443572328) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50031738724379) (lf 1008908580441292858) (lf 118757322850326) (lf 50031738724379)) (node (lf 9224227823600260169882) (lf 981879282806980652) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136904298930389) (lf 8486511192379956658252) (lf 136904298930389) (lf 136904298930389)) (node (lf 3350935) (lf 1130511270421233712) (lf 3350935) (lf 3350935))) (node (node (lf 55528894308389) (lf 1053968765970890854) (lf 13556596806) (lf 55528894308389)) (node (lf 97926090784102505085681668) (lf 100062269456436) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616103) (lf 1103473177297993736) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359031) (lf 1103509466014089296) (lf 3359031) (lf 3359031)))) (node (node (node (lf 319495) (lf 3375481) (lf 7674728314962298044424) (lf 319495)) (node (lf 130303739125901) (lf 116558702215196) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388921869) (lf 1035927976699265078) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411994831) (lf 1103478675795738646) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695879) (lf 837764092583575563) (lf 13959299092) (lf 1695879)) (node (lf 1387172460461588500) (lf 105559827677224) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14698586323) (lf 9150566950839874437184) (lf 14698586323) (lf 14698586323)) (node (lf 2023607) (lf 1103492970386636836) (lf 2023607) (lf 2023607))) (node (node (lf 8043618172539944263818) (lf 1053952271081603083) (lf 6493992588950267789338) (lf 8043618172539944263818)) (node (lf 106115691405495) (lf 837764095402262572) (lf 106115691405495) (lf 106115691405495)) (node (lf 1126021967331868874) (lf 123159530176596) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3211535) (lf 16845832262) (lf 3211535) (lf 3211535))) (node (node (lf 56628540153895) (lf 864776894657396764) (lf 8560036937906308562980) (lf 56628540153895)) (node (lf 12027628456416746422278) (lf 105559827677236) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7047274597) (lf 1103496267042521096) (lf 7047274597) (lf 7047274597)) (node (lf 3547567) (lf 738665108095533064) (lf 3547567) (lf 3547567)))) (node (node (node (lf 109960827576454) (lf 3383707) (lf 84671790792716) (lf 109960827576454)) (node (lf 7449485359) (lf 94561490010152) (lf 7449485359) (lf 7449485359)) (node (lf 1062963875027697860) (lf 7822320309438543102010) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7047094321) (lf 1130496975293464602) (lf 7047094321) (lf 7047094321))) (node (node (lf 14026940553) (lf 109960223064116) (lf 855775192826560532) (lf 14026940553)) (node (lf 105015642742935) (lf 1117004865827602472) (lf 105015642742935) (lf 105015642742935)) (node (lf 134154915848402) (lf 136352327729216) (lf 134154915848402) (lf 134154915848402)) (node (lf 9445854496202495295672) (lf 134701315047462) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 4228112411) (lf 116557561495636) (lf 118758262374436) (lf 4228112411)) (node (lf 175926223028272) (lf 8265060173910305767468) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843297) (lf 128657491050586) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 1130525565012131902) (lf 3490077) (lf 3490077))) (node (node (lf 22542605918217) (lf 864776894657495068) (lf 7453340379872779288612) (lf 22542605918217)) (node (lf 48933703852101) (lf 1117004865827602484) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047028777) (lf 1103475376589717516) (lf 7047028777) (lf 7047028777)) (node (lf 3440973) (lf 8191029983444245594120) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 738665110377365512) (lf 1204359)) (node (lf 129204227498147) (lf 837755299309240348) (lf 972878686393663536) (lf 129204227498147)) (node (lf 1044953874296242312) (lf 15435874356) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 131407411962059) (lf 2007060) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 95117487743109) (lf 1053928083772227612) (lf 7969732107153134878732) (lf 95117487743109)) (node (lf 3288703017) (lf 6711312424) (lf 3288703017) (lf 3288703017)) (node (lf 16040714443) (lf 9150566947541339553850) (lf 16040714443) (lf 16040714443)) (node (lf 2007251) (lf 16443228222) (lf 2007251) (lf 2007251))) (node (node (lf 819742003734659206) (lf 981884783653765174) (lf 114354578571284) (lf 819742003734659206)) (node (lf 11585104751532957909018) (lf 136347495727144) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8120901717) (lf 13422592072) (lf 8120901717) (lf 8120901717)) (node (lf 17249018081) (lf 1130517867088445482) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013838499) (lf 123152013983755) (lf 14497022040) (lf 12013838499)) (node (lf 13624713411) (lf 1116987273641754668) (lf 13624713411) (lf 13624713411)) (node (lf 15772442787) (lf 138002266234954) (lf 15772442787) (lf 15772442787)) (node (lf 3506477) (lf 138004279394374) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2483134469) (lf 3457387) (lf 7969786148149640167432) (lf 2483134469)) (node (lf 59926403964941) (lf 8265060165114212745244) (lf 1044953873154637912) (lf 59926403964941)) (node (lf 129207314784459) (lf 8265096208204882935862) (lf 129207314784459) (lf 129207314784459)) (node (lf 892973) (lf 138002668584980) (lf 892973) (lf 892973))) (node (node (lf 385055) (lf 119856096297000) (lf 10334978068) (lf 385055)) (node (lf 3959840803) (lf 954865381221548072) (lf 3959840803) (lf 3959840803)) (node (lf 1008921229322191048) (lf 8265060184905422045248) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 958517) (lf 1130494776941264932) (lf 958517) (lf 958517))) (node (node (lf 85232590957989897477251082) (lf 1053944574500093963) (lf 828759098526138390) (lf 85232590957989897477251082)) (node (lf 12953559213) (lf 1053936877918650412) (lf 12953559213) (lf 12953559213)) (node (lf 1794139) (lf 1117004865827799116) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 1130514568956166192) (lf 3383707) (lf 3383707))) (node (node (lf 88255274378863047984037892) (lf 1117021359509012586) (lf 114362765934666) (lf 88255274378863047984037892)) (node (lf 117111747289283) (lf 918836583665713204) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 1103478674856214536) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473723) (lf 1130534362850115672) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1368199) (lf 3473785) (lf 936823494653034504) (lf 1368199)) (node (lf 103915460010125) (lf 119857237147676) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162573) (lf 126456051843126) (lf 59928820162573) (lf 59928820162573)) (node (lf 1076488969238724782) (lf 1130507970141470742) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7600842271574581133446) (lf 954857688331354156) (lf 765702099425329172) (lf 7600842271574581133446)) (node (lf 65425170161703) (lf 12885426216) (lf 65425170161703) (lf 65425170161703)) (node (lf 1728707) (lf 8634085138372831739968) (lf 1728707) (lf 1728707)) (node (lf 1693419988264583256) (lf 1130525563267301412) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 15944730714125) (lf 954875276826345483) (lf 7674611231267590848538) (lf 15944730714125)) (node (lf 106115691372703) (lf 7822284272944942678060) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224371956382669815962) (lf 14227898452) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326223) (lf 138002669437008) (lf 3326223) (lf 3326223))) (node (node (lf 88859811120682653817520134) (lf 1008892084880736284) (lf 8560054952304818077732) (lf 88859811120682653817520134)) (node (lf 12027736546106338197510) (lf 12885426228) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274569) (lf 1130525561388253192) (lf 7047274569) (lf 7047274569)) (node (lf 3162439) (lf 101164196724744) (lf 3162439) (lf 3162439)))) (node (node (node (lf 352267) (lf 774704907143184412) (lf 693631313126834188) (lf 352267)) (node (lf 4228243495) (lf 918828887084204072) (lf 4228243495) (lf 4228243495)) (node (lf 1062963875027648652) (lf 8633977048683239768122) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1657385142991847472) (lf 1130511268944838682) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1812127763) (lf 116553870114827) (lf 972868784883023892) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 116554944118824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577716441) (lf 9150503904843137646664) (lf 16577716441) (lf 16577716441)) (node (lf 1007675) (lf 1103496269055787046) (lf 1007675) (lf 1007675))) (node (node (lf 6375858207) (lf 1117009263874179083) (lf 111061815083046) (lf 6375858207)) (node (lf 106115691389105) (lf 9150503889449974857772) (lf 106115691389105) (lf 106115691389105)) (node (lf 193520556818512) (lf 15033204832) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162407) (lf 138001863196740) (lf 3162407) (lf 3162407))) (node (node (lf 57727112241161) (lf 981870486713958428) (lf 7969786164642314584102) (lf 57727112241161)) (node (lf 57729259970569) (lf 116554944118836) (lf 57729259970569) (lf 57729259970569)) (node (lf 16644907238) (lf 134702523580428) (lf 16644907238) (lf 16644907238)) (node (lf 3178833) (lf 693629114103578632) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 548869) (lf 3473749) (lf 107761266884616) (lf 548869)) (node (lf 10920940892388331929636) (lf 10469408796) (lf 7969930279830390702118) (lf 10920940892388331929636)) (node (lf 128107132035269) (lf 119853479051316) (lf 128107132035269) (lf 128107132035269)) (node (lf 61030211084331) (lf 1103492968776024076) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1663115) (lf 900805696709787676) (lf 93467883945996) (lf 1663115)) (node (lf 12819243183) (lf 1035922479140667432) (lf 12819243183) (lf 12819243183)) (node (lf 7449747535) (lf 8633995063081749282874) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 1130534358689366042) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 6711312395) (lf 972874282441244692) (lf 14161240211)) (node (lf 12886417590) (lf 1008926169741606952) (lf 12886417590) (lf 12886417590)) (node (lf 122060287918230) (lf 9150539933640156676168) (lf 122060287918230) (lf 122060287918230)) (node (lf 208915397509228) (lf 1130531060959739942) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 14966579351) (lf 14228217940) (lf 12349472816) (lf 14966579351)) (node (lf 869299194305118384) (lf 9150539918246993887276) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140752589668568) (lf 1117019159478976612) (lf 140752589668568) (lf 140752589668568)) (node (lf 3408169) (lf 1130525565414785092) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597579) (lf 3375461) (lf 828753600028393480) (lf 1597579)) (node (lf 129205167022243) (lf 8043645193033766928412) (lf 936856486981271620) (lf 129205167022243)) (node (lf 58829979623499) (lf 837769592960401462) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224444023324234498218) (lf 137999849668628) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 112710479093893) (lf 10470121500) (lf 828759097855049740) (lf 112710479093893)) (node (lf 106114751766673) (lf 918834384642424872) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436448841) (lf 1053944574500438074) (lf 5436448841) (lf 5436448841)) (node (lf 2023603) (lf 2056262) (lf 2023603) (lf 2023603))) (node (node (lf 153937533648916) (lf 1116992772475125814) (lf 6272586621870053474326) (lf 153937533648916)) (node (lf 105015911276699) (lf 15704342568) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272277) (lf 136352864600136) (lf 15101272277) (lf 15101272277)) (node (lf 3187075) (lf 1130534359763107882) (lf 3187075) (lf 3187075))) (node (node (lf 12013887651) (lf 15033171979) (lf 118760007204926) (lf 12013887651)) (node (lf 1017928978064244931) (lf 136350985551916) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 107598678076773038304280644) (lf 137997836255240) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309873) (lf 1103500669518282826) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074084997) (lf 3441009) (lf 936849886690279432) (lf 11074084997)) (node (lf 11068532857727317475340) (lf 112160655638556) (lf 1044942872669372484) (lf 11068532857727317475340)) (node (lf 8043708269824413548682) (lf 116560447045686) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726061) (lf 138004279394324) (lf 15906726061) (lf 15906726061))) (node (node (lf 1433745) (lf 128652189450280) (lf 11408850964) (lf 1433745)) (node (lf 12550824099) (lf 1053944574500093992) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229187940496) (lf 8265096213702441074752) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8121147447) (lf 1130500274499485732) (lf 8121147447) (lf 8121147447))) (node (node (lf 120407060603027) (lf 12885426187) (lf 93468823470106) (lf 120407060603027)) (node (lf 35738356211759) (lf 7822239236948668891180) (lf 35738356211759) (lf 35738356211759)) (node (lf 12765696389844703002650) (lf 128656551526476) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326217) (lf 1103509463866605616) (lf 3326217) (lf 3326217))) (node (node (lf 94569074278532) (lf 16644104312) (lf 127557308317776) (lf 94569074278532)) (node (lf 954875284611965122) (lf 1035930175722176564) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 131407143526567) (lf 1130507969201946632) (lf 131407143526567) (lf 131407143526567)) (node (lf 3350935) (lf 5534653800828964536328) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926016521) (lf 3375485) (lf 7969930263337716285448) (lf 40134926016521)) (node (lf 8707709976289488486540) (lf 1053928081826021404) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082885) (lf 8043645209526441345082) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976881) (lf 1130525562327777302) (lf 7449976881) (lf 7449976881))) (node (node (lf 3288473609) (lf 94564711235595) (lf 90164651393044) (lf 3288473609)) (node (lf 101717107957911) (lf 1117002666804314152) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972254741) (lf 1116998268758032448) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956185305) (lf 1130496976098770982) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10537353356) (lf 1053954472319729740) (lf 8560226083593100328986) (lf 10537353356)) (node (lf 864796144299327646) (lf 9150449846254446313516) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123710025195727) (lf 1008926170010091610) (lf 123710025195727) (lf 123710025195727)) (node (lf 3490073) (lf 127555697860712) (lf 3490073) (lf 3490073))) (node (node (lf 127005875364007) (lf 774704901304713244) (lf 7674638258362913259556) (lf 127005875364007)) (node (lf 40136939708425) (lf 109957874253876) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258185) (lf 1130485979237498892) (lf 7047258185) (lf 7047258185)) (node (lf 3408201) (lf 972852292208459784) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 118756383326216) (lf 77978150488493595035746308)) (node (lf 58827831877675) (lf 100066027552796) (lf 7969786166841337839658) (lf 58827831877675)) (node (lf 128106595131529) (lf 123152013983796) (lf 128106595131529) (lf 128106595131529)) (node (lf 109412288176133265261609034) (lf 1130517865075179532) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 24740957888517) (lf 954848892238331932) (lf 9395814412) (lf 24740957888517)) (node (lf 16040452267) (lf 100059182432296) (lf 16040452267) (lf 16040452267)) (node (lf 6375989319) (lf 954865382295502906) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 16845684774) (lf 811091) (lf 811091))) (node (node (lf 5704491029) (lf 425995) (lf 127555697704980) (lf 5704491029)) (node (lf 136352328261814) (lf 1117012562409111592) (lf 136352328261814) (lf 136352328261814)) (node (lf 135254830104726) (lf 9150566955237920948296) (lf 135254830104726) (lf 135254830104726)) (node (lf 2105589) (lf 101166479269930) (lf 2105589) (lf 2105589))) (node (node (lf 2885984291) (lf 119856096378970) (lf 114361021104176) (lf 2885984291)) (node (lf 1153027620231119024) (lf 9150566939844758159404) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6913040483) (lf 16643981412) (lf 6913040483) (lf 6913040483)) (node (lf 3195179) (lf 138002265882694) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7158066364012550996100) (lf 3506533) (lf 8560036922513145774088) (lf 7158066364012550996100)) (node (lf 8633913990596238000266) (lf 9150449837458353291292) (lf 118759604551750) (lf 8633913990596238000266)) (node (lf 99740291179273090748661770) (lf 7527136373262611120182) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941613) (lf 16845832212) (lf 1941613) (lf 1941613))) (node (node (lf 7526974222789667537028) (lf 102263909990440) (lf 1044936278015803404) (lf 7526974222789667537028)) (node (lf 105564995960976) (lf 100062269456424) (lf 105564995960976) (lf 105564995960976)) (node (lf 114912858317001) (lf 126456320278586) (lf 114912858317001) (lf 114912858317001)) (node (lf 1859795) (lf 16846028880) (lf 1859795) (lf 1859795))) (node (node (lf 50029859676187) (lf 954865381221548043) (lf 10066903062) (lf 50029859676187)) (node (lf 9224227824150620029082) (lf 864785690750517292) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711950553) (lf 9150539935839179931724) (lf 16711950553) (lf 16711950553)) (node (lf 3260675) (lf 1103486374122078256) (lf 3260675) (lf 3260675))) (node (node (lf 55528894275619) (lf 136348770959460) (lf 111063828348996) (lf 55528894275619)) (node (lf 55530505183301) (lf 954863182198259764) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304034852) (lf 16845438984) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3473717) (lf 1103512764146368586) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221798021) (lf 3359091) (lf 1071957875511640072) (lf 13221798021)) (node (lf 95119232770189) (lf 8486457122796149047324) (lf 1044949469739221062) (lf 95119232770189)) (node (lf 8634058124478159274122) (lf 1008906378800791606) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960551) (lf 1103472078725873686) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695883) (lf 1138728) (lf 13153894420) (lf 1695883)) (node (lf 1387172460461703204) (lf 954868679756480552) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6107586627) (lf 8265123235300205346880) (lf 6107586627) (lf 6107586627)) (node (lf 16712130743) (lf 1103489671851704356) (lf 16712130743) (lf 16712130743))) (node (node (lf 120409073868947) (lf 109957874253835) (lf 111061009776666) (lf 120409073868947)) (node (lf 11732417495893935505438) (lf 100067101294636) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610245066907) (lf 119860995244116) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293453) (lf 138001461477438) (lf 3293453) (lf 3293453))) (node (node (lf 56627600613411) (lf 85765396955164) (lf 828753601907441700) (lf 56627600613411)) (node (lf 954875284410613892) (lf 954868679756480564) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1108016365787996326) (lf 137997836664840) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3473729) (lf 7969624018563054534664) (lf 3473729) (lf 3473729)))) (node (node (node (lf 900799099506311300) (lf 3473789) (lf 882782497342128140) (lf 900799099506311300)) (node (lf 3288719403) (lf 9150638988642703196188) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323589) (lf 8633941019886220738618) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315726417) (lf 1130494776270176282) (lf 7315726417) (lf 7315726417))) (node (node (lf 11879456909) (lf 11543085067) (lf 1044925280483049492) (lf 11879456909)) (node (lf 101717107859607) (lf 1008918473160097832) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308434414017740820) (lf 126456722931776) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9445854497302812360888) (lf 1130507971215212582) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12617752716) (lf 981901276328181844) (lf 12349374500) (lf 12617752716)) (node (lf 1581121) (lf 8265042159511796252716) (lf 1581121) (lf 1581121)) (node (lf 14967070927) (lf 8634112174264247173210) (lf 14967070927) (lf 14967070927)) (node (lf 3375389) (lf 1130514569895690302) (lf 3375389) (lf 3375389))) (node (node (lf 1035927981531652230) (lf 94568469331996) (lf 936849888569327652) (lf 1035927981531652230)) (node (lf 57730333745223) (lf 954875276826345524) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731139051561) (lf 1130493675819008012) (lf 57731139051561) (lf 57731139051561)) (node (lf 3260747) (lf 7231799291609604079624) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 6493992579054663139336) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 7822257242551085383708) (lf 882806693846089776) (lf 90068884532267569981440010)) (node (lf 128107668906121) (lf 128649974808628) (lf 128107668906121) (lf 128107668906121)) (node (lf 131407546245291) (lf 1103512759985618956) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 81000834017446539126980612) (lf 1008892087766876188) (lf 6493992581253686394892) (lf 81000834017446539126980612)) (node (lf 8781505959783715651750) (lf 116553870114856) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966989007) (lf 981886980059775034) (lf 14966989007) (lf 14966989007)) (node (lf 2023669) (lf 2007224) (lf 2023669) (lf 2023669))) (node (node (lf 10256632915856606773254) (lf 954863185621057590) (lf 936856480001851412) (lf 10256632915856606773254)) (node (lf 34638576050203) (lf 15033172008) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510288981) (lf 9150593976835685220424) (lf 6510288981) (lf 6510288981)) (node (lf 2007229) (lf 138000118366250) (lf 2007229) (lf 2007229))) (node (node (lf 6644129827) (lf 14630838362) (lf 1507398) (lf 6644129827)) (node (lf 5033730115) (lf 9150593961442522431532) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 137999850315814) (lf 15504007363) (lf 15504007363)) (node (lf 3375405) (lf 138003205521478) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483101701) (lf 3359083) (lf 828759097586614280) (lf 2483101701)) (node (lf 26941055131661) (lf 8265042150715703230492) (lf 1044946176573243466) (lf 26941055131661)) (node (lf 129206509478091) (lf 7822338321638029361206) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315742765) (lf 16442245140) (lf 7315742765) (lf 7315742765))) (node (node (lf 385041) (lf 116557292929064) (lf 738672804676943892) (lf 385041)) (node (lf 3959857203) (lf 864793387331960872) (lf 3959857203) (lf 3959857203)) (node (lf 114912724066449) (lf 8043681241621995257920) (lf 114912724066449) (lf 114912724066449)) (node (lf 991349) (lf 16443621486) (lf 991349) (lf 991349))) (node (node (lf 50031738740763) (lf 102261292744715) (lf 127553416003606) (lf 50031738740763)) (node (lf 12953559227) (lf 1008900880973856812) (lf 12953559227) (lf 12953559227)) (node (lf 136903762026697) (lf 9150593979034708475980) (lf 136903762026697) (lf 136903762026697)) (node (lf 3449251) (lf 134701986136112) (lf 3449251) (lf 3449251))) (node (node (lf 55528894341157) (lf 1117019160754192486) (lf 13959299142) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 12214255668) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273252903) (lf 1130494775062216712) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359035) (lf 1103512764549021776) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 3408249) (lf 7969876220142187741192) (lf 581639)) (node (lf 97318390243469) (lf 8265123215508996046876) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 1053942375477182518) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411994799) (lf 1130500273559961622) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1433759) (lf 837764098019508268) (lf 14496235540) (lf 1433759)) (node (lf 1499191) (lf 1035933474257109032) (lf 1499191) (lf 1499191)) (node (lf 14295916739) (lf 119859653066816) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 1130514568150859812) (lf 2039929) (lf 2039929))) (node (node (lf 8043618171440365453450) (lf 1117002668079775816) (lf 828752501724708890) (lf 8043618171440365453450)) (node (lf 106115691405487) (lf 8633913990591875072044) (lf 106115691405487) (lf 106115691405487)) (node (lf 1126021967331868826) (lf 1035944469373681748) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3244303) (lf 138002266783818) (lf 3244303) (lf 3244303))) (node (node (lf 56628540137507) (lf 918820090991149084) (lf 6494019616045590200356) (lf 56628540137507)) (node (lf 98531217785703672605851654) (lf 1035933474257109044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 1130517864806744072) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178821) (lf 747672307484491784) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1138699) (lf 100064886702087) (lf 6125012663782550487052) (lf 1138699)) (node (lf 3154468903) (lf 819749693805658152) (lf 3154468903) (lf 3154468903)) (node (lf 936861435992506508) (lf 8043681238323460374586) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1657385143260479568) (lf 1130500273828397082) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 14027202705) (lf 109955995041803) (lf 882796790993436692) (lf 14027202705)) (node (lf 135802505322647) (lf 13690830888) (lf 135802505322647) (lf 135802505322647)) (node (lf 134154714497220) (lf 7822338331533634011208) (lf 134154714497220) (lf 134154714497220)) (node (lf 2056315) (lf 137999849930790) (lf 2056315) (lf 2056315))) (node (node (lf 6375596059) (lf 1035944471588290644) (lf 127554355527716) (lf 6375596059)) (node (lf 21475369008) (lf 918828888695078956) (lf 21475369008) (lf 21475369008)) (node (lf 53332690018385) (lf 136354072559706) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522845) (lf 1130531062570352702) (lf 3522845) (lf 3522845))) (node (node (lf 57727112241189) (lf 900805692213329948) (lf 7969876235535350530084) (lf 57727112241189)) (node (lf 57729796874309) (lf 13690830900) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500509225) (lf 1130496974353940492) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457357) (lf 84671522357256) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 7674584199774221926408) (lf 1335431)) (node (lf 129205167038635) (lf 8633913981795782049820) (lf 1044936280431722544) (lf 129205167038635)) (node (lf 1044953874766045320) (lf 1117021358502264884) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 131407411962027) (lf 1007636) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 95118293082253) (lf 1053928084040663068) (lf 8560027917512914272268) (lf 95118293082253)) (node (lf 4362477613) (lf 136347495333928) (lf 4362477613) (lf 4362477613)) (node (lf 16040845519) (lf 119859250413626) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 16845881406) (lf 2007219) (lf 2007219))) (node (node (lf 1543675913) (lf 1008906381418037302) (lf 936859778536783892) (lf 1543675913)) (node (lf 11585104749883086422042) (lf 819240) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 66526963769417) (lf 9150620998433449492552) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018049) (lf 1130522265135022122) (lf 17249018049) (lf 17249018049))) (node (node (lf 15235063971) (lf 123154631262304) (lf 15570763880) (lf 15235063971)) (node (lf 14161584323) (lf 11543543852) (lf 14161584323) (lf 14161584323)) (node (lf 1053968771877191842) (lf 1103458883646619656) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3522861) (lf 134706147213382) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630618117) (lf 3539307) (lf 8560081958509419560968) (lf 4630618117)) (node (lf 26941055082509) (lf 918820092602056732) (lf 1071975470918910040) (lf 26941055082509)) (node (lf 120410416439491) (lf 954863183272247350) (lf 120410416439491) (lf 120410416439491)) (node (lf 7315693645) (lf 134704670638100) (lf 7315693645) (lf 7315693645))) (node (node (lf 81605370723245044590002182) (lf 123154362794024) (lf 738675003700232212) (lf 81605370723245044590002182)) (node (lf 3959840787) (lf 981886979388424232) (lf 3959840787) (lf 3959840787)) (node (lf 8265082710607389065360) (lf 918839883811356736) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2040053) (lf 1103475378200330276) (lf 2040053) (lf 2040053))) (node (node (lf 85232590957989897410068490) (lf 1116994971498381370) (lf 936849887629803542) (lf 85232590957989897410068490)) (node (lf 12953559197) (lf 1116987273641361452) (lf 12953559197) (lf 12953559197)) (node (lf 52232909905947) (lf 13691027532) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178761) (lf 1103496269726875696) (lf 3178761) (lf 3178761))) (node (node (lf 94569074278532) (lf 1117021359777448042) (lf 118760812511306) (lf 94569074278532)) (node (lf 117111747322053) (lf 954865381221548084) (lf 117111747322053) (lf 117111747322053)) (node (lf 108203214782563847118798886) (lf 1130500272620437512) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506491) (lf 1103509466953613406) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122313) (lf 3506553) (lf 972852292208869384) (lf 1122313)) (node (lf 130303739076749) (lf 1008892085149630492) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124497688531386436) (lf 128655075131446) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 131407344681134) (lf 137998776188950) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1187857) (lf 981879282806915083) (lf 792723697592205332) (lf 1187857)) (node (lf 11437512784544503578662) (lf 918844280247222312) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728659) (lf 9150593972437638709312) (lf 1728659) (lf 1728659)) (node (lf 1693419988130267224) (lf 1103509463061299236) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 156132597514260) (lf 954875280517398604) (lf 7674638252865355120666) (lf 156132597514260)) (node (lf 105015911309487) (lf 8043645201829859950636) (lf 105015911309487) (lf 105015911309487)) (node (lf 1826911) (lf 126458065109076) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 134704671424600) (lf 3162391) (lf 3162391))) (node (node (lf 88859811120685952419553286) (lf 85768618180636) (lf 828759099465662500) (lf 88859811120685952419553286)) (node (lf 1646665) (lf 918844280247222324) (lf 1646665) (lf 1646665)) (node (lf 7047274537) (lf 1103509461182251016) (lf 7047274537) (lf 7047274537)) (node (lf 3211591) (lf 855758700151996424) (lf 3211591) (lf 3211591)))) (node (node (node (lf 614411) (lf 85770967089180) (lf 7453178237092054122508) (lf 614411)) (node (lf 7449468967) (lf 954857684640038952) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 9150485882748046737466) (lf 1695823) (lf 1695823)) (node (lf 1657384043480219696) (lf 137999044624410) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10403111059) (lf 116557561364532) (lf 101166478606356) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 1035944469373550632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967054487) (lf 112163608428616) (lf 14967054487) (lf 14967054487)) (node (lf 2056427) (lf 1130517866820010022) (lf 2056427) (lf 2056427))) (node (node (lf 10671579287) (lf 1117009265149542484) (lf 118758396592166) (lf 10671579287)) (node (lf 141300197744825) (lf 112161729380396) (lf 141300197744825) (lf 141300197744825)) (node (lf 193520556769360) (lf 126458870415456) (lf 193520556769360) (lf 193520556769360)) (node (lf 3211559) (lf 1103496271069052996) (lf 3211559) (lf 3211559))) (node (node (lf 26940786647049) (lf 1008892084880834588) (lf 8560081975002093977638) (lf 26940786647049)) (node (lf 48933703852041) (lf 1035944469373550644) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638249672) (lf 1130507969470382092) (lf 15638249672) (lf 15638249672)) (node (lf 3244369) (lf 90169080578056) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 286739) (lf 3490133) (lf 9127378952) (lf 286739)) (node (lf 10920940888539839889416) (lf 7527091322972686172188) (lf 8560226090190170095654) (lf 10920940888539839889416)) (node (lf 114912455598217) (lf 1053962166686400564) (lf 114912455598217) (lf 114912455598217)) (node (lf 59930564976683) (lf 909804098797781004) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1155085) (lf 918820090991050763) (lf 96766418878476) (lf 1155085)) (node (lf 16040468655) (lf 1053936877918584872) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 112162668904506) (lf 5302214727) (lf 5302214727)) (node (lf 1007715) (lf 16443015204) (lf 1007715) (lf 1007715))) (node (node (lf 945853788618670227) (lf 126452897726516) (lf 107764488110100) (lf 945853788618670227)) (node (lf 136352328261814) (lf 119853479051304) (lf 136352328261814) (lf 136352328261814)) (node (lf 1108007568621060246) (lf 116561655005256) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2105595) (lf 1130534359494672422) (lf 2105595) (lf 2105595))) (node (node (lf 14966841503) (lf 1008926169741606923) (lf 107763951239216) (lf 14966841503)) (node (lf 9445602264933595545776) (lf 116559775957036) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140752589668560) (lf 15435874404) (lf 140752589668560) (lf 140752589668560)) (node (lf 3457321) (lf 1103509465208782916) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335443) (lf 3391845) (lf 747672309632122888) (lf 1335443)) (node (lf 6862972516324592599178) (lf 8265006121918684200988) (lf 972885284000301124) (lf 6862972516324592599178)) (node (lf 58829979639883) (lf 8486340043499488362550) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224444023324234301610) (lf 134701583253524) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552835717) (lf 94560953106443) (lf 7969786150348663422988) (lf 112711552835717)) (node (lf 864788446912544912) (lf 954863182198259752) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510223437) (lf 1116994970223149114) (lf 6510223437) (lf 6510223437)) (node (lf 2056419) (lf 16443326538) (lf 2056419) (lf 2056419))) (node (node (lf 153937533632520) (lf 12214919222) (lf 828747003898052630) (lf 153937533632520)) (node (lf 105015911211163) (lf 16643981352) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368585) (lf 8265096220299510841420) (lf 14564368585) (lf 14564368585)) (node (lf 3195139) (lf 134702523875376) (lf 3195139) (lf 3195139))) (node (node (lf 15235113123) (lf 126452897726564) (lf 122058542137406) (lf 15235113123)) (node (lf 1613893) (lf 837769590141796404) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 1130485978969063432) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375413) (lf 1130522267282505802) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221568645) (lf 3457393) (lf 972878683709308936) (lf 13221568645)) (node (lf 11068532859376786243596) (lf 8043735265026314502172) (lf 7969930296323065118788) (lf 11068532859376786243596)) (node (lf 8634004080183119200394) (lf 8486484158687564480566) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906480301) (lf 1130488178931875862) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695889) (lf 136348770959400) (lf 11811553300) (lf 1695889)) (node (lf 12550824083) (lf 1116994970222805032) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 954868680830386240) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 134702523777060) (lf 7986798647) (lf 7986798647))) (node (node (lf 120409073885339) (lf 954873081225707592) (lf 12349292570) (lf 120409073885339)) (node (lf 35738356211743) (lf 8043600165833586163756) (lf 35738356211743) (lf 35738356211743)) (node (lf 12765696389844702937114) (lf 136353133035596) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3178765) (lf 1103512762401538096) (lf 3178765) (lf 3178765))) (node (node (lf 11544076420) (lf 16643981323) (lf 127557845188696) (lf 11544076420)) (node (lf 7822338331541218279556) (lf 12482723892) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365787996386) (lf 1103489669972656136) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3375425) (lf 76974940848136) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4899282953) (lf 3391869) (lf 8560226073697495678984) (lf 4899282953)) (node (lf 8707709974640019669132) (lf 1116978477548732444) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082829) (lf 8265006138411358617658) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449944145) (lf 1103509462121775126) (lf 7449944145) (lf 7449944145))) (node (node (lf 5435957257) (lf 1053936877918584843) (lf 909817289648668692) (lf 5435957257)) (node (lf 105015777091751) (lf 13422362664) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308436063486623812) (lf 12885721152) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 141303956185273) (lf 1103478676869480486) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12617752730) (lf 1117004867103031372) (lf 8781587012478017601562) (lf 12617752730)) (node (lf 864796144299262110) (lf 105564659515436) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025195679) (lf 8634085152666482901082) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522841) (lf 138004280049768) (lf 3522841) (lf 3522841))) (node (node (lf 819750800901554310) (lf 7822194192156302082076) (lf 7969786163542802956324) (lf 819750800901554310)) (node (lf 48933703852103) (lf 1053952271081603124) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047258153) (lf 693631316683603980) (lf 7047258153) (lf 7047258153)) (node (lf 3162443) (lf 1044909887320129544) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 127552476479496) (lf 1106053)) (node (lf 90067113590792198824411146) (lf 7084387479601361141788) (lf 8560081977201117233194) (lf 90067113590792198824411146)) (node (lf 128107668971721) (lf 1053965465221333044) (lf 128107668971721) (lf 128107668971721)) (node (lf 109412288176133265261609002) (lf 1103500665357533196) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 42334217805837) (lf 981870486713761803) (lf 111060070252556) (lf 42334217805837)) (node (lf 12819226791) (lf 102258474123304) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 9150539925943575281722) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 16845717546) (lf 811059) (lf 811059))) (node (node (lf 5704687637) (lf 1138740) (lf 972881979022753812) (lf 5704687637)) (node (lf 16644571321) (lf 14630469672) (lf 16644571321) (lf 16644571321)) (node (lf 1777753) (lf 119860189937736) (lf 1777753) (lf 1777753)) (node (lf 2105581) (lf 138001058709546) (lf 2105581) (lf 2105581))) (node (node (lf 2886000675) (lf 1053962166686400523) (lf 127555160834096) (lf 2886000675)) (node (lf 1153027620096901296) (lf 119858310889516) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7181475939) (lf 136354877866086) (lf 7181475939) (lf 7181475939)) (node (lf 3244331) (lf 134704133701702) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 3539301) (lf 7010528434717234380808) (lf 1089541)) (node (lf 8633913991695749628042) (lf 105563585773596) (lf 122058139484230) (lf 8633913991695749628042)) (node (lf 99740291233317385855918090) (lf 105565330604086) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 893035) (lf 134703328296980) (lf 893035) (lf 893035))) (node (node (lf 7527046280383705464964) (lf 109960223064104) (lf 7453340366678639755276) (lf 7527046280383705464964)) (node (lf 105564995944592) (lf 1035927976698888232) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085573325) (lf 9150639005135377612858) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859763) (lf 16443490398) (lf 1859763) (lf 1859763))) (node (node (lf 32437539397651) (lf 981886979388424203) (lf 111060741341206) (lf 32437539397651)) (node (lf 9224227824150619963546) (lf 918828887084269612) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711885001) (lf 116561923440716) (lf 16711885001) (lf 16711885001)) (node (lf 3293443) (lf 1130507971886301232) (lf 3293443) (lf 3293443))) (node (node (lf 29140078370853) (lf 819211) (lf 114362363281476) (lf 29140078370853)) (node (lf 55531042054213) (lf 981884780365135924) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 1103472077786349576) (lf 1892455) (lf 1892455)) (node (lf 3506485) (lf 1130534361910591562) (lf 3506485) (lf 3506485)))) (node (node (node (lf 73735) (lf 3506547) (lf 855758700689211400) (lf 73735)) (node (lf 130303739125925) (lf 8634031075386093895708) (lf 8560226109981379395658) (lf 130303739125925)) (node (lf 1679437) (lf 8634085132875273601078) (lf 1679437) (lf 1679437)) (node (lf 7449960495) (lf 1130493676490096662) (lf 7449960495) (lf 7449960495))) (node (node (lf 1302663) (lf 94567328546860) (lf 573460) (lf 1302663)) (node (lf 1387172460461703188) (lf 981890277923356712) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6107586579) (lf 981890278594658368) (lf 6107586579) (lf 6107586579)) (node (lf 2023655) (lf 134701180829732) (lf 2023655) (lf 2023655))) (node (node (lf 6862900449933387776138) (lf 109960491728968) (lf 114359544709146) (lf 6862900449933387776138)) (node (lf 11732417495893667069982) (lf 7379535393577343860780) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610245001371) (lf 1008922871475208276) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326221) (lf 134703329247300) (lf 3326221) (lf 3326221))) (node (node (lf 30239724216359) (lf 819740897712603164) (lf 7674593222366639472676) (lf 30239724216359)) (node (lf 954875284611965060) (lf 981890277923356724) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1108016365720846502) (lf 1103492968507588616) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3506497) (lf 693629111150739464) (lf 3506497) (lf 3506497)))) (node (node (node (lf 900799099506311300) (lf 3506557) (lf 909804095509004300) (lf 900799099506311300)) (node (lf 3288719399) (lf 128653330300956) (lf 3288719399) (lf 3288719399)) (node (lf 114912724033677) (lf 9150449853951027707962) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315726385) (lf 765696606900404250) (lf 7315726385) (lf 7315726385))) (node (node (lf 14026940557) (lf 100064886702132) (lf 1071946878649925652) (lf 14026940557)) (node (lf 105015642841255) (lf 112156897542184) (lf 105015642841255) (lf 105015642841255)) (node (lf 12544308436063486509076) (lf 9150639008433912496192) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 9445854497302812229816) (lf 1103489671985922086) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1302559) (lf 1008922871206674443) (lf 107763145932836) (lf 1302559)) (node (lf 175926223028272) (lf 8633977040986658373676) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070879) (lf 126458467762266) (lf 14967070879) (lf 14967070879)) (node (lf 3391773) (lf 1103496270666399806) (lf 3391773) (lf 3391773))) (node (node (lf 8486322024707295297670) (lf 819740897712701468) (lf 972878685588357156) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 112156897542196) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121032777) (lf 1103473177566429196) (lf 8121032777) (lf 8121032777)) (node (lf 3342667) (lf 7453160220494521352200) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597573) (lf 3277151) (lf 828752500516749320) (lf 1597573)) (node (lf 102816082665643) (lf 8043618171436002656284) (lf 101166881488944) (lf 102816082665643)) (node (lf 972891882211803272) (lf 136347495727156) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 130307900334251) (lf 1130534357749841932) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 81000834017453136398098442) (lf 85770967482396) (lf 828752500785184780) (lf 81000834017453136398098442)) (node (lf 1450033) (lf 119852807651368) (lf 1450033) (lf 1450033)) (node (lf 16040730831) (lf 8486484160886587736122) (lf 16040730831) (lf 16040730831)) (node (lf 2056437) (lf 1507451) (lf 2056437) (lf 2056437))) (node (node (lf 12282159251) (lf 954863185889493046) (lf 972885277557686292) (lf 12282159251)) (node (lf 32439015923739) (lf 126450683117608) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426865737) (lf 123158724870216) (lf 66526426865737) (lf 66526426865737)) (node (lf 1941693) (lf 909820591472197674) (lf 1941693) (lf 1941693))) (node (node (lf 11208532131) (lf 14630469643) (lf 13557497930) (lf 11208532131)) (node (lf 5033746499) (lf 123156845821996) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 16443179131) (lf 15504007331) (lf 15504007331)) (node (lf 3440941) (lf 138003608223814) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630585349) (lf 3391851) (lf 7010555456314998652936) (lf 4630585349)) (node (lf 24741897609229) (lf 9150485866255372320796) (lf 999913478834339920) (lf 24741897609229)) (node (lf 120410282221763) (lf 8486421108292781178934) (lf 120410282221763) (lf 120410282221763)) (node (lf 893029) (lf 134703730999316) (lf 893029) (lf 893029))) (node (node (lf 647185) (lf 116553870016523) (lf 765694402843820052) (lf 647185)) (node (lf 3557187603) (lf 900822184887795752) (lf 3557187603) (lf 3557187603)) (node (lf 123709085556881) (lf 9150485886046581620800) (lf 123709085556881) (lf 123709085556881)) (node (lf 958565) (lf 16846274670) (lf 958565) (lf 958565))) (node (node (lf 85231410240267290920763402) (lf 102263910334522) (lf 6493992586751244533782) (lf 85231410240267290920763402)) (node (lf 12685107373) (lf 94564711301164) (lf 12685107373) (lf 12685107373)) (node (lf 136904298930377) (lf 123158993305676) (lf 136904298930377) (lf 136904298930377)) (node (lf 3482023) (lf 138000521019440) (lf 3482023) (lf 3482023))) (node (node (lf 55528894275589) (lf 15435874315) (lf 14496235590) (lf 55528894275589)) (node (lf 112713432342723) (lf 864793387331960884) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029808365639) (lf 1103475376321282056) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391803) (lf 1130534362313244752) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122439) (lf 3424633) (lf 8560172030501967134728) (lf 1122439)) (node (lf 130304007577765) (lf 8486484144393913319452) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710733) (lf 12214632502) (lf 59928551710733) (lf 59928551710733)) (node (lf 131407344877774) (lf 101165137092630) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1695903) (lf 918828887084204043) (lf 15570108436) (lf 1695903)) (node (lf 34638307680295) (lf 1053947873035026472) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295916691) (lf 1008911876358930496) (lf 14295916691) (lf 14295916691)) (node (lf 13872496543863466164312) (lf 1103496268921569316) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8043618172539877081226) (lf 13422878792) (lf 828753601236353050) (lf 8043618172539877081226)) (node (lf 106115691405471) (lf 9150422824656682041388) (lf 106115691405471) (lf 106115691405471)) (node (lf 1126021967331803290) (lf 1053958868151599188) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3260687) (lf 134704134553680) (lf 3260687) (lf 3260687))) (node (node (lf 88858040197222780681601030) (lf 954848888546983964) (lf 828755800930730020) (lf 88858040197222780681601030)) (node (lf 12027736542807803314182) (lf 1053947873035026484) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 57731273498665) (lf 1103500665089097736) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195205) (lf 765686706262409224) (lf 3195205) (lf 3195205)))) (node (node (node (lf 106507) (lf 85771235426332) (lf 6272586616372495335436) (lf 106507)) (node (lf 4228243499) (lf 837764092583575592) (lf 4228243499) (lf 4228243499)) (node (lf 1062963875027697804) (lf 8265042167208377647162) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1657385143260479536) (lf 101165405528090) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1204243) (lf 112155286732811) (lf 91264163037204) (lf 1204243)) (node (lf 7010591510958326464662) (lf 981901273039798312) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134154915848388) (lf 8265060189303468556360) (lf 134154915848388) (lf 134154915848388)) (node (lf 1007723) (lf 1103492970520854566) (lf 1007723) (lf 1007723))) (node (node (lf 4228112407) (lf 1053958868151468043) (lf 96768163708966) (lf 4228112407)) (node (lf 106115691421881) (lf 8486421102795223040044) (lf 106115691421881) (lf 106115691421881)) (node (lf 1585320401457315920) (lf 1053965465221365856) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227941) (lf 1130534361105285182) (lf 3227941) (lf 3227941))) (node (node (lf 26940786663433) (lf 918820090991247388) (lf 8560226089090658467876) (lf 26940786663433)) (node (lf 44535120437257) (lf 981901273039798324) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915977) (lf 1103478675124649996) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490125) (lf 6051225685288554807304) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 7969732104954111623176) (lf 1597575)) (node (lf 102816082649251) (lf 9150422815860589019164) (lf 1071957878195994672) (lf 102816082649251)) (node (lf 1663051) (lf 15704342580) (lf 1663051) (lf 1663051)) (node (lf 131407411765419) (lf 2056212) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112710479126669) (lf 1116978478555529244) (lf 828755799320117260) (lf 112710479126669)) (node (lf 4362477609) (lf 426024) (lf 4362477609) (lf 4362477609)) (node (lf 1071978771065200842) (lf 1008908577824047162) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2056439) (lf 16443277380) (lf 2056439) (lf 2056439))) (node (node (lf 5972877333) (lf 100064887078966) (lf 972891874627551252) (lf 5972877333)) (node (lf 105016045559963) (lf 1117019159478976552) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510288969) (lf 126457259802696) (lf 6510288969) (lf 6510288969)) (node (lf 17248821441) (lf 1130525563669954602) (lf 17248821441) (lf 17248821441))) (node (node (lf 11476983971) (lf 1053965465221333003) (lf 15973417070) (lf 11476983971)) (node (lf 15235326147) (lf 9150620983040286703660) (lf 15235326147) (lf 15235326147)) (node (lf 59930430971973) (lf 1130480481410842632) (lf 59930430971973) (lf 59930430971973)) (node (lf 3178801) (lf 138004682096710) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630683653) (lf 3211631) (lf 882806691161735176) (lf 4630683653)) (node (lf 59926403915789) (lf 8486421093999130017820) (lf 1071984267011932264) (lf 59926403915789)) (node (lf 129207314800843) (lf 8486457137089800208438) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315693613) (lf 118755510910996) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187979) (lf 9328951336) (lf 747682203089190932) (lf 1187979)) (node (lf 12550856883) (lf 1008908577555300392) (lf 12550856883) (lf 12550856883)) (node (lf 941365585509941392) (lf 8486421113790339317824) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007253) (lf 1130496975964553252) (lf 2007253) (lf 2007253))) (node (node (lf 102815008792731) (lf 12482723851) (lf 8560226081394077073430) (lf 102815008792731)) (node (lf 12684992669) (lf 11543150636) (lf 12684992669) (lf 12684992669)) (node (lf 52232909840411) (lf 8634112166567665778764) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 1130517867491098672) (lf 3211529) (lf 3211529))) (node (node (lf 11544076450) (lf 15704580202) (lf 122059347443786) (lf 11544076450)) (node (lf 112713432342661) (lf 981886979388424244) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407277777123) (lf 134702523547656) (lf 131407277777123) (lf 131407277777123)) (node (lf 3522875) (lf 1130534363252768862) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1140924421) (lf 3539321) (lf 999873890375745544) (lf 1140924421)) (node (lf 6936768500368374268044) (lf 9150593952646429409308) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124497688531386380) (lf 136351656640566) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 131407076245678) (lf 1130514567211335702) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1140957193) (lf 981879286095626284) (lf 101166075904020) (lf 1140957193)) (node (lf 11437512784544503578646) (lf 954873077803057192) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698569923) (lf 123158187999296) (lf 14698569923) (lf 14698569923)) (node (lf 141303956300009) (lf 1103512761596231716) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 156132597514252) (lf 981896878281670732) (lf 101165405093914) (lf 156132597514252)) (node (lf 105015911309471) (lf 8265006130714777223212) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690034767) (lf 9150639019429028773972) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227927) (lf 118759604838488) (lf 3227927) (lf 3227927))) (node (node (lf 88859811120685952352403462) (lf 1035913683047612444) (lf 7010555471708161441828) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 954873077803057204) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500754985) (lf 1130531058946473992) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227975) (lf 882780298318872584) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1155211) (lf 85765396856843) (lf 8781343810401557757964) (lf 1155211)) (node (lf 7449600047) (lf 981879282806915112) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 109963645616186) (lf 5436465227) (lf 5436465227)) (node (lf 1007735) (lf 909811795379175450) (lf 1007735) (lf 1007735))) (node (node (lf 12013723795) (lf 119852807651339) (lf 101166881308692) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 1053958868151468072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577667223) (lf 8043735289215570313288) (lf 16577667223) (lf 16577667223)) (node (lf 2056411) (lf 1130522264866586662) (lf 2056411) (lf 2056411))) (node (node (lf 12819095707) (lf 14227767303) (lf 127554489745446) (lf 12819095707)) (node (lf 141300197744817) (lf 8265096202707324796972) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025179345) (lf 128657893703776) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227943) (lf 936856482887630916) (lf 3227943) (lf 3227943))) (node (node (lf 57727649128485) (lf 85768618278940) (lf 972878685722574886) (lf 57727649128485)) (node (lf 57729796874249) (lf 1117009263874179124) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355080093896) (lf 882782501033508876) (lf 136355080093896) (lf 136355080093896)) (node (lf 3375445) (lf 91268592222216) (lf 3375445) (lf 3375445)))))))
set_option maxRecDepth 524288 in
private def p37329 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1df4431878ca6834d043bf536b80a64d429b4c0bd01264d9e3a888610e8d4d9603f804301554c5e3808cac9c8f124c98b47338916123c7c647318fc602f4399875a8e4b1dec3c087250e621cf43f08e468e571cac9b1c75501794d863358f1aa6bf02f43a887550e4a1cac39e87df1c8f391c034535d817a0f543aa935b90a21f7a9acc78110321f829abc05300aa3bd29aac2730cd63bf47c89351091e1e0439887e107b14d4e0c4822ea6a3063c0ec534f8b764d3a98bc07f0dfe1bf498b534f872e0f6a9a6c0530e021bf40eb930303123c2c145822ea697123c79b530181024c0272cc0f701f64c6c73941399d6e04e472c8e98a523011494853498cd63d6a3d0c8630f414d1e042849301b539669989309051e016c38086ff0dfa0b9c1b581e70192035c0c3817f0056065c2268e931d1e3aa472c8233046a37b29a0c8510ea904e699b81389e5702f43aa872b0ebe04523d2c7310f4939d60b881751cc9391e00283d48fdb01e403d8e7282730a3c38587070e0204e41b3836b05ce0e3a3aec8610eb904e67448e931d6e0a3c03f933f02721fb40bf818701ae1c2c384826100b608cc723807f0dfe1bf43358f5b1cb24c5c7aa4e4f851e016c723c2e703cd1fb6147805b03ce0b9c78741398e161c24147807f267e098475b86ff0dfa005401593411c9e030c06b816f030e02bc055844d089e05647478027263600543858709051e4cfc130805b00f6391c7448f2b1cea3d0c79d80fb092214fc305842f0fda04e2978c8410ed53cae0fe82331cb201ac6e84e598dfe1bf43058b8b1cd6395629f8eb09c9f0a3c02d870106d60b9c978806b1d923cac0fe8dc29c8f1c2c384828f267e09843808e4706d60b9c1798e589c8f009c98d802b0dfe1bf406b81870306113472a8e4f1c8e397c73282330c1614fc5c553418e161c24147807f267e098475b934105ce2a2c9a293431e1d4bc638587070e02030c97853458dfa2c929a1c701041a2b229a0c02b051e01fc99f87010dfe1bf41b580d7089a3a3c75486fd0c162c9299fc7010dfa067c117533d8e020dec1738362a56b4ad4150533b84de014c38080bd0f3e1d541b6872b06c61dfc16a81d6a6334c643bd5339851e0bf299bc049032e070a99ac2a1256a075a999c8610ef54cc638587090e021bf4132826901060a2c997c199045d4a2e22786ff08d6119c7cf8f8b1f6e0154240839307be4cac7df84990ae215cc945532d90c21f6a995c48100aa05d405e875526531cac3ef83d2a64f218c3a947ed8ed621043f652f38e161c1c38092f2a64b1c0437f93238102054a990c70b0e0e1c041b1931f86d60a141c752fd8d561a7c02c805b05fa4bf298ec0eb00d54c6e0bf92eca633218439e53098e021bf40419308a62f119c224529d810a4a7298ac7310f014c4e354869f030e060c2865311808601aa41bc869106d4c3e174811aa61b03b4155530b8f0202f43988758a6031c0437f9300a6130a2c11541bf837e00540e35307881601c2982c081260102e605d80b92607063c0eb530181fa055a3cfc2a1017a1e7c4308750a5ff12347cf52fd8e02033c068836aa5f71c0497cc0c325ef03141b552f5832e079a038c05700e1211e33b87378e6e211a979c0c501e24bc61c78366880f011c203486590ca1c12977c0f105554bb638086ff06cb02040ab436386ca03541b152eb8d7e0ef427852d9a5b21ed2974c6bf0a521bba973c1a103461aca972c33d25911b6e27488070db61ce639c885ca5c704cc0ae52e190aa1ea643487a88e6b215c39a87cb06dd4b7e14b836ea5b71c142bd92db10cd4b7636686bd0e3a0c0c37747c78092070239dc73b0f8e0dc216fc37105be1f1c3d9c8730f654b6e434881aa5b321cc3d352a1859e1eae38292a10f554b5e35a86daa5ab1dc4401c85910051d9639c87648fff1ffc405c87310154b4e380832d065e0b1411452d18ee24b3e42c87aaa59b009c014859ca597069c1468228a593027c0b452c78d4e1a6493c52c58516089a961c28904514b0626484cf076600343ea88610e454afe321843b08e54af62bb84c590ae216440e44bb8976031c26252bb8336066495852b9865a4ac40418199051608a295bc05701e201aa379c71b0de54ad63bd92b390c21e7a198c701066e0cc2958c70106614abe06180c70ae14ab636586f0a5570cec38c52a9819a034c01652a78c6e4a9635b85ad25471c1441492a190b221aa94fc19b033a1aca94ec49908994a6e36586eaa533127406d52978d921bc294ac05700d54a4e5b2833718dd4a4602b841300dd4a3e24a84c2a51b1bf43808cb0a5170f4c25587db10c21fea944c2870cbd142e28586a30a094a1e38385888b03160438c4ddb9ba214fc6ed5285810a0e6c942440780ae03cc203806ca50b11942498444a5071c141b7886710d21f22940c6c50a421b6a93fc6470d521a6c93ec33f0e3149ee354869b24f30cf438c52778df2109431985438a861c14405927590e62192939c19f044d49c635a86d90b4e49be42a882790d2209a936c24124d71c143cc884910d949a637c84250a91499e0828166a4cb12c425c80daa4c704140a852618d6a1b1436d525f89aa135c016525d8c760a7433e525b8df60ae41a18318a4b3067c14481eea4af18e422e5255853a18ec120525383a6081236bc6b50dad34d625284a91a69) (ReplayFast.packedGroup 6 0x4fda16bc16f0dfe1bf416b940b1ed90b5e37f86f50dfa1c0418a8c9d06a232c429f853d0c12181477c8d9b05b60b5c93a540d8dfe1bf4380940d1d39503e3b0818326a64ff406a86ff0dfa1c0407280df01ce39ac74e8eb11d6e3a4c6f48ead27ae391c747940d9d520c54305853f19314c2e98581d88ec31d84725540b8a7e182c6b954098d4e1a7c2e753538ec2061472547618d561a7c0898e8d26a60d041808760a7db123c752476184f60b649f6876127fa39aa9f6d3fd1cd607cc0fb82d90e023a4c9f6831518554d4e9a98e9ca7b3035432e5353a8123ac474693fd1cd64f649a993fd1cd601e40b780d701aa1bf474c837b1d2603949f58e9309224e6c9a18e8ea7b3030c06a81f71d324f647495409830e3a729a9ce8d01ae035437e870106c60b543b0827d27d51d8602780fb02de4d4c3c088190ec20452a03c18f062a08c410753f18dfe1c049f883431939501637f8cd4a807035c06a933aa80316bc33053ff9e4a092477053fd83024a449da53fb84ee09b479753f984fe3c9297ac0d5019e4bd29fbc3e507a94fd62d781e8869f0d3c9f9c36d05594d4e06a80c90dfa1c0498181d726a63a3a97fc49125fd4fc637f8c4aa7df21043e153ed9d1e092474453eb8cba3ada9f4c0c301aa0ab29f3c36d04620a9a997c701050a4d22993c00d017a4c9c393479390321e4a762c6fd0e023b147858083265d4f8e9f18e848493066412453e581b2130a9f1c3151e491f6642887d8a7c3066413253df85023b929eec38b061d4f6e3e287e2a7b30dec15653d780fe1bf4380824b04554f56143865ca6cf4d9c05e424d809209340cc81bca7a71d4c05e53d19e160c5479753cf810626fa9e6ca4f06e9092637e87010106092411653cb86f60c02727c1971c9d4f263a0874aa78f0c5410753c38e024f0a9e2c05b27654f0e0bf828506cd4f0603d820ea77f0a641ba53b781021c2c37f8701002601249db53bd850208ba4dfc6fd0e0226fa3dbc8690f6d4eee4208790a6df39ac9a2d2911ecf3d9c725533f81860ab2959c6e9061d1d3e3e2874e9cf71e4c40c874c9c3f01fc076825526dd31b69878a6e949f215c3e549bf833e0a24117483f8216043c52747b587ca39ea397c793001a206439747878db21946382885510d2219a210c7ad069321243c341578f6a4a344df92b318da0d049a2870b0dfe1c1c37e87011c3e0d246b989c313820e2c73592911c960b64746828303da4cfc9d981e70b5e3a3c74480270056062460f81af02aa055c5d1821102da035c054878d089a19746a288631d523adc210883f0ca1387e37e89230f6a26fc9598c6d06821c2c37f87070e020e2c7358e1f2522392c08e8dad01e201ac9dcc01300864ede0b68154a76b1a7c354850c937f1bf44df46db8d6a132428d86da8e731ce440353b385064bd23dac7b525194de6380837b06c51ed63da9378a763009c00981c2901b21a440647b585721bf460f86bb268a1bd418d87b510e61e9c37e8c1f059a06cc6c553af853e0dba39dc73b0f69215e42c8856900321a440053ad8d760ad416752b386da4eb4946478b8f164acc1504c6d8dfa1c0463693ad8dfa4de41a18cf0a7574d449d4c5af0cad4e9e15a82cca627020437e870126254d260bf836aa62708b4115802701aa4bb2980c5d524e14a460be93009ecf047470f4ec98dfa0a4c0a9c4970cb902ce545829702a604e475b80b31dd607c40fb81f91d92370c7b3929125e7030c9795291a5224d220a9c0b305264c4c5458eeb03e207dc7648dc3008a054a6edcddb1b514c4e380829326260dac179869f0d52143437e93a5893a19729d1c49701b54e7e136826f1dc939660288f1f1cb205e408a40b3852e02cc9cf938aa7434ad41b5539f85264e4434f87010d523a34173836b030e14329c8c70103060ba41b5536581d64d929c6c29326771bf432e530f9c3e39ac0ad8de8816702cc9c78293052e4e340a9c0570dfa01ac063865c816702cc9c7930926fe054c009931b0fda3a3c99d81f71b59071e02c8183261d054e984815326361fb49c7937f01663a3c99d81c727214e7637e8658a6770a4c37e818f01724cea0a9d38f05261bf40a992b581ae19720a9c027271e0a4c9bf80b304de014c37e870106ce0db40de9391114e1e7c05cc47d0cb902ce9c7829304de4c2438586ff0e0205bc0598e8f06d60d9c16a82e906da4df404092ed02a6009c00d801302da06f498e9391256a02e29bed37d1c954e3e14b938ea6f702f4993878c9d7f3afc9bd8df4a6871bf40c7933b26862c929c7d38b1d6e04e4353869f271e36b40fb85cf1d4a16ec590539b81060a2c38086fd045608bc118818926754e6637f86fd08924e04227803101254e5e0c785bb03bd4d069a09302a72b21443bf539381f63caa9c8c1f103ee36c275fc23d046a3afa9c7c057271a01ac079866b1d594e3638580130086011498d93311bd205a47448e1f1cd6056c11e81f113951d064288740a71704e4746538985aa3caa9c3c48f1de93cae0288f2aa70b21cc3da45b38b6616ec7cd538381ae0daa9c0c6ff0dfa02142248e0308ce3e429bfc0e51b594df60b88e6aa6f708cc6f653798dfa31729bbcef90b763e323a4c8630e914dd677e8e471be149d6349870524ea21329b9c64d1ae54dc6077936f809202aa9b6c07b00a6063c9a882110efb)) (q (ReplayFast.packedGroup 6 0x83c14e834c9d133a84149826b01b2032c29f86ff0dfa3a247b58f6d1ee250fe226839126553a267508291050e09ac06c80cb0a7e05d403c86ff0dfa3a24a1f844d07220e6c9d49442a8a30f94642cc850179510e0ba807928863bf479f8f911f0207dc072848d288b0f949af544382ea01e402780e709064cac77a8f37031e07dc985543f809e1bf47d18f3b1df2039c241818f03ee4ea49854ea18dfa1974750853f0d3e1aa424d943f0a193a8637e81531d4150f637e8701010608bc00e943c9d431bf4a218e8904ee511429f81750ec201e402786fd28563e8c07d80e7090602f43a9875510c621443b4878d0fbe04dca288fa30906033406980c71f1a0fac9fa8ea1041d3a2629f86ff0dfa3aa474480850936007c22654458dfa054ca22543d8e161c2437e8701010608ac11780db033250f2a22c0590ec21bf47448277288614fc0ba8079009e1bf47d180e7090602f43aa88510fbe5114a28c6610b5e3e34a27c483289b013ca25c3eb07b1511603c853f1f46039c0ba804f090602f43aa88510fbe1d4c431878d0ed2016406680c71f1a0fac9fa820f1d4204dca07c00907a54fd602781890016063c1ea93f51df13a860ac870904623a8405580b1009611ca750c7090e0211dc704808f190d3a2629f8ea928763a2478a47619d6204cc09a8079009e503c75084a1288a09ac1438293051a1cbc78887611e5e037c018823526ce0242a24c4972675511e00f80da9d43503c03c86ff0e121bf4a0f8085093611242268391073611ec043944504d60a4c3978ea11ed5511637e9443283f14fc754540f8a7e1bfc37e8701062a503c00e8019003e0344069822f283d510e24d865ca87f3db4149943ea8830a4c32e543fa7223d52a07c53f062a503c78a943b1f1950f60778268a8771c0404186fd051a08bc01586ff09361132a07c3151d133a24a018e8ea81b09ac32e5403892e4ff637e936f851a1972744c53f016a1bfc38486fd0e023aa4042849b089211340158391073611ec0438e8926560b5c146822ea65701e4750c0e707d64caa744c6fd0e0209ac13880db045e03b47854c858eaa1d0403440b5816a4dba3e3ce111c8e3ec23dace171c8e3eda397cf731ee237f429f940e85af3c7c6fa8f1b0a7e391c78c40b58f6a039416b8e9328421ed406f8de901ce3ab47238ea905ae4f3c74794031d6e182c37f86fd0e023a7405a8315072a3264750842308de321205ac7b501be37a40738ead1c8e3aa416b93cf1d1e500c75b860b01ca3a4c05a93fd0fda3a74a0683151d62061472580fb0e5e3a240cb82550f8d1cbe0278035031a1cbc10a5439862a04f2a1bd33d1e1d50d67b594338dfe1c04a18c315193950be3ad80bca85b0c5437e8701283550ae732853f1cbd3dde9fc8f768f6b1ed47524f779e2209e47bb4f67889a508c1cd8f688f6b3d9c3da82d728434cf474c4f679d3a4dbc16b93cf1d1e3d9c9fe82d7279e1fb4a10816f009e500c9fc80bd0ea6218c3c687690f6a030c06a8315026e001c107823105554f9e22784489ecf4ff416b93cf0fda50840b7804f28064fe405e875310c61e343b487b50186035406780c902b23d9c9878e8f062a4f9c09e800701f2083c7198231009602aaa14d3cf1d1d3d9ea1481851ecd50a609982d7279e500c9fc834128421ed49fe87ed02de035c06180d5019e032437f86fd1d6e3a3c75893e7281a3a841cd844ca84f030c06a82aaa84b07b415382d506da0d2a9f3c04f017a1d5c42087c30eaa21443ef875310c61e341f2839307aa16bc0f481ed03120b5410793e7069510c63058430a7f309dc9fc53b58aba4ed2a11c75510a21f7c1c8802b009e0f949fa83d4a843500c2478eb6a83f113478c541da67a3d82a0dc60b1961506613b83150012002c09e842904291ed674980d701aa1bf432e87b4a82f080c1f8935f809e4d7aa0ac73107b11ed616b81391d3a1ed416b93cf02724ff438587070e0239ac747838b062a31c23dac7b51d6d4bd61e983e51f151ed602793fd05ae04e49e793f71d3a1fb40b780d701921bfc37e94151d1e182c9f680bd0eaa21443ef92f51d02113473e839107361ed41e952f5862a4ff416b93cf0fda05bc02780bd0eae21043e1835105aa4f3c38587090e024bd4744826104662d62a0ac7ed1cd650547475393a7263942a0ac16f062a50543c688630ea64fb405e54158dfa1c0410982991589504614d829d15b51cce3998f9f090e3ebaa07ce471ed94fde9fd82711e210b5e06b80d50dfa197416b4761891a3daa16bc76103060b5c9a9d35304fa09fc77653539e0e09ec7bb42d79d6e503c3b0818326a64ff416b8f011ee63a0ca088f1f062a4fdc2478f96a7ef504478f818f27fa3a0c03c816f01ae032402786ff0dfa02f43a9875510c621443c687df042a182c7d4844d1f2e0e441cd85bb27ee3e12a08d3fd1d0601e40b780d701aa032402786ff0dfa1c04117802b031206642268edb1f5207cc245930b0b763e5a16bd36f0922503c0b7804f00f202f43aa875710a221043ef881705ae5044754853f0ac1504e37f8f190a7e35baa08c0d701aa032402786ff0dfa1c04226802b07220e6c1178f131dca182478a42d78922503c0b7804f00f202f43ab88410f861d5442887df0ec2060c06b80c90dfe1bf416b844d07220e6ca05c04f1d1a3a9475086098b76) (q (ReplayFast.packedGroup 6 0x1f0c3048ef1069a3da47708e47250a124c132844901b62d6425a829d1e6631fc1f28f369dc31c047708f3e9ed31bf43808cb125fe013c326866b28963cda778d2ff04ee013c05e875710821f0c3808f49069a3b8614f8ac89cb308d42498df9a7ce519a304d2ff009e02f43ab88410f860d441a682d506da016c3858709055a03b49d9826705510b5e02780bd0eaa21443ef944e8323025ca0f876105ae37e430480e501be039c3978285032118263b0941f012e0b5c6fc8eb7010a1bfc37e80d9089a0e6c1c8826b25fe05d403c804f017a1d5442887df0c120a1472c94590b764e2a304c7611d6e013c7b58eed0c123da26fcc0850dfe1bf406c844d07360e44135869f0d4e173c97f817500f2013c38083151bf202f406f80e727021ed465685bb26e937e634f86a70b9e1bf438094690eaa21443ef92ff009e4bd47cf42d7a83e02d416b80e501ce06443afc72b1d590b5e04b876105ae3adc13c86fd0dfe507c04292ff02ea01e402780bd0eaa21443bf8df91cb23b843af9285092611341c88ef11dd716ec7464ee1a5fe01e40ba8eb704f2013c05e875510a21f7c77085bb289d3b869c58eec9cb33dac77a93431e6d37e63b092ff00f205d404b82d71d6e09e402780bd0eaa21443bf941f016a1cac72c807902ea09e402780bd1bf2385a75fcf6b06ce0dec7a94e598ebe3e426fccdf91d49385e05a8701069f3bb41a783669bf31d5442887df0b7651326c9c2d506d51cae04286ff0dfa1caa3afc279016a013c3808efd1ee2063c2dd836b05aa077a16bc7610d3e1bf4a0f86a70b9e025c0ba80790e020c54a3482d701be039c3da42d79e0e09dc34f86a70b9e4bfc02780bd0eae21043e182d68e57124c07a944708990b5e3808cad06a2074c5644097816a1a7c38086a9012e0b5c9e78f11051e0b6e1b582f30a190b5e3b080971d6e507c04292ff02ea01e437f86fd05ae0b6c06c826b05160a042268f6b1dda3cbc1cd85bb01ca07dca228f6885b70b5c3b08eb7283e02d4380928b05b64d4c139827d06ce3ba41a7c37b1dd50b6e37f86fd010a1c04117802b0896113c2268493033208ac118869f0d4e173c97f817500f2013c05e875110c21d1ca338e1708d63b8216bc097283e1d8497f817500f2013c7928ee51e2209f416d928b0e560b5a16dc7611e4a3b9413e80971e223c54a0f80850dfe1bf406c8285089a0e441cd932b28a10b5e3af80b50e020dac16a8e591ca24e447874097a83e02143b092ff02ea01e4027870b0dfe1c2437e82db01b209ac224844d089e00ac00b83910736025c9e782831e2a3c4c785932b006e039416b80bd010e1d4413288610e8e02540e08ebe812f507c04286ff0dfa0b6c06c844d005609ac0688701069e0a041168097062703940738191a8ae391c79f409784621d8434f86fd0dfe507c35385cf010a11341cd8029089214f497f817500f202d402786a9017a1d443ab886110821cf43e186651dc21284723809706a20b5408d850c812f01e402780bd0ea221843a386fd010a1bfc224844f0dea04cc1898097273237c46c98df90b7607dc0c84ee18e121bf4380847b015251ac37e8ee08ccb013c7838f9f1e923e2c0fb803707ca01a21a7d41f010a1bfc37e82db01b211341c8826b0ec23c54792932b0cca037c16b42dba83e02143b092ff02ea01e402786ff0dfa4a2c16d805b279e3c549fc80bd069e4a142498f13284611321a7d3cf27f2021437f86fd1e360d3c063943ea7e74f3c9fc93f306990d3e9e78f1b25fe01e40ba804f27f202f43ab88410f861d5442887df1e4a51342d7834f0cd63c2a1a7c05b03da0b541a7528b810a02d437e870101ba039406f80e705ae08bc00e80db09263cfc9eb8e0c85b71d841a093530d3e1bf437f941f0d4e173c04292ff02ea01e40278701017a1d44430874705b61994115822f00560664226844b09264a2ca35c13328d332c43268caca8cf00c404a528b889e08c402780bd0ea221843a3869f0d4e173c37e80971c2e02a4770ca6f0c9a29aa70bce0d1be2380c6f683eb0b7607cc9af46658ec24bfc03c817506824d4c02780bd0eaa21443ef875110c21d1c34f86fd0dfe507c35385cf010a1c0478a8ee50b7632b4099944d1e360b5c249803127ce024a16dc08500f202d437f86fd0e023c94115822f046200ac0cc844b1dc2113c9458035012a385a0c8c0bd0eaa21443bf930b03ba064416d866524e9519606382aca8c73ebc353869f0e02518a9a1c1f72685518e2e79377195951863358f3aa8bf013c98181f71eaa0dec79d47418e821e3aa2ec49b2675515623f804f072e5152a2dc04f28ab0fac1ea5443a6063a2439247618ec23ac2750c37b1ec13a262d786588ec301e437f86fd02ea14fc75080cb01b209ac143829105260a3474487611e223dac7b68f2f0892119422680e507224ea4a2c47619d121284750828d05220a1c13580d9019614fc0ba876100f21bfc37e94550892391c232844d07225144a2b804f0dfa195c2d794591dea510c79b5459809e12343958ef0a8af039406f8df89de3013c3ef877f07aa0f947788f33031e07dc0ec545182ea01e402782d71e163c547728f1301be00c424681f728a151561468291050e09ac06c804f1e323cec77c944383ee510aa29c0e5091a16d4a0b5443831e1bf432b85af03b21dfc428878f0f82) (ReplayFast.packedGroup 6 0xe6604b82950ec209dc03c81730dfa3bd40c78f9f0732365632b8605809e16bc98581f71e6d0e6614383988a7b05cc03c853c87330a5499d8f9e852b12747cf41938ec209dc03c8173009e02f43aa88510fbe1d4c4318315012e157405a86ff0dea0a54a168d9b032615c42a1839907a5150e1f783eb1f4e15fc7d143998f1a01e40058399042a18142a141938ec209dc03c8173009e02f43a988630f1a0a54a16819300b61d5442887df062a025c06c84951f460fac9fa820f046251842dcc0c701b20aaa0c9c2950c961d8413b807902e6013c05e875310c61fa43c68769062a1a9c34f85cf032606569bb93168327192c34f86a70b9e0c5413b817300f21bd437e87010a825064305842d042a32ac1098641031e06540c985b91b2a49d214ac0970dfa0a547128faf093a3a82712c76104ee01e40b9804f017a1d5442887df0ea6218c3c68769012e02d437f94191f760364148857107a60fbc1f58e24852b3e2c3b083150e020a5477c8f3b03ee2b2214ac76104ee01e40b9804f017a1d5442887df0ea6218c3c6876904160d0404b86fd28321ed43e38eff052a4ea41ed4fbb8ec209dc03c8173009e02f43aa88510fbe1d4c431878d0ed2025ca0c87b51dfd3e2e04b86fd1f163ebc24e93d49f171d8413b807902e6013c05e875510a21f7c3a988630f1a1da404b80b50dfe50643da87c71dfe15c41438fb707a615fc78ec3ef1f753bfe05a804f0dfe1bf43e3857107a60f6c1f785af0cc238967db857f1f751f1e24a849d1f6d1ed60278efe8ec305cc04b80790dfe1bf438087c7010a1264224844d089e00ac1cd87611d1e26fca1d822f045a0a041188ea5091e12047c587b50cca00dc9e480948ec31bfc24c80850dfa11341cd839100560d0402787010ec226fca1d822f26a60a0405e87510eaa2184428873d0fbe502c33247618dfe126404286fd089a0e440278f150ec21f7c4288755017a09aca2e93f88f8f025c3e387331e3a09fc0b9809700f2013c05e875510a21f7c71293cf1e323c547c2d3cf009e0e5c7c28761816a013c37f857107a60fbc1f587609f0b125478d8eff87d60f4a712cf1d04fe05cc04b8f3303223a9413f807902e6013c05e875510a21dfc3ef82d71df24ddc79d81f703b2002c1ed42d780f2013c05e875510a21f7c05a86ff072e0b5c18980d90ae20f4c1f783eb1bdb3bfc2bf8efc8627020c3a988630e4e01e402786fd0e0208bc0c481991d7600d400680f91c490b5e1cb804f017a1d5442887df062506460418079009e02f437e8701050209242db822b045e08c40c481911f1a1d4c43187270ea221843a38079009e3b44701803505ad064603c804f017a1d4c43187270ea221843a38ded006a3da477c8df1072e06427b4c04f0b7607cc9854ded8ea6218c393875110c21d1c03c804f1daa37b41cb8031032306440484f3384fe01e40b9804f017a1d5442887df1e323b9478a804f269d3c7604b87c71f5e1ccc7928083137e0d049a9817300f2013c05e875510a21f7c7cf8ef1816a1bfc1cb8ef107de0fac7dd8fb7092a15fc2b84ef1809e0f4a770c75510a21dfc7928083137e3c1c1a09353016a013c37e870127fe0a040f9818b045e075c00e802705aa0b6408d8e688f8f1bf424e87c71d430a4432e47c78e5e37e43e38e599cb23e3478a847f28063e4272cc48709023c64a018fa29bf309c413d8ee88f8f1cbc24e817300f2013c37e80bd0eaa21443ef877f0f8e3c546cc828d2801366602786fd0e023bd478a8f3701060a3411781f7031207623e3c6ff016a12742b8804f0dfa3aa41cb83db07a616bc1f783eb0cc20a343b0cf1b0afe3c72397c49d0d2f1bf49ea453d81f60b6479544239f7e14f413c848f00f2013c0c784230b761cbc98543518d2e01e40b9831506a11a5e06f80e70f8d0d467df82790dfa1bfc7cb848f010a013c05e875110c21d1c1a88f430cd63ec47238493062e38421a8c6971f7e3e5c2478279009e02f43aa88510fbe1d8402d875710821f0c05a82830e563ec46cc945b0b5e07b416a83509b330a0c04286ff0dfa0e4422680c727e51d867df8f97091e013c78085bb07b11cbe0fb8f428d2f1bfc7cb83e507d63e149428fb08cc716c465546098b7632aa2dbc28127ad025e04b8eb08a7b3c04a0e8138884702d438082851d420d9a189c5bb07b50b5ea33809108460646098800c812f1d8405a941f012e064418982d701be039c397828f0ebe04e216bc0970ec2507c0c883131d6e09e404292ff02ea01e402786ff0dfa02f43a888610e8e0b5c09c8f2f0cd63dc472c872e862f08d46fc42d78ec24bfc03c8175012e507c0c883131d6e09e402780bd0eaa21443ef80b505061cac16b85b70dfa1c046588ea50c9a513216bc0b505061cac03c817504f214f418b82d70b6f3dc499e8f5a85af3a941f582d70b7216dc34b869f0dea1c1c37e864d0cc6348c93a86b50d7236646c88d61267a14d4377431382ea01e418a860905060c4c04286ff0dfa182406c844d07360e44015828304ee082c97f804f0e161c2438080bd1de21d543ab885110821f7c3e18f6906a20d347708e4704ca2d649458f33053a3cda945c2d500b616bc0f54f33809e0f5414e83e51e651826304870100c62b22304c27700b6082c37e86ff010a4bfc05a804f0e161c2438080bd0eaa1d5c42888410fbe)))) (q (q (ReplayFast.packedGroup 6 0x1c0404b81310126037407280df01ce3a747498de9050a0d9c03f8ead06f6125470b40939d4a06440988093026a389409c8e9c842700141e941358426024c0c8809700f2013c353869f0e0209ac75b85cf091e37b43da87df10a21d5405e81351d263a342dd81f715850f1e37e940c84d70644098933b05263a72109c093032204c41098e25267a3ada109c3eb0902024c37f8097016a06442b88573026201e4027812d1d6e1ed41098135017a364c22142138d3e1a9c2e792f4825b0fac240804f267609ac149828d1e223bb4797818f03ee04b41e98391072e3d6c7b6412d8dfa1f8440c878127520762049c6ff012e02d40c88571026201e4027869f0e021aa40498fbb050604b46cd8eb70e661d7c13c8a1d017a0f1c7b682131f450f1e30583c6943b04a4380937d1d3a270e179836a878f0e5c141805b016a013c38387530eaa218c42887e90fbe10b41e983db089e0f741f285af03d20054011802b1f0603d42c48f810a4a0f1a3afd3cf0dfe15c434f87010d523c6c78882138afe0dac1798508825b024c05a81911f763aa40278191012e1bfc05a85710ae6024c14183eb26763adc24084a100f21c1c37e8701072e0f4c3ed87df10c221443fd87550956114c212812d017a04d463d852b0b1104b69e786fd04f237d44e180ed1f05024e09880b50426024c7548e9d050a1d7a049c1910d2e3adc2478079016a084c75f804f012e37b43ef88510eaa02f409681350fb621843a381290e161bf4380841f1d4238340438031012610940b48a1c9bdb123c37f80b50ae2013c6f68391072e3d6c9bb854307b13d6e37f86fd089b02142264ebf8e0209ac13c827d26a60d9c7728efd06f6020c07a8e17a5fa036a6f6c48f0dfe02d42b8804f07a60f6c1f785bb1bd9084e0c886971d6e3bac0278191012e1bfc05a85710ae604c434b8eb707d6385c221848f0d3e1a9c2e7807904264c5a221c48f0dfe1bf43a8875510c221443fd87df09560f4c1ec844f0722110c9bb4e1787d604c40c886971d6e123c37f8097016a15c42b98079009e0e5c1e987db0fbe218442887fb0eaa12ac212928d042704d405e826b04fa385a0c8c097093a3adc0c88761042619ac79b4213816a036438081311d7e06460988097093a3adc24a86a70d3e06447b882131e7e04e477e85cf0b7607dc5904213816a03643808131012e12540c88f7106ce0dec7ad41918262025c24e8eb70426064499ec139265319ac7974191812e127424a82131d6e064413c83eb093211f403c804f0dfa1c047aa860b1b2602f409a8cb09eab013c79d8ef926ee07dc9aa4d938eaa21443ef834f87d6013c6c942138262025c24c834f04263db499e8f5484274d0c1a78097093a3adc0c8827907d611f406380d901a601e402783970c16084c0f48189042a4ca43c742138b5e51543ee82ab10c608c43c68212a687025c24c8ea908fa01e404b849d1d6e064413c804f026a4cae05e875510a21f7c1f58d93872e0f4a1a7c131012e064424c80d9016a1c046c9834f1eda0d9c1bd8f54869f025c24e869f0d4e173c0988eb701b202d437e87010c1632ac2dd834e9b2704c404b849d1d6e064413c849908fa036403c80b5009e1c0409a80bd0eaa21443ef877f1c2e063c2dd945503be364c7b64191812e1274098819126564f3c09c8f10a657025c24e849503223adc24c847d0d4e1a7c2e7819505ae04d497ad3170b7619ac77442d78f6a0b5ca3047b584e609f47744195a6c23c2a0c8c13103224f3ca1b8f108323025c24e8eb709321254353869f0b9e06440ca8e0d0e12021c22984770e02321a0c8c13108fa036403c80b50e0204d409992f50f6a06442db8f1106ce0dec7874191812e127475b849908fa37d40c88df0a5eb025c24e8eb7093211f478c8ef9032309f40c847b580620e5c22980930e9621443ef87b4826304c4752528b85b23e9e3058c288ec312547c841318262037c0738de900fe03947498e0d062a037405a87611f063a847238eac9f07016c14180da8ec3025c24c87609d431a9c34f86fd0e021a5c2e78ea91d6e3a3430586089c1b3a3c2db8de8969f38342db8f1a8ec304c407380df01ca025c24a87c71f463cfc70685b7285a3c6a098c1311d49064e37e84851d423e7a098c131012e064c24c87610dfa123c2408eb71d421c8e04286ff0dfa1264226839b072200a400f80b50ae2112418a820b06821c2c38387090e021a5c3918e470afe12cc132838b1d261dec5a7829d18c11dee1f783e51f051c8e13b8079016a013c77e8f3f1f02063c0fb803707ca01a439e88610e461dec006930301f60b5408d8e6282631bfc04b80b5032612642b88573010a1bf4226839b07221124227876104ee05cc03c804f017a1d443aa886110a21d1c3fd87df1f4e3dec01b81311dea3eec79b928b270208d404a528b87ee12aa7ddc0850dfe1bf4226839b003e112438482830e56036c076847a8263064c04286ff0dfa025c24c844d073602d42b88449089e0e443b0827700f205cc02780bd0ea221843fd875510a21f7c7d38f7b006e1d4c43187270e8e15cc0c7853d001a397409884fd27323e541fe84aa9f4f013c3da83d307de0f947c1857f1f01064e0c983991d493e2e34b87328733121c75441938ec2064c1cc942d1f190e660c98097052a3e7c1cc8e258dfa3a826cdc2832675) (q (ReplayFast.packedGroup 6 0x3adc9da8423092a126478d8fa304f215823a7c009000a02d4141870106d60bcc09893cf012601e40278e631ca21cac13c8e5f0ac302f4218874f0ea5150e34f86a918e90026098800505064f3c0498079016a013c37f87c726763ddc05e87530eaa218c42887e90fbe366c2b0800906a215c47dd8ed50a860e5c2188efe8ac301e40278005279e0a0c3e3933b1eee15823e3c131000a4f3c03c804f143a396c7bb80bd0f8e3dc424a8f728f8f1d4c43187e90262396c00293cf012601e478e8351092a12643e384311f45396e24e84971f6128760988005279e024c50e8f771da1366e7888f711d6e1cac2188f6c943b1bfc38084971ee250c478d4131800a0a0c05a81310f8705cc50e41318262508400241318f8604c47b540098eaa21443ef875310c61fa43b48005279e024c03c80b5009e0d447dd83d31daa0024a1c4351812601e47df8f1f06a210c47d447c38f86001414193cf00b6024c03c804f0dfe1bf46cd8f77017a1d4c43187e902623c4475b84311eda02147b34131800a4f3c04986ff0e0204c464e4d9b8f86366c00247c3800a50843e14431872e10c2211c4231e3d31d624e850c932b05cc7b547c38f863dac00293cf0f86024c37f870118e91f0e4ca8005012601e402783eb0f8605cc0b88ac31d6e396c24c8f6d072e3a843f588510fbe3a623e1c005279e26547bb809300f2013c05e8ed10ea6218c3f487c31ee63adc24c8f6d072e3a823e1c005279e26547bb8079009e02f43ab88410f861d5442887df0ea6218c3c687691da2031c141805b01263c7418a813d0012001ca2d820f0b5e08c4a124f1da79e3c7c24c8ed58eaa21443ef93cf1f0a3c6274cce991e993b4603c804f0ac302f43ab8841102e158274cc28300b60bb40f685af07b1265600293cf01261bfc380849d1586265463dcf6b18eb50c478a4ac382e605d47b94995893600149e78079009e265405e8e9d04ee3a3a4cac00505061bf43fdce890ef71d5442887df012e516a002c0050ec302d4142870106ce0dec74c444982ea3ac20c8c275260500160c88093000a1a5c7b58eb71daa3bb2002c00503223dc477680930dfe1a9c34f84971ed6173c1a7cee11d6d06460028093032211f41a786971d4a1bfc23e80b50ae2024c09486fd0e02123c3998fb7010a112439592850afe12cc140877b27c631d21a7c34f25fe3efc2478ed0869f11f434b4191832200141a7817300f2013c34b9353017a1d5442887df04d637b4752426b8dfe02d42b8804f1f6e3e7c2bf8f1d04d50d3e04986ff0d4e1a7c24a849d0f8e1d845618efc8323001404980b50dfe1c040c8834f1dfa03d464e89951332036c18a93de869f05cc03c804f03221a5c9a9834f017915860498560869f024c37f86a70d3e173c7688ee1069d06460c8935318f605cc03c804f017a1d5c420881701261a9c34f85cf1b26024c37f87fb1dc316ec6b747fb82e601e402780bd069f024c37f870128623b820c8c0d902e6001403c804f0936125c7d18efd1f220e5c13d80bd0eaa21443ef83db0dfa3a22002c34f000a3bb40c880930ff61a5c75b8f6b1dab1bfc353869f158716ec2e78d6e8ff7024c03c849d09323dac75b8f6d0b760e5ca2a8ea10fc71f743a7c8630fd10016002834f88fa120424286971f3d00160c880050d2e4d4c1a7453d81060a0406d434f8dfe02d434b807902e6013c05e875510a21f7c14a875310c61fa43c687690ea221843fd873d0ae215cc37e8ef51f3e14f472e84fd1f2a0ff4255844f069e3e34217c08508910d3e04980790e9e114c2188e030b6e3c5214ac04f07d609aa002c173032201e4027849d09324d4c05e875510a21f7c0028ef5069e3be2002c07902e6013c05e875310c61fa43c6875110c21d1c24c80d9019a024c37e87011daa0fac14a8f8d0fc610bc215860b000a2b0a76ac07902e6013c05e875310c61fa43c687690ea2218439e849d0932024c76a8f8d0fc61d3c2154ed580f205cc02780bd0eaa21443ef875310c61da40498ed5062a3baea07813c9dab01e40b9804f017a1d5442887df1dc23ccc2dd824926be51540f98ed49da31bfc353869f0dfa3e7c2e793731add3afe07680da9c2f013c05e875110c21cf40348003261506460c88e171ed53a86218842b1e22114c2db8dfc9c2f064463d4d938ac23c0263dc0930dfe1c0477a8c9d062a3c541248ed103e62c3a561cf150b6e08ac701823101291f8e13d80c7019a01e4227845108a63dec70185b700963c54a0380ae8e9f05cc03c804f000a50640348f1503e60924768419180f2013c24083eb03221a5c9a987e31ee605d43a747e383221a5c9a983eb090201e402781730e9f02f43aa88510fbe09aa1c8cee50b6e37c2135c3d307b20e441cb8f5b26ee3eba0c8c3eb090201e402781911ee63bb40ba826b1d6e4d4c2dd941484d70364240809300f2013c37e849b1eda0e5c13584439d125152135c7dd0fbe218c42887e90eaa10ac05e845304ea37f42db8f108323120403c804f02e606449a980bd0eaa21443ef875310c61da40b983eb0902024c03c804f07a60f64004813d062a3bac7704191893605cc06c80cd07d6120403c804f0dfa1c0409a80bd04ee09ec7548ee5072e16dc11583d31be208c43f184530e9e519a09ac04f0eaa21443ef809707a504c618a8e8e812f0e5c7544093816a) (ReplayFast.packedGroup 6 0x24c0008007012e1a7c35385cf026a01e40279353017a1d4c43187e900121bf438080cd01b2125424980bb045e065411540bb9e4a0d442dd9412812f1a7c35385cf0dfe3bf47708fb6800f000409a800500f21bf404b813104264fec16b800701763bb2003c079009e02f43a988630f1a1da400081310012001404986ff0e020c54498813d0276001c0ac820f046208d411982710dfa365216bc001026a01e4002821327f6025c09886fd01763bf2109c001026a025c09893fd1e2904d60b98e9c812f025c09a800527f600240498079009e1bfc38080bd0ea6218c3b4878d04263bb418a8931027a04ec0038159041e08c411a823304e337c49b88eba84271d54428877f092e013c37e81f7275504d6004800101261bfc3808efd04263dc204bc009012601e402786ff0dfa09c424b9403078e3c440b980bd026a1d4c1ee83e510c63c4c3f49285012e197475480c5052b10ac22784be84e3002400086fd0e023bf478d8f7104f6020c146822f045605cc0cac18904620a52004c001000a024c79f8009032a3cdc09c8ee91e921c2c37f86a70d3e1c2437e87010b76173c6b68c97161207cc138820b0c16083479d8b891c8e0992138cf0b05163b120cac009000200147648f3e8013001479b80050326024c00493cf05ad064e00080051e7e125c04986ff0e024ff40ca4001800a000423e8481090a3e7c0c9938d1e6e1214240847f1f3e024c37f87011dea3dac7c681f728761584747421383ee1582096c1f727150006109812d000209c214ac079009e02f43aa88510efe024c0fb879f03ae0b549f842718cd63e7a109c00500023cda096c001016a1c04096829306d6084c1738f528427001479b938d016a1c04149836b05aa01e4027849d1dea3e5c0fb826f02ea4e6c05e93411e2904b600080930dfe1c0409693cf18f504b60008995000204b4109800500f21bf41388eed27fa09bc05d8f1084e301e40278001025a09c405e875310c61da4109800501261bf432b8295062a04f400386051de90a56000812d04261bf432b85af00f2013c05e875510a21dfc0028d988427001403c804f0dfa036424e8ac31dea3dac13d81f7017a1d54428877f1d123bd402793511b3104b60028f368177063c6ca4001800a024c37f86a70d3e000405d81391d6e173c3358ee11dd102ee00080bb279e024c00282da8177001400080bb00f2013c9a9812d017a05cc9948eb6825b1d5442887df0529002634f86a70b9e1bfc7748ee11e91000605d86fd2882001405d8e25000205cc096400187d6001403c804f00124fec05e87510ea61d54430886310a21cf43b4878d0fbe108c00083151dda07dc1098068884701e4027800527f602f43aa88510fbe1d4c43187690416024c9e88eea8013001400484231bf209bc7764423801202ec1f58079009e1bf405e813528760a34a00877a826b01e437e8ee503ee4ea470b4009800a3cbc785943b001102ee049800501764f3c09a813905b70b5c3358eb68003024c03c804f027a000400380690536083a16bc6ff0e0206569e88c9c826b02ec06c80b50e02127409a8ac3138639d209ac49d0176036405a869f0e021aa416d849b000a01e4027819527f602f41f58134832b126c05d93cf07d6108a05dc3eb0942001404986ff0d4e1a7c37e80bb0b9e0b5c0ca817302ea3adc3358f2f1dd23d0c22185bb093235b43058f54888703640278ee91d8a1d7c2dd81f30e49065600280bb05ae036403c80b5009e1c0405e81950eaa21443bf844306d63adc16a93972715110e00280bb05ae06541f5800505ae024c221854328663bb22a1c07903ee385c2dd8eb6888750cc79742d78f6a3ada0cac7090e16001437e80d9019a1c0425080bb032a08ac117819904d200ac03c804f017a1d443aa886110a21cf43ef84430a86127c16b8ef11f5d150e37f86fd089611ac3358664832b065479244439dd23b147a4818b1ed102ee06c83eb000a02d402786fd0e02127422180bb02ea2b0c7808f4306ce0dac0fb836d05aa150ca218f1e8a87036406686fd0e0208bc115818904624cd2221c0050886082c2a1939f04ea3ba22a1c443016a0364380854306d60b541b3849b00f2013c05e875510a21dfc3a7945f1df11d3e03c804f2655110e38080d90a86126c06683eb000a01e402786fd0e9e08bc0cc87c30f8e09bc77c8ebb006a07f4034873d10c21f6c22147c781b200140278ee91e763b141cb803503e601a439e88610fb60f4a3e1c6fd01b2033438083eb016a0d9c1b6874f045608c424d804f017a1d5442887df0efe1d7c9ce879f0b5e07dca2a8ef88ebf02d406c870106d60b540668ee91d8a07cc9a6474f8dfa3c2c772826f03ee3a2470b4561862a2af22a1c49b01b203341f5800500f2013c37e87010ac2150c117819900123bb47978ecb04de07dc01a8c8480130fac0028079009e37e40044561893603640028079009e1bf49fd87fb0179150e24d8423800a01e40278f0b1e2209c4004c1350179001605a800500123a94211847d0506121c2a1872b1f15150e7dd8fa2884711f4240847f1f763e32004c005050602d43e180091d4904c624b8f90801304c40028283279e01e405a870100120d041b582d505e6150c34b8eb70e9e03ec9da84230ebe09e479545438012001405a82830e020dac1798131279e024c03c804f0a86))) (q (ReplayFast.packedGroup 6 0x4ec6f4823501c22d54107842726f5064e385870904ca3a3c18a8e931caa04ee37f870116a208d46f4406d87ba01b2074c04300ae4c72049cead08fe02f40748e92800f39ac74e80070126035c34b8faf26ee1a7c35385cf0e161bfca318d6f062a04cc78c8a6b0b6e05a2049c193000e035c34b869f0d4e173c38586ab02760c0412480930b6e05a40ca8e8d05b2392a0cac001032a09c477a8db50b62084c7824271832a025c10985b2832b1bfc3808c27188e04cc5054097800236b2049c69f0d4e173c37e8701032a024c10980971dea3b9478283150c16198a124c69f0d4e173c000870b0dfe1c046f18f071cd23e7c10982d91f8616d46138c4727c604cc2db81691415064e754800701ae1a5c34f86a70b9e1aac09d83010326021c2db8eb70126025ca168390812f0b6404b83151ca1024e37e870101260c547d34195800236e418a827083271a7c35385cf1d6e3a34384847706a20b5c124413b800e035c34b80d501921bf43808185062e064c189813b1e3d001e0038001032a36a2189c34f045d001e00380011b8a065607881950e021bf40418281062608ba1a8c70908ee0b647318de51cba114c2dd8d4084931bfc37e8249188d0b5e2dd8f911c06114c61c424998b2109461b400780f205cc003873326ae1c040ca86fd01060a04117801d045608c42db824906a20e641a782d6873303d424a80da86a3001c38081950dfa020c140822f062e0d3e0788312862f1a7c35385cf00021bfc6da8de31b9a376c77040078e02065437e8083050208bc0008317018e001c1898da8800f065418b80c70e021bf40418281045e000400383131b890c5e37e82810cb9001e03c800700121bf40ca808305021c041158231045e16dc124820b26ae1a5c72c80c706260b5e00082d71ba10c4e00e82db802a01aa16bc0011b6a37546d88d9f04f600ec22980e326ce0252003c2d71cf21cbc00342d78e5e2b0a14ac53f28560b6478040978dfa1c0416c8e5d1cd2025c304427180021bf43808db51b4e4a2c6f140938d4e1a7c78a85cf0126316a0cac1951cd5064e18a86fd0e02506c0c98fbe832b3aa40ca8e8f1d3a09aea168eb68427104c2fe41959cd61a5c747849d1d3a3aa475881938a7e50ca09dc6a70d3e3c542e78093282504e6021931c826314fc7b0412d850e0ab205dd3c3265e0dec17e4097812e39a2000d345000239aa05ad3fb27ee3c2a04bc60b1ca1024e79285bb1dc90196996873c8013125c34b400782ee05ec73292911d050016027807d0e625152000c00101ca3a4c3b0800101ca3a4c04b80b50126000407280df01ce001c00486ff0dfa02ec141872b000a3adc7b6860b161601e40498001016e025c00380051d6e039c05a80bb05063dac07280df00121cac7b684310fd621443ef8397009e01941e940bb812e024c00080e501be039c0038009000a37f475b8e471eda182c7768eb70dfe1a9c34f86fd0b9e3dac2dd8d6c8173212c3e987d106e9001638086ff0126001404bc00101ca3a4c00080df1c19002637f87011e7e3dc4a188b4e800f001c24b86970002039405a87010dfe024c0738009000a3cba003c00101ce037c07280930dfe1c0479f8f71169e001618a8abd00c600060498005000e000405c8eb7027204b404b938681730004003847d271900060038131000e000414886fd01710006752813b032602ec74e8007091a121c000800501260c540ca872307310656105870b0dfe1c243808fa91c8e0994708823516a104ee05d80011ee23e44003847d1c4a0004243848d1f461c8c7d84135a7e2501205dc007017604c69f68eb6825b4d2c7a440bb800e3a3c23e93fc80133cfc785828d2879001e00280930012001c05d812d0dfe2c3a05dc6fd000e0a4c00080b50e020dac00480bb04da04c40a982d500f23bf41798e6301f605c47954131801202ec13680b5000e1c04149836b05aa000403c804f0dfa07dc981878110321d6405e81751cb6197205dc0090002001c1498ec9016a1c041b582d506ce0db402786fd1e36020c4df9309045e3bf4118818903ee09bc99a4007812604eca1a813b0262000409a8079009e00240028007279e4fdc05e875310c61fa43a888610e8e024c37f86fd01763dc475b84311eda02147238493062e37f205dc0bb0277001c9e78f0f000e4f3c7888135001200149fb80930e161c1c09d93f10716501209dd3cf00f20b5417693928263000409a8079009e00240028007279e4fdc05e875310c61da437e8291026204ec7b884970cc216bc2e18f6b282e3dd209dc2910002024c03c8315027a03e4a248e3a82630a449e786fd1e36125c33085af0b863c54a0b8f228177024ca194007800e3bd40048093012f1bfc0fb8b0e800f04d403c804f000e4d4c05e875510a21dfc004809701760c547768eb703ee16ec9a840bb81261bfc3808c9c812f1a7c00386a70b9e024c37f8097069e3bb204bc0930002001c04b813500f2013c9a980bd0eae210440b875510a21f7c05d8f071dca04c46f68d92826303642498313072e3be205dc093000a000400380970d3e1a9c2e7813526a602d405d8131287a031434f86a70b9e024c37f8ee101260014000809700f2013c05e875510a21f7c3a988630fd21d44430873d00121bfc13586651f7e4a14a298faf1f860e5c202829482631bfc7708f248177) (q (ReplayFast.packedGroup 6 0x1d063a080688fb71c143c68370873b0e7c1ce86b28faf0a4c1b442ff82b60bfa3e9c74f0ef615da3e8c76b0e9d1f1e369830085ff03e403642f785ee1a9417f411581f604521c2c26d0709133626692c0800b121c002472580aa1c92036c27700d91f1603d93c68f871af495647bf8e024ae23dac0f126211ec603b94668f4309d49b64069809e01a2308c6f70c21183e37b860e8c1b1bdc30645478df2151a2d4c6b70b5116ae35b85aa83af014c0eb409580ee0252108c07b042104f603c813c87af01541eb43d580aa0f52048c077012110b603e842c87a701541e943db80aa0f6a1ecc05507b1076e02981da83bf014c0ef41d980a607620eec05303b904560288114885701f4215479f894e495a168c6bb05a10b3e35d82ce85a71aec16944eb8d7213aa277c6b909dd13b635c84ec89d31ae427442cd8d760b3210ac07b04291b6635a86d886331bec18c45498df215222a2c6f90a890c7637d831c86371bec18d46dd8d6a1b72273c6b909cd16b635b85ac8b4b1adc2d245a78d6e169a09bc6bd026d1e7642c88288e6721a4399476f90d21dba394c8510e511dde42887768f3321843f3478d8fa61f423c5c7d30f7d1e263e987b08f031f4c3ce477f8fa61e223bac7d30ee91d9e3e987668ef7208440f47799042204a3b9c821100d1dae41087f68ed320843b94761909220ea3afc84910651d6e42487f48eb32124415472b90e61caa3abc87310691d5643988308ea720643bc472790c61c9a3a8c8630fad1c1643887048e9f21bc382473390ce1c12397c86d0e091cb643587048d27213c349472b909a1a4a006c72d00191ca6394800c8e4f1c9c006419180a60642391c6bb274d1bce36592e88de3020c96546ef81064b0a376c08325891bae35e86f28d571af494b4445810a1112057c07f015d079e02d81e6888f0214223444b810a112a312c6fd0c4907be02d81ee83d7016c0f541e980b607a20f6c05b03d908be041822e844f020c1134229810608a2115c083045519960419272845b020c116432d8e020cb2331c6bd0dd513ce35f84f28aab1bfc2aa46298dfa18a22abc6ff0aad156637f85588aa71bfc2a9411b80b2046a039c05700e502b603f80ac815701fc05540b180fe02c227bc6bf09ed13c635f84f089eb1afc27a46278dfa189a315c6fd0c55188e37e862280df015c03746618d7a1bb2304c6bd0de1181635e86ee86671c04199432f8e020cba195c701065516de040926282a302040a8414f8102053a0aac08102a9156e37f855a8013107c004426b810609aa2dac05b24b116ce0008de28b6300046ec4561800237522a1c0011ba111fe0008dcc889300046e44443800236f2218c0011b71109e0008db4884700046d343d1800236921e3c0011b3d0e460008da8871b00046ef43858f16084205ec48d017a4c2c3a8875310c2218c39e872700d20f4400643518b3200b218bc7210e310b6e3d6813b90921e6209cc64704c104de297929a826b423c0ad90d080db01ec0b9831500da04da098c7a10f1902ee1829196816b01e409e806d80da0852049c57109b21562036d3bb0ed501ae1c687110709002600386ab0d3e002494880ba80131c2c03685b702d2002409c8e6a8013001c00482850e020dac06b86fd0cba502475b86ff00d604ea036c009012601ac37f86fd18922c2c03694091ada074c746406b9cd6001c1428701001201aa036c007050a1c04036836a812700240039379050a1c041b580d70dfa3c3c30593ea80d70dac0c3937902610026003806b25fa024c078800901060b6c1354009812601ac05a8009026904e637f86fd1ae64a3437e813314dd04d638581690dfa31b205ac00725fa04e2004c0090e5e3adc3058e8e801339ac003828500121c2c0b486ff016a14fc9878890816b033437e865d026900260038449012603c434f86ab00d60bf40c192fd050a01f406d847d1d1a3ac47478de900a609d429f860b1d6e002418b8ead1d4a02f422983970eb610ac3e287ee8127064c035c0070e020a141bd933f06cd001e0038097016a015c385806b263a030c049431384ce0a5607682ac826b04d478f427180520f32135c6fd0e024ef20c9c0011b8502d6040870b0dfe1c049dc409382da4c92036c0d70d2d001e7358e9d1d52001c036826b285101b600386fd0522054c003829104e2025c0b993cf016a1fb437e8e25018e12740c98e8f052a3a4c02180930ea61d5443188510ed21e343ef94190cb20a5402d85af0b8601b418983d51f2219cc7cd43179d5a038c6f44313890e11fc7c84271800e09c404b42d7a6f6085214ac0551d4909c6385824901e20a0c9e7805b0e120aac98882668493011495b40079cd6001c74e421380ae0114037413b8c9a35ba09ac60b1f7d001e7548007026a3a4c0ca8df902e601e47468eb727da37a402980e1017a1d5442887df269e3a9209acea9000e1bf409d828d256a1c2438586fd01060a34380822b045e06641348189004e007409a849d01b603ac04b41359d26025c07580db092e4d5c746807902e637e4049875510a21dfc383870b07161aac34f8213060204d429f82951db607c40eb421380f205cc6fc80930eaa21443bf86fd1d12077c16a811a841f035c9ec413b9d523a340038df90276065607480968277014c0b980790e161c2437e870104ca3a3c18a818f1d26) (ReplayFast.packedGroup 6 0x1cdc33a48178df6020c040831d1cde205a423c8470e5d3d4e3978f4d8eb216927a4c08301024512435c48710d53d0e0088023038519e639787370cf13cfe09989909e771bec39948e3810a237c0ba88e291d318bc31d88e89e6f18e43a74f058f123c12799c08122a13cbe04091469e5718fc48f4f25898611da791c2b525413c7604280811e3713642ac42df8d8a0ae41a182de9e2b0084064811a8e731ce42744f138d9618126d4cda90e593c4670184e69e1f1be43994f0b8d6a1b5c42a8f07904e1ccc34385a69e0b217c36c4f0182b6424a77fc289033e07a277ec2831de12b7e57d8ae9075a2b7a77cc1a5034e1aca77ac6b3034e4ac2778c19703d13bb624583970b760f6a775c28105553ba631b8e5e9dcb0ebc9524ee18992151276dc5e30b5a3b5693786d89da301642854ecb8b1e16aa764ce9d01b602049584ec588a611448364ebb8ca24982758c29d25053ab633b8ea98e6e216a752c71b0d9614b41828604905712041f5882b07b102469e480909d431dec3a74e9d81060a2c06d4e998c861892749c28506d13a3e02681c29d1b063411b93c09d13165436886b29d07031c062865c9cf70a9419d864701420992098c26d054204c49e04e7984da06341198210855f03b405742a9855e03141544e75a59e1f2a735c353057e0caa734c0a902d939967328a9d0bce305a732c5f10bc62a6a731c28506d521661c788590b11397e2c685a69cbb1c7438c4e5b8ede206a72cc63710c9395614583689c97134c2784e3b81de1302712c5fd0cc50f3e168868f0b550f161e28017079d385e39787370cf9384607780ae9c1b0acc3c482cc9c071dcc3a74dfd8e3637e62b185849be3134c2794ded8c62309a6f4c68f0b49379640088270b4a1a342734de389a214942794ddf89a613d26edc07700f6364a6ecc639169d37560a3816a9ba31b4c2864dcd8da60bea6e4c72f0ec218426e2c4d109e5370e21d81748f731ee496793ac9b7b08741984db98876154a6dac7690e9d36c60a385549b5b01e403e8a1d0992203c6d4c80309d1369e42b84e90d064b5a6d2c4a70c72117a6cfc1471b3713642aa4d99866e1c626caca4f06e1364e14e82429adf04440b04d6d8ff21e041224d418ec21cba642c21d0c4931ee382867f25ad31d643282b5270a0c72636c6510dad316610e832a98931d6c4084c47856a0c725a7c07d00ee2d3a613c07d00f62af25c4c65125ad2d3e253845e958701e403b815e957b163c3084a1d899215224e1c28b064e4d224dfc71708e521ce02580ac90db080c435c39707e2219e1ea882b80ca01a23aec75d0e8d1f9e01b80e504060fec03447df8b26188a3dac04301591e462b684d90aa51dde0be80fd029d12163238478890715342db447d8b26197210ac285055506e60be811a82eb13642b18552826b09d40c787e681f3038c01e8459012903760a79323020a154a02fc05f230502ee15580d9097d017e05d917b02ea037409a806300be037c847919704ea063c029914d10e6434407c91a1038e21b400980ff06624ac419c80aa81f303e403d831500da08540ac810b0f1e387c3bb872922e206e411880ab009620ac8d64135a29a05d48bd80bb031e40248cb805701ba1ed409a886713850d46208807282eb05d48a6434d81860aaa16bc03500d105d605d917b05ae05d217fc59b06a10b5e13a818f10e6465c1a68483137e063c02982d701aa265216bc86b23420b5c23e80f510e60164868812305fe46f484784fd00fe46fc06d8491050e4702241c053031e09d41a6919710e61f7c439886b23420b5c24281852376120c8df448588fa21cc02c90d105fe46ec847848500fe03b48e0828701b50d368cb837b06da21ac8d08315042a1e449f7834c90e744bc08e90d08fd316743594175a01202ec8bd914d049209d40c7817501d204d43f44175849203c402b87b5026a21cc50e828506f60a9c11881748fd342ac3f491ea943b42bc3f491f290e701b443980f90fd241ba16bc07b04ee0c5416b438584b20e124e1d0d101f201b48d049bf850a060c1748368906b20d40ed499581ea0ab21c0c3810e3121ce84c82ff21cd21c60c2811a90df190c314486d83060a141bd82e906c121a61b38369067221a2435c173234121a615f92b090cf0dec431c285055921861ab80da90b30a140c383989077061c41d48518cbe1974427c5930c51213629384d125d5212e1c983d290930e741e54841893a02f241dc293253120d69ac83d89067164c2e540bb8176462a3f4c2370fd10c6615a83189063103403840bba29a02ec8c1425d8dd2180212dc25d04b61c621bec37d0e31205e9c28864902707143c9c02b07911d36321881284c71d4422783b4817b0a4c32f40bba2f6063c13680bb017a423c11a80e102eb08443c9874d04c502f60fb8816817702ec072917b031e09b403d90d100a603e4019811d024644bc8de84fd236646fc0ba80bc90570e4c8d9482981860daa410c0692632064205dd17b031e09b403d8817211e08d407080ba903f011494a481987260f521c2c471015d02ee10883850f1e0db49ca81d705aa02ea131d08f026a434401c809084bf098c38b825e902f03a48044813837a067431448078c6e1cca3fdc6430e311fde95185aa8feb03bc23780ae8fdf191413247e9807606343f3c0911cf608423efc2e90609))))) (q (q (q (ReplayFast.packedGroup 6 0x79c3b289b5124a231c440c1d3240121ee3228626902f1d942e8881710f61bcc44089b50bba231a43dc81710f622062f885d9118121ee40b887b0d96231a43dc5d10be617744da895110ef1c7409b4817902e1b2443a87d2902f205c43ac5e30be222fa40bc7650ba21bcc3e9c8c70bce26b23a6c6bb05b11c9e36486f38e3a198216cc72d016b4b3c16640898e661a24274405f80be022449e876512221b1478a82d906823e9c36286b511aa3e5c041808110aa214c3d987330df21a2c37b8f0d1cae39dc16e8275031e05c407d80b485b3017c3b2891111aa3c5406580bf004622b414d81e7055644ec8fc82d9242507062ae857a8113017c48887650e3a0aec04486cb0cc21bcc49c893711aa032c05f8011004622b415581c1053606c40e991ca8de724cc46a80cd019602fc00880230bee22b449582ab098624dc0e0829b036212a48f240898e3a1d94046405f8eca017c38f808d0112272202fc08900be27221dec23d213d017e1de805e891306c42d643bd80fe02040b2405f8eca1c74379805f0e3a1bec3b28489112a3c4c214850f111a1ae443d83bd0fa612a444244898eca1c7406680bf1e3a10a47978133131225b44a5810d098612a4869405f9e3a1c743b2802500221224393805f11221bcc214896d12960f2c4c6810d075e433202fc2bb010a0204041805f0a7e3cba393c6030e4e3f0c1068f4911491c9e7c588de8c9f02140418627019a032c042808310a1122619e871d0eca032c06480bf06d60aac1c344298a5e3c4a15ec0850102155a15dc0cb0477008c0f3423985921aca0f7cea10af105e670188fc811b14b478940898eca3c5404288cf04723dd40f78883123a08ec45d89171e561ad437d813309921c14432877510161d5c50e85450112244c047815e811312240998f2b10ea01fc03a808301021504491820d085241dc8928817011202340bc868f057a0aec30787270c9e4f4a11dc8ef123604cc042807f0022020c040915920f2083404782371246244c3a6915483df3c543b288cf1eea07bc43b823b0c7623bc48086b50df61c143c488b9275908ee35a80cb00fe020c011808102660ae437d915920f2449c11d87050f160c6c16c81e722ad21de44083bd0d6a1bec3828789129e22620f7c8cf0eca3dd443b81ef041a18d415c807f0106205c84f815b21f907be46782390d6a1bec0f7899d0c7e1c143c4894f120507be4c286fb03de1b1435a88e90e66215428d92d6913b12cc2c441ef919e1d947ba88770a8207bc38b871f0eca032c064836b071107be0428083010218a4356855903dd1506042807f004a00443218fbe83df0ae437d807f010207bc4b2889d201107be36286b50196021403f808300460204314858b0b2607bc02f88d10c82023c396927520f21e742a0896d131a178c1d885a491a33ddc4ae92750992257a349c77309cd08fe3b986928473233c46888e3047e08e24a7c1b50e450ef631f8898847f15cc35a86fb12e6033405f808500fe18b43208f7708f20ef423b42399eea1d9447186c50d6a1bec03f8083111a144c44092d710aa1ea43998723047e08e484f48e39eea220a468c76511a2253c48b88ef11c6246a4a7c765119e234435a86fb129e18fc4b9c73310aa4a024b0c65f0c55253e36286b50df601fc040863b0e66215496b850f0a3a25cc4a788ef09a22634975813312c24026047907891a3233c35a86fb0a26234436292d710aa18ec39948d19e5604347bd48cf91a2233c3b288ef11be3dd47e1c87b11c704cc79748db90aa1ea49d648cf919e0ae435a88db0a36043c16787af0f121dcc42f84e9250213244714fbf88f211dc25983ca877b0ef42614fbb859e3ede3c4885f25ad3ec603f80831e86097a7d7c5a71f531d643d64fa79e7e22b27d1c2b302160b3a7cfc2b3059d3e6e36785089f2f18fc49b48b9917223bc085890092431b1436189209f2b1eac3914f9190a2189a43bc87711021b140d787230f12217c79f47658eca0c2a7c2c6b51f093e362c785a69f1722444c8820d1e93020c7a48f8b02b643127c5c07f010642127c2c6511e7d3e0629285889e7f17c436c489d9e7e22727bdc6b50a26369e3a7872d0ee6369a7bbc63f12c11d963b28f75867a3d9a7b0c6f90e093cce212860c9333179c2d34931821e0b3c7b488fd8a2a23c626484e88ecb3c543b2852909a21b2c28448ef810a02047b04765802202fc94a8f1511721d9448888ef122e0ad416787af0ee642cc79980850102131c2648559123522ee0ba891a917322e4086810b11f922e6440810f11191d963b280cb0046079c78a88b9017e004494a88ba8ecb0044065802303ce02fc94a8f150eca21dc45dd0c31fa242cc16c81f721960dec8634765802202fc94a8f15117623c445682b3059e1ebc3b2877313320214859817512621324799c4e902423f424ccc9330a2a049c86a80670a5e24aa45dc011017e4a5478a80811e3a26648598f330a5e22ec09990ba917722ec4a580671fa13cce799813313123dce28a90d49e6702047e781211e652666065802303ce02fc00892950a5a3c5406580c9010602041b589991ee642e24ccc0811eee0b647ba89989eef3f74090910e9eeb04cc85f4f73a16e0c548584f71884a18427b6c4e91ed70b3c7b4c78910113d9e03f808102d13d8626985589eab0ab412f4e6f8e5e) (ReplayFast.packedGroup 6 0xfc402c83dd04ba44d27f0c05900ae3fac2e6c5cd023a3f848b889a921260f7402b91b3200a0f8c30091aea367015c37491af07c6401280ec4c909cd3f867f085cd07ba047480e80d30182015c6f184c3201546be02b900ea35b206c2be50cb8c6e19d27f0d09322e226a41f58fe10dd20fac8658fe09d433a842be51a18a9e05428c5c69b0d2a14328b8c5cd023a45c28c1c0590a16034c0678df10ae145c62e6811f22e145f61ba857d22f71dec3e7517180ae40328acc6a30d620c02527ca4f0db9455e14e8374a2ab45541fb83fb2499455692083ff248945161fd8f78a127424c8a2514b8c6e1c128a2c057200d42e626884f4a133401480583df200d17362e69098a1630fa485c45cd8b9a42c48ca45cd8b9a0fec858914b2371431611e80948b9b173485891aaa17f216c36e50b187ca43342e6d0bf22aa433c4d483dd0b9a43141f8914521610e061c18380a163034c06090b0a18b015c06980c12189455686783eb13520fa402b8fe7229717348a2c6e92195075e0c581d6a27b1e241694ed18d621a9428645cd8b9a1574768513b8db24b84167512f8e3e1612746c2751d1944b631f81b5224f0b4c892cfa90b59446613a936a86c30d84827510f80ae443c221511183e23ffa887c0d300b6015c00f8f5b001300242a150fd828e0afc1964fb79f6e4eb2873d19907d64652868d1ab07d646ba865c3dd0c01254634282ce917b21543d48f9e8b9b433c84c85cd07ba432c4a883eb117a257487448bd80b643e40f988bca1970f7484c83e507de0fac6f190cb203a4462865cde32196407488a50cb8afe407488b50c589863f8a85fc3dd1bc6407284cc0571fa1173602b85730952173484c8fe2a1730f8c82950b78b1e18c42d3502d8d5a1a842844e579cae40b2855c54f0ae13cae3678f2a8b9b12a41ee80d3018242ac2e683f12163130c89050af8f520b4a3f1c7e307b5173625483dd01a6030485745c98b9a1a842e450af8986446a855c3dd0016180284fc3e5244942661ee8950a11b452c0ad908ca1270164896811d219d423e2c788e90db9421619282c8a0f310ec3114ff58c8e02a423d47e38fc610aa7e3c8551e1b1ea416648db91b61b72457cfd11f8e056c7fa48ab836a18fc2d64867a07a4102005cf0d00161ba44d4400b9e1a22ac2978529001641e47f0400b928e23cc84288ae8007002c0018866a10b043c4c2507987fe41b61f591b89fc3015c80783e9200d26d619c89b4891318fc2444fdf87d60fdc88849759fc20f7c7ef48b592ea22d281ec3eb07ee488a814c73d265a0f4a80ec01f001e0f2a804c6cd06061bca7e1c10f09dd3efe27386371c053e9e3d487c91f2f0a7c1ba4f9583e207cc81d4f8b9dd23dde7d482cc9e2b034c06780591e293d263658f2a9e5f016c8be4f2b80b21344284497592ea074c48a4f158a1213642b8447d8b9611f42e648ab91563c3676880d3019e01642b886cb1cef13642844e6b8e3a3c4a4d4c05912da015c801496da192047489548ab8a5e14a44a888ab2216016402b9045023a44f2455c6e912da26a445588ae9caf07c481e4de9867e39a24dac14702cd26ce3d482ce915722ac45a810f22360fc489049a9915e015c00f800f20b6419c1f190530a520f2a4b6c00f003a070c4b6499d81a20304156498d866a0e2a4c4c2031fa5261602d805721ae430c0fd8fd092e73da49d6496d80b6015c4b68973239e07ec80e497380b6015c0fa8201205125b602d805720ce481c0f991f692cb07dc0f991dc92bf07dc90b495d801e00740e1495181a60304261494f882a01ca4a5c61f0c42171a392c72503b124e60818166926f0e4c1f083d29267062c13e81d89257010c48d47eb808e4c1a3ecc7d90fd5249632985930b8d15362a6836492474b9c0f3492186721c6208ac1710229247e26d83a30d65077e13a81de923b10cc3c8491b81d601ba48bc4b70b0d244e19f816c92231cbc3b0860c92071d844084901866a39aa47cc8f90216043c52548f993fe04345fd488991f221f4087888891f3043408588f891d3215441385a491c71c0419a871891bf134446ac6d30d6522e631e88b889d71c7c95543cf875e0f3c275868d0d2216ac7d482ce879f201440487590f120f3a468c68f05a1233e1d788c78b1e1692462c6830d0a3db245dc4d90a1922e61d685e90b4922b62f188ad0eb2169c340868f0db24b8416848ad8f5a216c16886850db1229631b81b305a21eb43d787590ee6169c34684e8913318dc28885e5075e379244ac43b08f122463b5882c911b1b4c2814885a59e1e746f482ce8f3f1f443cf4883867e191c054826484e3004c138487b810a020c42748178d763e5202fc76500be205c365805e902f1c7437986050a5e17f202fc5fb102e017c19d8765010a01fc041888310f622143228629117e099413386270b1618dc14b81ab0c9619dc42285a6910b230406680cb118a196c326923e90f7248440b805f06761d9406680cb010a020c43d9211246a1b6442a8827110a196c4d9860b247d2216042807f0106191431489a904ce162c31b81ab0b4d21ee40b80cb0046079c02f833b0eca0334440887b0cb6221431b891e90f7032c01181e7110221ec91f488590f601fc0418645123e09941338297035619dc77488458f3a211243dc0850106192c326887b1245220e40b80cb0046)) (q (ReplayFast.packedGroup 6 0x131436e4de7988e4b643914ddb8afa19c41ba498b8c5e262a6e4c04d08f535b61df847a917b22f49304d419b2a498263ad2cf059d309e35a86b917fd3056347831c969f1bdc6e448f38b9a23ca4d5c5110a2634624cfc8550dad263e2778f6905a5251e2e68946919f1794467498b8952385a4bdc19f051208ba4b1c6f70c62258a4bbc4e912e31a44167496f8df631d24b1c58f1b91254e31b8d88929b194436e493b8d8a2ed249bc6370c5e3052456c5d31f1521b6243886c910318dc45645df8bbe2202415c0e7105500160738004907b18dc41e49358c624912470c4a12425237e3228936807700ec86248dd87e242c2467c631119d235e35f88de8f8b09dc3e248d382264ed20d0c1a12531230e0c090aa914f06048d047ed9bc6460a3d8c6311d95117e2e98ee8837303f40dc438581de0e12213c0df0f61108e03c807d1d0239f403d8e73279e39b4a1d8e850d4e1a7c22f43918dfe1c040aa80290dfa4c8c06b844d02fe001a07dc701003a1bf4068822f0036033c97687ed00b2015c211839101f611fc00f86ff01a611342a18487221e016c213826f02e2001c9bf938906d515360c0854c8ffb17043fe488b8a523d22046c71b0119120e0c084828de3187437846658512199241cc42f088e134c1cd84f4800716ec00147f98d1a15223f9c1470aad1f460a385550d624ac23cbc52709ed1e5603c807b188d151e24e828d01b5117e2dd85cf136d09164868795121a1e5c316807d00ee01ec322845f0df2151c46e898b0ff206d41d882450fa211822a3c90d0fe6117c4b786fb0c8a151c4538797089e1c5c387807d00ee01ec2a7899f1e2e381c41c80b112a603b4193838a8ff31914316807700f623744c5896b036a35b446947d18f021fe222fc90d0d7618b43e8890d114e1e5c387862d00fa01dc5a7846108be235c25088d30b12230c4c148398c5a1c3c486879700ee01f423088a7169e235c22f84a1094a234c3228589118620e4445897111b225ec0da810b1159234e03e80770c5a1e5c22f84a1114e2d3c46b870f1f01151e35d862d00f201dc4a285470f2a191446987050eea1e046ed815f10f1234e31687970a8e1e54322807d00ee25bc0c08483126a11841d389af076213d44c14795914e27022a3c8a70aba1e5c35d862d00f201f403b87950c8a2384469872f10ca1d6c4058b4f08c2151c46b83a70762263c4a68e4b12ed234e322807900ee01ec37c86fb131e24ec0a38e7104a6379a3cac8a713822514453855d0f2e1aec316807900fa01dc3ca8ddb12c6234c39788650eb6202c5a784610a8e235c1d383b111ba23642928e4a91a718b437c86fb12de23740a388d28f2b157435d862d00f201f43ca87810276202c382899b0a8e25bc4cb899f828e24fa4b7c07900fa01ec73f86191ce1254e3fc875b0f0225ba49ac7f90f0224d24a6c8a70f2e18b4292895312ed239e37c899691870ec44a647f3921a229c3cb862d11ce235c5a7875b0ff21e043f9879d118525be316899b12de191449d499b8d761bec397496f8d7618b439786fb11a5230e35d862d0e5e1a1c461893580ee01ec4768949135d234e03b807b126a252446948c3914e18b432288e1107a230a473c90d0e1e239c2c24949836a0912473c8a70f2e18b429288e7129225324a9c96f0a56254a4b7c50f00fa01dc4b7494d8a1e01f403b852b129a25be25283ab08be1fcc4018fc292c7238447249498a1e1e5c35d862d00fa01dc1d884610fe61d6c40184e70d121cba473c7970e1e18b403e807700f625dc32288d912e206d4122879b0ed6117c250858691c319144d548d78f2e18b403e807700f6267c32288e1133606d412287950f36202c3b58461074e0ec44b784f500f201f426384d30a92261a458c147239d229e31688a7184e26ba453c62d0dee1aec6a048398a6e14cc4a683b112911e5e4d7862d0f2e229c322864712c6309c2c788390f3a20f445847978c5a01ec03b81b5048a1e5c96787810d760b343458704914f18b446b864311ce309c2c788390f3a20f44534999857e0be241ec1b31331090e41e878104854ab62eb81b10c7e397a955c28303d94a6e4138784a5330b8c0f55297832e07aa946c6370b494a2e35785caa50319f475486dca4eb039400152738d620bf2931c39307ad1c9607780b08cb7126c146861f0cb5000e0018724a4b3127492bc1870ae1077e0c781dea48b0ec476552358c5e18e431b8d389e033c048a851e58bca479269fc6371dd2169c2c78d3ea44717942ed85ef1b09484e1f591549a3b347c3268d2295c734742ec85f115c5347657285dd1a3947ce07882aca3d7479468c85f115c147962f985ef16352b761d883af15b91536082854c9237010c209891a8f6b03ac3da51cf89a615528e0c6b3073a46fe2cb802ca37b0dac1b491bb866a4ac2377c19f0ddd46ce082855106c942ae24c90aaa35f03f40e351718c86166421c862293d345c48d789e5036627a28d7c1af036227fa8b8c9cb13ba06d44e646598d9e171a32bc65701b2196249bc21d04c11ff635086990d4e1ab4973828303d11d4602580aa89570fcc22c803d01c612041c989370fba4d6c3a887fd0766145425550938726120407c874b26b60f4a4a7c0f1129d3f8631e85a48b9b01647f085cd212645c41f79132a2e3016402b8fea9fc317344d490931fc2) (q (ReplayFast.packedGroup 6 0x531635b935ea9870ec480e94c1a5ea16b2a5fc2b3126151ae380946aa7cf1bdc9f347cd8e6e1f32a5ec0d7097952ee28c8be2a973035c26054b7853a0a6c56653b5a76a1c12a5ac499085d52ce14d8676a963136c35954af892610baa56c29b250119e614e8678a957202c2a254a9895233d2a53c04b02d539569588e550659529614e8676a93f0a74a4f54a3821e4a82a50c10f05a5527e14d8ad0a5a70da4969549d8dee3642044c57710362004044549b8932111aa4cc6f70e651d7e42d875f0b7923f608788fca7831b3c2e5478f85664a820c6c18d0e521e3c9e054978a364f5aa4ad44918a12ebe75d8baea9271bdca2452bda57a4b5aa2dc35328b5359e37c86f71acd513637b944c98f731ec3c482cd0d161a145c454918d160b32a47cd530a3a341aa46c5211aa5522e24e85cea9130acc36282dca8a70324a294f2580fe021405f80cd1e49521e0408019234d5216a38832aa90700740d4821f01b552060408023284951fe2038476a8fb1b143618c5aa8f7129c2548bdca8f3129ca3054778df21bdc6035475894e19d2a39c33902cd4c36195838b05024c324a6c6b51299469e196832f010651c28d1c08101060cba2bad1a70aea468aa38c2c5058e00b2950c6bb254151be37c86f71ae131ee42f8c7aa8db03bc261546b86561bc4359546990ca202c93454678736111aa31c5ef0db9518628f8ea0a8bf25c42a2545d8c5e18ec5c54b798c5e2de2a2dc6d3133151660d782cca8af04a4934543389a250caa29c0d5030e4b4aa28c1290a91513e35d9446a89b1be46b9544b835e4e62a24c6c526d94f8e37c93e2a88f1ccc3e48374a88b0e6c22554438d8a317263acc750cfe1a2c7dd4f0da4e221543478f0c9db706d42f1863b1db622aca1fc6851eed34e60da8d38a87b06cc169543b974618fc6c554398d761dc43ba92cf0e0a50de34582cea83706d4a0d5435836a06cc54054338a5213c2a18c1b5280150b60da81b3151150ae07680aaa853019c0935425a5620cb4145822898eb1ad463a54238d6a2e22a10c1b514fd31b635a8c6ca83f143c27b541d8d5e0caaa0dc72d0f3a5066a0685aaa82f06c454f54158bd6278a63ad36d0e5a1a1463a5413835e2c42a07c1b1153150361d384f4a8173ebc1695409857e501e1ae832aa80b134ca01c04d09e9500635d8d38a7ff1aec6ad93d5170d4ff635d87328e6b1cd436c53fb857e0cca9fcc6311daa231a9fbc63f0e654fd646386938d2620b29f9c1b5036629e29f8c3b10ffd4fbe95188c69ef704447bd44e78a220ebc27353ed83ce172a490c70112414fae02683caa7cf18d43a753e389923c429efc3b11bc94f660d89270a7af043c96550efa1b243bc2dd90e4989b144c62653d5836a4d7a9e9c1af15f54f461058abc9ed73dac277537da6fa20b29e7c2bf12020d4c36683030dde0be29e6c1b31515118637b8460a78f0d7c74e53c38d9a0c0c17c53018b1a1b0c980472b85661b1c39552df86824b7a9dfc1b314f94ef60d88a94a7773ea416953b98bd62c0a9dac78d277d4ece1fa90d6a75715443594f118d723c42706c7010672051c706498f82220b4c4c787af074e1da423d808702c54ea60d782d2a74f20243b38126a73f0b4c16786910d0a13b42d186d8a73b3ddc2d553738d864dca9cdc1b527330acc166496389ca1ec2230c3b10c661ae43a7872d12c61dac3ce8461046e24d23e8c3390fa144f689e8704a72f0cd472e5393a71a35ea9c8c1b505a538362aa869b0e3134e6706870497330cd415f835306592de65cc863f0c7a2de25cccb990c8234e29c6c51302224b2a9c5c04901594e267d482d0a6ff20b441787890ee64dfc1685387852e09829c0c51325972314965537f8d2213b29bec77309dd4dee0d582cca6f304a46cd53778926111a9bac08704d14dce2ea86d8a6e31ebc3c487730e0a1a24276536d8d762e22701ce0309dd4dae15f835f06554d9e195817f02a14d863b787c8a6bf1bdc2c7863126af4a8c2d35355814e0992488c6f70b1e18c448853538d9e1aca6ccc7011b314d469d682cf05663092614c2b318513e2e7c592d6a69f14842918d10a69b035c1b4534b878613d29a4c33b1cb94d1635a86b7182d4d0e2e68956a6830a04117533f804e00a411780d908994ba606a80d725d14cf6145933b82fe0d9a99ad17b06e94cbe0948c46a657144c95bc637256d4ca615982d0896b12d406d5325821e0b3a98ec6bd0e361c6298bd3cd25ad1b6e08786da957b18c455e5311827e05a2987c6cf0a054c2e36785cea60f14b436585029e471bec35d86371e454c0e37d92ff8d763c8a97ec4ed25eb1dcc41652eb826627fa974c22f00561132970c6ad0d42140a96cc17d01fa0542965d2d7258b21544bbc7a9100225da961c69109d14b062878f6ca5733f1c36e52b78bc6253295ac8550db92546399872d10aa4b3c4a886d8a533247c22652458b1a174c31b8f52a427380c27651a1906e443e4218674a18b1ba480150b18d9614bc28150ab8d92171a7e1c3a100521af438086cb0a1a247c15f811a9f1742bc42a4f81805a0b1c7a4c4dd0d651ffe2648a1d0ffe139a78bc6ad0a193ba626e81171ba13b2e6f288549d0b1ab408b81069d03045c26e81069cff39d41ba4e7da52a1062739c017038539c62f192709cdb0a941344e5d8d7a3972703c57d098b) (ReplayFast.packedGroup 6 0x22c645881789727175415f8b931d6226d45d1944d0c7e50c462e4eb19726307a5a3c5d5057e0ac45a38eb116992d1e31886f7168d22c62ea82bf11612e4e5c989629d6318c4a494d678a1e13ca5c9c521172522c631886f70d6e22c25c9c6f716112d1e35b94d292c72d1c0bc85d50d6202d44b18ba4968f02d461049638b1e18c437b86b7283517562ea8b97168e1754758896309a21efc6b394e528312d1e4b18eb10baa2d1c8df8d67172618fc7c6526f8dee51a28dfc5d5172e258c26886310dee506475850bfa87e169a7c6c4d128313dde36786b30b2b16548df49638baa35fc0bc8eb10baa258a77ac6310dee1adc0da872d259e1e749374ec98c621bdc35b8b8892c718c437b86b71aa62e5c39692cf0f3a258a5a3c6bf0672134c0a38ef50da62d1a586cb0d15312e2e5c58b4696ff146c5bf4ebb877613d2758c5d51821204e0268812975f18fca0c4b0d8b1e18c49c845d5961a14842ea86f9161a2c2635b92b691633aec5da45d5961a148445887bf1ae62c2499586bf1162539426887bf161a0ce42c78baf06a6240436993cd28d61bbc60385d10bd617242ea4c07a17e169a5d7cb0911621efca728b0d171e312c3628bae961322c4a7287bf161a2ccc6038521152e06c42f58eb08bab17545844baf836a178c7c648b186724cac26888b10da61afc77a8147289a2ebca2e9419171d2ebe19c84d10da61afc77a814718152e2e19c814709b2367c19694250ab215bc2b6835d003a00ac22392c91d912d1e19c81472956367a458cb0d26562ebc458945d1eee2e2c5a386c50a424db27bbc8b109a2506427a86870d161bdc1d3939c8f633ddc3d84bafa6562c345d788b1867222c25d7cb330a422eba586c0b502f251dc58654198d6e5062a3bc6f909a2508435b9477184150660da94190e5951de396942d28331e7496782cd0d1e5062586c179016a1adca3b87bf18122e346b881b5161a37142938d0d0bda4d7aa3bd47702f21afc05a833909a21b4c77a81471ae951de0bc80b5067251dca4188b19162051ca55c56f1ca9520e9e68c08a8ef02d4a1dc30f037e45b29ecc5271b891efe19c94810f7d4e462f593d8a65705e435a89b5289a4cac9c853b98bd62a2a9c8c6b5170e358460093b927a905e605a8d8d016a05e46c052e5a876203a3dfc14725621efca1286ef0672051c95881a700560cb41ab8d9f09b215b42ac948325ca111a0bcd391016a50844da86b7293a30840bc8d74a877200c47e539b98424e6c62f54218c7e18c45d05391816a358a4b1c6b70c7e06d49c8896318f5503e3578658975f18fc35b8baf036a31ea5d7d477175d500641e8a88a7ff1e643a350bf8eb242fa9e7c63f0d6e1ccc432935f10861d5c33b823329c53ac675886dca4df1ec4929c4e505a53e3636b8eb1a4de3e3266dcf6909d9313ea5587a6981f0ec41d78cf685b320bc3bf9252816b0b6405a8d7a85b302d435b93ff172618fc60781b519b64f3c62782b3136a359c16c4cdb936a02d49ff8cdb1726303c19c8d67036a18fc35b872f280204ec6278eb124a94ffe05a940f166a163c31886f70d6e4ffaa07c0b5284206d4a0754218d6e4d7c2f38b14a7ff1cbc3ac883d150134e6052816c88c31e7422f40b5816a362c05a84610e3a1af437b93ff136a306435d872d100635ac47e94eb1ab524d61599324816b26d4a2686b708c24f3ca1080b528762e8c69c8c5c816b1c7431889350c621adc39692cf100653a4a7682b3016a53be0da8b7ca9db23f462254e9971e35340da94a0a8431adc38e8c1f167e302c318893518022a7c28a81b127c64d7c1d785d1026e2faa9ffc62d12414f360d99420a2af04a40b348a58bce229270bcfa9107933c62fb813696fb4f3459f4461936a51348ab846119ce2de4a7649358d961adc29494330cc60e9c2e893ee88c3455c4da8cf129d21adc5bc944d08c22df45d184250f3e0e9c1d89433170d118635b8b79289a0a742308d45094e385c2f38b2488c31adca268b790e5e1d642c78461036a20f43d883a715ea24d4a1993fe88c31adca268bf5084a1e7c23083a728663002a74c9b522ae33c45bc94e899e32de435b944d19822d9c66a8cf1084a1e7c23083a72866332a8abc9b5289a53948ab8ce729db2e7460c944f853a513aa75c5291b89539e28a810f25871cb4950880325853ac610582bf06560d04758510f853e443a0bcc10f02f1535e2978608a21f179c33b4679883e0a7435b87050f02091c04392550e5e1d643d8860b074e443c33c53ff980235849ff85e71605455ea7386b729ca26d4a2694e922ae2cfc396880329ae2dc442688fd170d455e4da94e529ce1adca269156a9d31adca268b8f22af1ccc3e49156a9cf1adc5b38cf117b64f542f38adaa9cb18bca1d40b9853e12a405c54e38b1e183a77ac7011dea50929f7c6f727dd53863c0882e97171be437b8b8aa9bf0acca6ec1b529b73ddc7c640b9817219f23e6c7cd06dd5366422867ca21f128423a48999132443aa6bc4a928c139d61b88e75059d16f63d48762896b1644363864d03a616f2256c4ad0969535627692f5118d534e0da82d8a73b2e2c0da939c88bb109422e54d1875e4f8aa67c10f036a0f3aa66c10f0f1d532e6f287e508014f4621283b1203a1ffc40281290ec24f4495854c9894e385aa63c6b727a92d765ae81b1159d)))) (q (q (ReplayFast.packedGroup 6 0x34458647f580961fd2772c2e50d653b6e27f8e7189f21aca611ce71184512f624b84bc9d930b0c0164eb1861e064a752c1450ab139c60fe81f1204933be90e81f7240130c66778c31291d061692c8571030a1f1a6b8c2b52571357e05484769a431b4c35882f892df1aec4b74cef9a4a358c2888d809863145c2898d16984747e44b29034983b0b241ce4be7823237425ebc6cd05860be2430c86123f207ec81a40898d7202225c5c2b50566308a5bec6b301fe14225b7c6e924492cee15a851325712c3602c80cf06ce0bda4ddc09d02d1251e04e8912919f13842aa486183f2080c812484783a62e9a3dfc511248d1de614f88468cf30d5443044b78c8a1bf427543cf867e02741528264843f087c62180b50486143c10f871f0b12539425993bf079e1efca2684b70cf2145c6b0467996de30c4a188be6896f02d4287871f0b0a19e42c484b3095e12dc9df8f7506721de42f485171802251c458835513760ac4a6e8b868ef302d4287871f0b0a19e42c484af096e3dd419c8779119e26ee1c5832b050235c429e477989660d544ab88b0879f02d4121850f043e1c7c2c494e509664efc3df8779289a0f3c6af8ba1183a34842f28ee48ef302d4121850f043e1c7c2c285890cf2157425984af096e4efc19c83cf0ef2233e34e8f8d12411de605a87bf06724e6c6b181291aea13246928545101e1e7446743cf816a143c38f8b8a843f4c34a728243079e1de44dd8b830a1e087ca2686b716761cb49678a87021e50f24ddc2430ef226ec6b08c1f036a3b6c2728880937702d4121850f079e087ca2694e50da61de46b08b0d06720afca4086b70e020a745be89bb183a06d4397813b24aa091c105808726d64a625bed4e50486143c35b80b50e36198c2e88ec8961b143c35b8bd719de06d438d86630ba21cb495292cf24a51de6a7282430ef23ac428d858f0bc630040da8e710d0a536a3bcc58f079e5394121850f043e513435b80b50ef24db4369850f0e36198c2e886b716fa4d7a3bccea504860f3ca7286d30a1e087ca2682bf016a4b249958cf3043e513435b87050f1a1d3c3bc872f0eb2132415f80b506720a7446791bf16194b2628786b70e36198c2e893d517b63b26397873724ba12842c44ea59d92358a10fc2bf016a0ce40a3821f25924ac4a12832d095e00749e34b0d86de0d049c8832c843f0ce40a392b1284a4f3c10f8b0c879f4c347528243079e3ac628d8b86879f3a9412194e5079e3ac29e8c52317bd3ac628d8d60879f146c2f183ce96d7146c2918b6a9d4b53947528ba5293a1adc75853cf816a0ce4a2985829dcb06d4772539b865a50949cd92b0a24b449416653bf8e0202d435f83390e3e1c642c4846d09ed4ef628488710a054a66a039298a73b051c2ac529991624a629cdc01d1d39090e121930d9bc602d2969c0c501860da26b3cd6716f53bd62f28be89b63163c3064c43857e310a6b8c01d0451310e05a871f06720d4c986816c8487310c121944d1611310e3df80b492c71bdc6b046498762258a121c2431ae2508434e83390e02310c32487191b62358c6ba93e30762351a6d8c0b50e3e0afc3588339028e36c42ac85670aca0214223816925a6005c06280ae988702d43df946f28420afc34e86b706721c046218d7509924f8c3a783a7075e1de40b3816d0252151450e855d083e3bd43878473237f12cc6924ef58e3211c42c34eb18e0a1e249cd4c43a8de50845c28bff2862310a6b8c0b506721c0498e8ef50c912e2e19c8701237e4c725bcc1b5277d0f3e60094df1889090e35b80b504860f3c3df8b8b28de3ac46a18d71076240744018b790e593ac612183cf171602d43df83391d61359e0d88af29717090c1e78d628f7f158c6cf43cf816a0ce438086492639090e05a8ef52842090c3df8b8b1abe35c460e83cf0966534469043cf974206d405a871f284216242958d21021e0f3a5c5c2430f7e508405a8d63171612cc6ba84c91ace34925c5c0b50e3e1efca1083390b0e16242ae852b02ce04a45c58b8d1812533c6864b8b899215144078803203a0ebc6924243a93a508435b80b51716358c1218d7110ca4f8c40583af1a4214ac259947309924e4609485450aba160a9b6cb3d0e5e1d64a0042439ac64cac2648242a6572e2c6ba52998b0616242b4870f0e1a4a6423b51bf9f1a162277ac0b50e020ce438d852d263a3bd47c6c47102d93bd62c480b49d4b3a9405a4ec9816a1c6c365852d0cc617445c386b726be4f549de4eb19aea4f446a34679867204fca294243974a33cca4e94210d6e0a741218d7527ce1de4a3981290a9219e40da8c20848702d419c8147065a4ac4105828b161a159c3f98169083e021c1218abc98771b2461d4d67875e17949fa4c3b8e3614dc2fb866297271c6c5a3c53711392c3619c9481016a051ca1292c9003a036c21985650fe5258e1d78cfa9207174c32693ce916312dc25780da82f3240c93440b582f235ec0bc8d8b016a05e44588635173922c629086b518322e7463d81af163917566b39448816b05e405a8d8c82f32e4c6bf85d50d6205e46b388b1168e258a458c5d51726258c15f8bb10d8a3b220bccb0d11622e4c2ea82bf187622c40bc8b9316fd30ee31886f71dea50c461d4b0d82f22e4c2ea82bf166a2ec43628b0c916305e45c985d5057e22c431886f72929) (q (ReplayFast.packedGroup 6 0x6cc5fc5549828e2e62a9dc1232a761c54aaa816caa775524a9d555581d236aaaa9c1b32aa318dc2d6882f0f125244953554f8c6e3c32aa6c46701de124c25f552b8c7e54aaaa5c21d1201552635e851b021e043450155478316076613781d88fab4cb43ea554588d60f32aa1c46f10e5305e35e8c170222299aaa0c63727df16347a94d958c624fba6bcc6c51b2926ae6ac89ab1af154f628b953caa7f34444d58d00aa7b14746a7553b8d7a1afc5ff810b14a154de528810f140554cea99851b2a6d54e608889daaa6f54dc35e9533021e2a72a9bc5e72a661af42f8810f182d54d635e85d8aa671af435f95330bce17c46ac55338d7a1afc57d85e3160154c63688300aa5f19142c986248843108492c47558eaa1e9aa96c34324b60dbc1059386a97b0a5ca5e454b8d7e49f21d0c3a10a961132a95c1b51e192dbe5b79246aa5337944cf4793802a1e4a177c2ef03cd549e0d98f0caa4b1be43964f8d9f1a00b2a6cd4d90b5947f621d87f2a143060485051d389b24e4272bd1d31cae40828e9d1d303ee07cc8f451d3a3a607f48fe5523853e29f2a24c02b0046007400a833929092cae35f87d98dfe1c621cac395085a1f641da40438086512253bcb53165606cc53b5521a7360e6c00353ab8e024eac9584f3f8d8a3cfa453c645043a0cbc19586af0206229c3145441893a510258fcb1f2111000e2478002aa3f037c034551d851a08ba8fcd1f923e248740f89200a3f354740ff81f523f154768ee81f92399452635c8732a28f1c6c2998662a117178c9f74d85a292056c84548338cba20cc32f4b1f82b6451a2ecc5d91b0a2c6c2e98b1e9d5306bc0d88c1696973aa433e45d98be2178c2ec8b1696532ca45d981af16952ca60d981b1165136162f385dd1b0908ee11d80daaa3719541108624aa333be4113551782fe0c9c06e505fa0be14fc82c55158a760542a89c397090e0f52a88c0c301ae12faa33c49328cd543e0a795098026542218dc2b90635543629e89010615542e0c0814eaa1300a41e44c1d805600a460e435181e60d42a83c0450385541619f86452639540e0798413098624ac25d849308f1469638d85888aeb15d48d254f3833e0a240f34101a9e607b408080d50235526e14394652511014e1cd949a80a3014402982e0a17f10ec2ac4f0d9e1a1a0485f4f0d9e1a1b620e2c04d0389540653d85e716e9525638d9494a9af1b2ca6b4f0b8bc618dc35b8f0b0d0219fc9ab43a38d5a15542ac83a3293553fe24c8444a9fb2e1428a8b9496ff14845bf54fb8dfa190c72e436b8882154a145c28b06d553e626e8508a97b163c3ac8761297a169a8d0d1a10c194a7694e85029c77119c71d54f78e3614dc3314cef8df63a82430c05d10c233ba93ac26f24e953d61118217016953ce97381eaa6df020c03f825f115108ae041828901b5069e1158227034e188a30fc61f26dd22662548637113153c60728068a9db15742bc54e9836622b2a71c59319091e7e31c879ea687051c358832ca64b4b440ae52d7868625e24e2c339065926060888f9e92f30ad418d49158a425202485c3e524911fb648593430a4e1fb2485c9a3122a242c02c80570a4244ca48ac90b0d96268c02c805712f21454899490b8d962714485850f0da626049eb891493030acc4c086c10a1e4b5c42a87a926493aa675486d8a9bf047480754dd80b6016435786a105f9534e81285bb20811ce639c86d685bb0ae41a182dca97b52f40d5820b04c1316619b8c58a9a3321410e941c990b191464254cf8da2173aa4ac6cb2929121605484849b6318c46d854bd8c62538a9acc71f0b0d231e31888c691bf0cdc46f403b81c200ea44ac64311294d1635d9344a6371c0498d4eed8b763bb49ac81dca96339fc9d653f78d6e4fda701c6b91c053c1e35b8f06a9570a9415180daa92b14b4331549382224eb2a47c66f06e9521e9719483a5a24eb26cacd950db152060858fbaa5ab132408684e925aa4b8a6a1c62f0c72350a736c09d1cd951de0238070a8df01fc0428478a8d702040428558a8d3045c284545d822e0bf27c6cec91f19514e04f847690d30ce404080830192032c4349486a89303ac057543f867a05b2a1ec4c909d950c62a985590f22060406d54258da2172a26bc4d309ae0d92a10c44b000d469e0168143234d506e0a18106a8331b4ca5853cf8a42349a120c20d048125b62b18d9a878f25b480140b3888602cc1e3520d84660dba905c6fb0dee32c264ec6f90df632727a4c6cf1e91476604080832561475e388816c877b482c1de91d6a14f02149e750a1830e0cb284dd09b241a429c11b91e6a137426c119823d2141426e84d823523b1501e05f80cb054d50061a18bb4919f051446748d589b223529fac0930aad4f9e14082870c494f8e1408226a613030ca5e429985320822059d309016608d421853d5841a379a9e7c39b005944ce86a9133278f047480653bf851608ba98dc02b004e1bfc1b2931b01ae4e6e7ad8006a7230e84222536da08e486c0fb91fe984f1aec613535f851e07a2873d0e720054cae0a08554a59300d441552a58da23b24359529995662b241a18ada984706bc6f349659846405c4b291cca4b306bc1025255835e1c8a929c2fd02021aca912c1870a1546fe1f483ff20813e363698f4897131ad4a3e8b889d930b047644b0d80b6) (ReplayFast.packedGroup 6 0x13e427f8ee4a06f03d44ca83810c8e0aaa813c0f5204d40c62b18364a05f07dca785027850e4e8a812c0f300e5408e1ef884aa0373be411741838306489280cd31900d1405e02b80f101b5077698c81dca02b039c03443d9891e0f621d0c4990741404e2329466a023404482a83eb248d40461ef83e520c9326637b8c989fff146c2908d4e9ff72c7c8644ff798ae339c1a18ca89fe7466c801812122553fc69308c569fdf048409190b29fdb3b5c76684591bd53a3619b8e8c9fd3144c5e885130222289a5ecccc9145a04445ec4b7f96fe53f2598cec91b99279e59889e7021e2792598c10b021a2cc264cc6f90df63262762cec522293f2e7e5911d08aa41c27e5c45908a241ba6e7cdc71b9e3f2602586bf073655127e2c6bd061e38aa7aad5331c693c761878dcc9e031af41838f6283eb07d48f8920103e6412a0facf0103f607d480b4f01a39a08048124e8d866205fc1954e57949a043c5004a91821e26f60868a04937345a40fd8ffc935b08040fa8ffe92cf06ac46f42bb8ae20aec06d47e38206053a0ffce5703fe1f8c4b38e5703fe1f8c80a4993988a32441a18cca93232a449f98ad292fb1b2c294866283ff395c0ff820103ea408a4b3c1f92021258637d8c7e92ab4cd42bc494187d60f7c82b493d81e201ca487c01500560f2a466c63324dd23062689352917f129c2be48a982224a82450c4c9021a13a243ac4252299218678090d48fa7042c63a401990ea0062398c2b512610f5629884f285771bfc06680c9010a02049fa42a78e223d9a13bc07f01061c3c388826684770cd48ec41718c8a21ea05fc6b71221017e323927c804717441f8915480330aec06580bf0fa6017c00c82ad1f610066466801900be02fc06582a70402080c027808500fe01d40088083004602040de823b23ba478c8a991e1212a47540f482ed05ce121c1cb83f101be16bc89b91df07aa05c413b87308de742048a0815b2181006602f8305003108ee06580bf0022008c15381bd0fc5006600c80c9019a02fc065823b00be174406580bf055a2184466405f8ba2402437987650e4e017a379c0190192033405f80cb0ba2402411d80110106008c04087c5237a1a94379837b1f6206f446687e383f6080c10091ca825f1beca23412b825604bc99344c1857e476223ec08301020afc198441d82b6420a1f6d08d219d0cce352928a85770aec05f801125290aee15d88bf13710bbe06680cb010a020c4b042bb81960324041808105760bbc35286d123790bbe260833307da044c2e882ef1e2e171a177c5d108fa0aec065802305de107223ec0cd019611f2260c2bb010a02042e885590d461ab435885c70b96107674680cd0196021404185d110a21c3c33087d287db130478e83338fc60ccc06680c9004a00442e8857111421b3c45483ed0a5615fc1e588dd12a90fb64d6841d07d922a626885250a111f8e06680c90ba213f478e8571114226b420e8dc507d910762e885e512aa12cc20e43ed92fa26b41998025002217441e6896708360ec44aa83ed20a9130626085d105760324010811b019a032c36882f308f913062d78333010a02047f48ff31fde14fc24683970fc63fcc0428fef01023fa429f807f1f8a114c7f884c1057a264a260c0851fde01fc7e280cd017e0094008844f08aa3fb41e48c3b09810aee15d87d29143033406494950ae10aee2e888a10d92033406582bb08f92286040808327f6174480488a90022008c0e18083010226c44a088cd121e06cc45048a98022008c0e1808300fe3f248179019046e22a480c80cb017e07fc15690369153032c05f82ad26dd22867fb831520251f16041808106c30cd419743338ba223041b09041066651ac4c980811ff6020c81886cf0f8a24f44508315209d1f1606580230f8a1abc15f93ec8f8b372c23f808301021acc95885930e2e1f144de43338196032404180810d461ab435885cb132202047fd80832062413c19988a89d1b032c06480830102264617391bc9143032c064893d06ce04cc7ba88a091530c5449e47c5810640c404290590c16418c06680cb10a10d860408ffb010640c4042905908fe033406580c90ba21b241b086610e1e1c6c43d88510126418c82f855713210d8603f80cb017e004404180230ba20d8480481c320363d5403f8fcb010640c411b9407115207fc81c43618d9216bc0658083004602042e881e70b961abc1b091bb0ec90d86065802303ce409c008956d010640c40fa83610efa44621b0c0832062063c0408ffb00fe3f2c06580c9046e3a343e2831106c1230646088bf8ba6177445f49918c162642460c8c10196004401181e9204e07d4ab6c1c3203555ae01484df2a171564a858552aad30cdc1258285256205fc06d55278bd6549a219c4330aca154a15bc21d066e237c13380ed0159042615b8109059d559e1d888c6a9c33774ab28fb2848f18fc12394e10b5555961f58f98aac718f4786556181ce039479e41db831607cc0ed555f94d206cc4f1555d8d8a3c149cc543580ca0f6259aca99181a06c459a5413a86a504c5c8555b83662782448c63d08c622442d655598d1e0b32aaac6bd0bf554ee35e8600aa6754cc28787150e1a1af408f81232a76146c2908e951c923acc6d5830f06160ba41c5824901e23a1c039955508261622aabc1b11661555635f8d4f15f2))) (q (ReplayFast.packedGroup 6 0x4d4409487a7270a4b5a45dd4eb067630a419b8d91161a1c2c38a833f2a36530c97386d309b251ac45d8dc52696536c0168ec916620bf408381e5267522ee61483371b221c2c38a833f2a361b4c26c8df129b622ec81c856f0fc642fc8c8c62f0c6e362a6c8c33b061d30a619d8307066e0cec1b1951b109a0cfc38b956b087646447fb8631183e348c6c88523288630a40858a6e98533eec7db8c28aad7213426c855909ea1ddc1e3892b28fd4b9e36984d905824b9c17e94db1be1546ea8d85271be1546e26c84f506760cdc19f956b1be21c44a8d897d29b60e6c1e48047061e0f1aab5c4d92a16550ea8484f4aa3f2fcc0858a42aa3737c429385290c01141626c8d9b0eee1412a82ca290222331aa6dc4fd0eee366a9c9cd5b272629a2532ca65183e35dc6c4938d1aad286e5e18c8d193e286c9c68ca6a94b18eca5253df8c7a4f7aa6ad4fd2b2949be161926e92830fa44a048c18d7e2302a61c4372ad5229e19b88a6848318d41204e6d867a39b2100c3ff04014cc607a957ea6331bf498c50238902408a059d331016550c62cb951aa78f1bf4a824e3b8062547a434c4931c75187e24d861e8457016c1154025804a21a2982c17d26093afe976870b072203ec0408029273605b41428ebea6e303bcaa1509387be424a8d3c339234d49ce26c9430a4a70b0c92952438c62536a0c2c49d030931ee35d8c7aa48318c4a6a50538d724dc2776c27d1dd94056385816ca0231c446fc4ff58c7a530a4a4c63f129121b6072886c9d3b047c9e34869802221a246ac6ff11a9245e38f8916937f012c1cd846b0791080601a820120291ff60bf8e9c86f30de41bf87188d471a8c93943e18ffa40441f783e707c2414a3fec7fd137e0fe41f9905a937f49041fe90508ffb1ff4921486790ce48aa488c413081a3fd2481cb1d0d6e193431786f70ba256644818d9512221ccc737872f1516107c228884309422bd433b8647137e52f2accc6b7074e5502147c28f03d9565e36e8855104e215c35a940d266954a635a872f0e661d6442a86d90d0216941d384f098db0ec42899528898b1484262857891731ad43968c6d0f3a1a0445c4ecb9d961b72acad5950169255614f8954ab2b191c4905593852e42529aac64706524d54a3855918bce471a474cc6d0dae1a1c474558f8bee1c9aac6c4830a1151d631c9474a74b07949d241a983c606a242cc71f067a21647384ead9d5a1b622a2c4c922ae151284ec6b92139140e36784d10a05492e3238d988ffb1ff4925558b82220572ac4c3c50796012c23b55879e762152ac2c1b51cbd560e0da88acaadf169c7d4956eab03363c3268d90aaff125c261557d8c6e28a2995d431087e036c2b7932aaaf71af436591d30d6555e62c98597045d55de07f82c8aaeb18a43119573851a197a25ac5dd096955c611281a8aadf0ad416849718f1225c29ddd3bb08bd55b60d993bb107940e617d82fd051e40e2375c5330dd5183614f921c82f310940bc860caa8b14a496e55078b1a49626d4c6b91b5153f63218920a54f1b143c3c6b50f0d23460d986370d721cbc39692a70eb24b3c27288d11079539e0d99466a96313646dc54678d761cbc38287590f12519aa40c63f036a209c3d49467aab2169aa20d1550d5a42faa05c6bb29cd135e0b681650672135aa03c5e50bc634929fdd43f0526061c1b3833902d94fd6085810f14454fb639182d32787042c0878a14a24b0ad4892498b8dee262a854c49921512b7e0a781550302154a56ecadd15be2bba9d1c087046a0ef2570c3b117bd2b7e56f8add07562b8256ecadd15bd395e72b810d02162ff29b7c71f11c54d4e20b9029892611123a9c753090240a299ac72d0d0e1692993c3b129a94c663229348a44718f43198d8a9b6b36d497151778b7a4eb28b5c1b30bd6502a571d22315c5159e2b3932aa0f3190c83c422d8056089c116828d22e145a62898c6ca22345a4888900103e645da888c1fd222145a68b58ffd03ee45a2947c04500e14a2e37d9422a4fb191410e833704cd26e635d9282935b49f44d689b8a4fb45d480781f322fd49be5cc890106a603f477f8300a4b30ec47f052258d0e49c2907c10b2961480619f8166a3d31a143408d6b1816385e58781b31c2e0b328f1c29b24b1478631b95268f9b1f3433b50a987361132851c6ef2a6142760868da897ef27ec523810b17ed27ee086810f13f5423684690a9213a08cc85151df896611ea82ec18106c939c638f833d07111ff680883f720b90e1e35e86cd0e3a402496e93c305f60e1c3fe8e70a3b7191c25f4eb78dfa510475b48458c6e174c2c68675108a16928ecc0f5251d4756159948089df04444b984ee8f571eaca2551cd83662c528e5c645043a18a28ddc02d0b3608948aac43b10dd454e07780aaa28302941e18478a2570ce4380911d8d7e1c626afc6471abd42ce35786a105f1425619e838aa11b4234907823723d1423611e823523b5420e02590a6a103195c32f849b0c5141c603f833920e13bae076824b1dd502c623380b0a0e302948d3506f886a418e32187dea0bf00dc1fb9014a0b3065c7475057897e130c32384ea8ea70fac80a41bb83e6062c01a901503761d4c3a1504f8c9a2c920edc1db203300d480c5039a5ce07a2772c1972a0d20c620990249033011c41844ff89020f7c40c44f98236) (q (ReplayFast.packedGroup 6 0x4449658cb325aa35d2586c10b1922521c6a64a3d98022f1c96a8c0a92e70cfc502852d067e149405c833712e6294a4fdc5ef129925ce4b98a59142e47a44fd8fb692e725cc9a88a1e92e720fc9eb8776907f25cc47847db8e2216120e0c1112872562a05cc1c10e220d8c19f80b90d831b04086810b18011b0651e8a0481731f6c0e086c10a1e02e4388833706c6309c41f871106c631d45e38c010df6369a4c9d32527591f6e19f80b90e220cdc0e08363107e2c323bbd537021a042c5ff46c18e2237e40e043638a4a37e20e0c33b066e20fc05c87770da6264c5c486c103821f6c65141c186760cfc0e08a2f17162f6a0e0c33b066e0cfc26c883f01721ddc369899317120d8c2ea8b8b038228825c5c7770da60cec19b883f01721b044c98b890fb630ac15989148fb7320494545d5a8022f1a1b1c6b506c617543ed8bda8bab2e2c63885d5185d2e2e35a83630fb5175637d85d48fb71f6c1848f4a971330846798cb318be1aec689499386760cdc19f883f01721ddc36786d3132630445308ca31aa62e2c37d88a893272c3461389930df64de45e34993932628bc5ed8f7b1995264e5c487db0a26264a3bbc0b9066e0cfc41f8777161a30a46808a611442294c37d940a9a03042c70e8d511aa6146c6934c2998222f1c60086fb0a2630a23bbc4d90eee15542ae8f1b01720cdc19f883f1a021ad46f8850f0a4e39dc3e98c11178e1bec0f74e778d6a13645308a2114721beca3c8a45087629bc27a83a714d217a48474d518a4231d2689c6fb06861f6a680c55d1b02308465986bb0df607bc640c50f1be11dde680833f066e02e441f8777178e328c51093791be2143c3e94777907e340435a86fb0e66206c640855d0eee30442bc850f0a2637c460047778df6340435a833f1902157441f87770a1e07bc3e98a608eef0cdc19f87771ced340619f83371902157409480b9107e29c46c08c2119661aec37d81ef0e9e143c3b48df12b16358a586ca71184232cc6b186fb1619320626c833f066e1ddc2864a65aa4e2b223aec75d01290c6e1a1831a93e3178c77a48bb8d76044495b8a1e83830d0c50640b9867e0cdc05c86cb09b225b42b1852d25ad02e619b833f017220fc19d88bb178e0cec19b833f107e02e445d94eb19221c4445d8a2102221aec36584d903821cbc3a788a90eb21dcc347869109d2143c33185d12816320492c8c9e83830444a1c868b190e328c167815d0f5e414c0b181290ef611640e0855491771c44a7588bb0df627c460086b9025f299409749f197962f445e686b90e5e1d644f88bc919e204dc5e98bd50ba2541a4f8d1491036128c288857c917753ac37d8d0125fd141637d8d1281731b2c41f833f066e0cec38888bb017225f433194950a1e141490589f11aa2344c614c6b92292206c50287050eea30440868579185205726a8cc0125fe042c52949f199221ae46a789f117722f0408694612766380a6a7c6b927864b0a693c10b213a1a449504d13856a528a680c10b147b043c529498ba1ae3f4410190c692ab435ca6f9134923b1abc81c40b986760cdc19f883f01721ba4a6d88bb2b460f1a282c52d0a52247436584d9067e0cdc38a870b1b7242fc2b787e3029e004c4248895257e028426140b991761b2c26c8955217e1414973855d0ba2262c5ed8c11147a2f9405c8a9a931717444c54cbd856a06cc921498b8d76482c6808cbd163a35ec6c58d1b053e262a65eccbd14de2884aaf82b5248532f69058cbd1a2653ac6a94d138d764b6ca7384a915cd340656d94e719cd32f635d81110e9e4a843b98691056a13a463f851119452c3608892fe92071ae435d8a9491771b2c3888137197a04dc2e88cf111762c346808b2512062c82680d20b1a02539c6544d01853e1aec0974b0d983228f635b8a3d14cb0a7c54f4a3d825e2f1a45dcbdb109a482c09b85d10d761c143c48adb29ce23e49d68c68907f0cfc19b833b0e2218e458686d3107e22ec09b8a3d197a464251ecaef198218dc14f8c83147a483c5f748bbaad6158c19f88bb0c7229946808d469a23146c9e74d01ab322fd2577c63715dd32f626c90bf0eee3404207850894cb1c5419d8337067e22ec586956b0ac615bc68884d90e1632f485f8a64997b1b4c65e4d11ab3e2992680c4d9217e4afc3bb84090a1132f63bb87e3061e40e241fccbd161a1b4c26c833f066e20fc4aac7770a1120feab58563067e32f445d84d912aa42fc680883f0c62340a41fcc1f107e4352681c8f921a9340668085190a2a34443188d129a03349c28f8d010c62340a693cd4f0c6235424aad56b0ac622ec31c895528da349c28f8cf4a8db146428a8cf692ab0cec31c956b0aba158c4aa4cbd997a55ac2b6856311761364a369190ab471c5c49594772b430d4423d559f89b2164c85f87e311a932f6ab585630c720cec2ae850f12ab18dc6988aef12aa32f2acec5fd0cc151b619f8337298610eca85801307964afca368894a7274e4c60c559b8c623512acccd37148a4e346975595853e12a48be556b8c7213642a991910876546e31b8d3c94cb18dc3178a64a907520cac5546ba1921ba486b5379944232449c68cb2a6a34f0c96552e78ac61412586c8bb0c720cfc19b833b16194b5e3bb8506985315749bc4b0d8c6e18bc69e8ce709b2356c5348ca91832315c6c58111217e) (ReplayFast.packedGroup 6 0xcdc3b681250bde202c41194eb1462213e28f89d72b2a28c2411c515147a2882405ca0319e227d44e6866d8a3e5652303c10f107d17be50789f3145a289c15a89f31262116ea758a2284a31b1489d412588b619b409282b50df609443b680b90e2e4eb43d3880b270a223441185ef22761a0c36191e902664a8462385490416107c3038d7f109e35f22f7c5ef08b5208e9d6878910be208a446c76d067e29843368251024a4eb43c4885f08b6208e28e946288b719b409282b50df6094405c833f08b6208c9d687af0ef62a444a889b31472149c42684d1254226f429094ed111926f6503863d141126ce9d687af0ed20ad437d92e3254218dc6b549518cda094409293ad0f5e1da422d80b913664b8c4a849b384a219b422d833f2702049415a86fb254218dc5254951a7023532411c66d04a2049405c93ad0f5e1da415a86fb25420cfc19d863714524b8c667475d894e19f222dc76d1af618dc336812504a24c0a092c12509a20cdc3b688230172324c37c845b18ee17bc3ae8c9e91e71ad44a8475d8d6a4adc31b850f2a51116e2688527109a2e2c64f85e32a51049633683370eda208c05c8c930df2094464581250c6e327a092c6b50e661cb442a92cf10064e7c64f4115824e04940ae81630afa039c01a811508b61d72411c33b066e02e44118c650a4231a437c8b08904719b4128852110460dd498b87c910eb1a144d9482398ea19bc63a86dd10ba1dec527466d866e2f1c3b68c1108ae02e4128866d18151dc6337917c8cdb148437d86b525c636d43b8877510ae208c36e866d0af9175628988f088af0cfc502439f880e540a15cc155020a1752128c2b9142e094460042b9942e0cfc4de4251942e0ae45da870b066e0cfc05c876d0daa285c9ec88f309a213d41d386b50e2e09442ea8457073e307c5f289f11b291756991818117cd0e7e26884f527b223cc1d3870b0e2e115c60f839f1831115e268934b09ea0eec9ec8f251d92115c64188d688af3b24016859b11ad094619b833f01721db42ea8a1709a213d46e2850f27b209441e480130096055443a8bf50df61ad445c8c05181a51e425192eb20e6115c8a79285229921d636a833f067627d41878b1e84a3175437d8a170eda02e419f93d9066e134427a83a700520e6c0aa8251183e27fc5f089f517ba04cc43a49ff8d6a0e7c6068bef0c6651e21cfc6b50bd23652128c33f0eda175450b93d90df61ad412889f513fa27fc4fb863d28f1094638b84d109ea0e6c1cf862904a20cdc05c833f0052055438a86d30e160e743b68a1727b2294c60c48b98bd218f445c4a538da62c7c172850d0aba30445f585e90989285e52985d50eda0cfc19d8a1709c63fa4088950513a617ac0d98d70942f294c19f833b1782285c0858a28942f37142878a170ba92f0619d8a53198e18dca938acc94a7042c3b6833f1782143c6e28a610a26294a5e0c76d067e298419f8bc10dba50545344bc18baa1bec35a885510ba217c399877b0f1a376a5dcc50f1b8a30c2527c6710af9286e2548ea0942f1bec58448bb8c5e25322eac76d067e0cdc2ea88bb1b8a149c50b8a1b0216286250dc337067e175445d8dc50a4e285c52785ef1435293e0858a1094371b7442e877b021615f42548a10942f0cdc3b68bc1177212a42f78e06917702e419b88bb177e1be42ea86b5256e2f0a45dc337067e175405c876d0daa293c0888a170df222ec50d4a4f866e0cfc19d82df0baa0cdc55d85f1149e3e5a2eac337067e143c6e2876d0baa4f0c5de45d58a2628640888bc0857317542718337067e0ae45fb45d5866e0cfc15c8a2106760cdc19f82b905be0b540858bbd1b8a143c2ea8d4099bf1e34a4742df941e042c5db42b98d8a1ad43b6833f06761bec16f82b91fd24adca118cdf02222f4a66fc33f067655f215cc76d06760cfc16f86fb0d6a337c95b82b91451337e19d86b50a1e371466f88551e7e2b3266fc733190318dc66342b98d8a0ae466f891517b50b7e1a18d41023e0b7a614c49b08892a461a182b91ce928562b4858492e718e4a8d48d183d23bfc141825e8edb28544b9850f01720cfc388876d1bc623442c2855d1522294c28d8a7095232a4428d8d7519023082548cc0118523532468c33f0d811f6e31c8bf48edb25cc2878dc501720cfc38889730a1e16142ae8a150fb61db46008a9f140a302c548829f25c64d841ba476da92a174437d876d1a26278c4688a689a27483c14f8c81161d1db66a6876d14a5285605c833712e6143c50a8c9d292a37142e88bc7159232444688ca89a031ae41ba87c90e6618dc5e14cd58bc647aa641c6af1d092e2e31b8639190528566c88de312e60cdc19f8a151716432250aca150a36287a3edcde30fb5313e31b94e68fb725cc2878c4f0fb532060998111290531c632a87de989f02e419f83370676157466a8c4f18c62f34511876d8266042c3b64c4f945e13245488c7117b604cc62793ac985304cc3b64b3181963b245984bf7a7862f1a5c4ca0d02223112598c6d326722cc24b9cde312e52c36184919a92e70cdc05c833f171215ac9918b0d12e643545c5915102662fda5c5c10b021a2ef23b6c15d0ee21db4967880b28bd2c3619f8a0501720cfc19b8b0c97131c444b98584961b296c5108a3d1bc6294a51eca91107d25ce292852d01720cdc4b98a3d161a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x292e35b924492171acc194951891c32384833890b249925063118629051a5462470c8e112824182524d1dd0dd2479a523d053059e1a2c3489212947b114c2134a3382da28c638b847a9453504c59a4a27a122056c8694a258d361a740834a23aa462d6a3c0c7810481286e66a91e523d6179c5724a198466425a1dac459007a0f7c1c984ff0faa0ed250bc07700fa41f2306c5f10c19284619b832a941f10949f84a0795e6179c69d4a058a6213da4ffd25f09e901561c9805493fb50647c6405580aa123c9ae49f589c2137c01649f18c8e477a4e8ca89053a2b624dec99501b217824d9ceb7000d264e8e5849b190925f602481c284eb1bec6594211831e09d410849318c8a166c10d862491e315fc25d488d80d238ec019906a909f0cdc10e87ee90171aec088913c8a8f020c2a3480987d649d23b6c0c301ae130a3b3c33506551d46a778a9f0e9f06c40d98b3e8a0f136428347319ac614546c04641973e174c5cd4607819a10fc2ab855910761ab431545e181ea130a2ded053059d13c61d8937d24b1115e0c0849925da00a47ad42df88ee1d44239412f825e34ec3208b9a825f18fc31e8b7a824b179ca7340b9824a0cfc05c8a710172115c19d830f022b042c86440b985be115c19f8337067608c4a7584f1017204bc37c810b08b6432418282d50b7a502c47e8515101220043b387750f12206c08a93ec8b7b2aec7d393ed03663232097c0b909e20cfc388833729d60b7c22b85bd025e0f744278457066e0cfc38894eb09e202e42de812f0a22019c47e810f274d16f64e8873113ad04be37c812f1262145408782b521aa14bc508412f946204dc2e88c4f149502e627880b9067e04bca7584570b7a291c52b89d90bc2043c3038a328bc3291c08785e08b7b13c419b94eb08ae02e43a78c890eda14bc2de476d8df61db22deccff0b7a2bda3b6c7110d96198c2e88d4b189e2bda3a7c4f101720cdc09784570222181c6878b0f0b7a178464b46078a5e3dca278c0b90eda0cfc19b812f29d60b7c22b84f119262c1452a8d491f4e524a278d4eb09e2328450c8c8b02222afc2eb8c9e8bc3178428c90d48baf1634ab644f18df21b2c388845b1492043c27885d114ba313c4ed445b8266042c4c942df88ae04bc092876d067e0cdc19d82df18ce289c66e8cd929d63314088845b19ad13c6331850f107d116e2c6845b15a10b7e05c833b067e115c0978125066e0b7c6698a2519a23194a758cc30222333c567858d08b706cc2eb86372add0b7e19d812505be116c66484d1025e33ac11892930df2115c35d8ce50c6e174caa083a70f2e13c465b850f095233ba22dc33b066e0cfc09282df08b61be422b86bb29d6318c0858c811b69116e22d8a2c85bf1454118833b066e0cfc22b860705be23c440488010ece206ca5f86f90d7623f440487730eea1e243a7810f275a0b4c08a8a0e8bdf3da447844578eda02e419f8337067617bca758457179a2f3c4f98bd1111a2eda22bc337067e17bca75876d0172115c4058a99152e2a3c54a888d8a2a4b5239dc73b29762fe2405c8a110162232450c6f90df62efa446c29f1a022ef2405c29f06ea1f243b78771180a23e497147718d6e18dc79d45e18bc251aa39dc51f0a2a2f7a336c6b71b2917be0928c20825f04940978c21066e04bc0928cb3024a02e40978d750bde521c08585ee825f19b42f7873b025e521c2f7810b025d1cee09785ef0cda1db419f833706761c4439d888d02161dc437c88a10ba2202a450c6f912fa322c6a788f11012337c86b47718d761be467889b312fa435c3b88c731142353c66f88088ee3286c2548770936733c42e886bb1366286caca8637158126ce55b8c4f18f1223663386f919e2318425486bb18d218dc750473b825e19b437c86cf066e0cec388850f0cc6174439d8c69189e2ad239dc7110d9e143c33185d1025e19b437c876d066e1cec405cabf189e327a39dc711025e19b467883370df22b2428786bb053e511c31b8c790a223714646412f8cda1be419b833b025e2edc5478bc305730a7c35b8637288d04be33685ef02661c44678876d01720cfc19b833b025e2f8c5e4873b17520ae4405850f0a2a37145ef480b8266454496a852917bd04be33685ef0eda02e419f8337067604bc5e9833b066e0cfc05c876d0bde19b40978c0d06760cdc19f80b90eda17bc336812f1016147c606412f911a26cc35b8637025d26ce2878bd10a2237145e6488d911a2f6a44cc5e511312236a7586b70df2202c5fc84c9075e3efa411c6370e59202eaca81330e762a3415c915125aa14a454a473b86861cec18d466d8bde1db405c833706761c443368c65179e33345678cf1196a16f608593ad0b7a2232336c71119e217bc3b680b9066e19b4085880b1926342458293ad00ce1eb41a48d650bda06cc411480b8216202c58781b31f4e0b4a446c51f2851202e446880b161d22363888cf11a15202e28f8067024e45dc64a466d98062a5c3888cf10cda2f822f7c0b9067e296c092876d067e0cdc19d87110bde202c50c89fd14be33c451a89db00ce29740d985ed0e461eb41a48823853e0822405c71106760cdc19f876d024a17bc40586f9104633c450f8a670c6e556c40b482386760cdc19f876d024a17bc411888d146d25469f38994911b0cfc28f959513c1208e19f87110676) (ReplayFast.packedGroup 6 0x4a9a42ccf7510b244ba51cd4071a3527fe329865501b527f6132929f12f927d635b8f5285b30b6495649b5874e507a4d4c4d11215269e2c5928c934718e431b8cf88c5704fc445413581f618aa018d0ad0062037c09a499f983a0f222bcc33f0af10c4e1898260930b06e40b3496d8356397a005c00b13fd151e005854692c3002c4fa495d801627f2303c00b0c0d25660058b3092af002c99547fd80161ff242cc00b10b1249e00593548b2b002c2ca490b80163dda484c00b20e1241e00593469193002c84148b58016409a458c00b2ad1229e00592a48577002c15d489f80163e0244dc00b2a19225e00594849117002ca5548898016469a440c00b24e521f600590a68cf3002c33c483b801622c23f9c00b1d9112b600584ac8fdb002ca3847d38016470229ec00b0a791f36005883a8733002c1cc40db8016036a3c0c00b24c900b6005802c8e73002c92f472581f6321237ad24b29fa087a351c5e7189d1a4e32393488cef0ec454786810d061a4c7f04649a7be267a1e1c51b0785121619f80a9090a05ac20f94508b9b0cf4a7d44c5898a42da2bcc6470152099a26fc7370c6e52f433b44c58f0220ba223c0ff038d0f0e9ef92b4876718dc3c3431f8762292a12bc337149d05d61e18174848f0874a0e91ca80b31be468783b30df2343c26c8d07048e346c02c825712c21bdc691831f0df2343c21d84c5114e2dc451c84470dea1a2c381868709be164c68f85d317d604440da8faf05a1137e85f86bd087621bc83c822312161274364865e898b0ce49a1939c888f341c37c8d0f12c21a2433f8d251862501c39c844717d5095e37b8d230df252c468742478df2343c2b1800b0df2343c37b8d2312b2258468d82470876190c6dc85570d5a137c0a5886f044622c4ac492be848f341c37b8d230df2343c4b0868719fa0ec42bc871b098a095c19a8337147232e45b88beb053a023c0da82468af333f433f86871a4a501c76a92588a67173419390be863f1be4687831f076715e41d94093893a024a18fc533063e1bdc69186f91a1e258402c843b0b9a0c9c78d45cd8c8610ec8aa86270b262102299c3b30df2343c29985798a5237c2299c31f12c21be468786f71a4601641c1cdb923fa1ab41c140599a36341c68b8cfd09760f1402c431f8df2343c2b183b30e360c7c2998584863f1be468783b312c2131418f896c898b341c4b086f91a1e1c6c37b8d2304ae28e435e86f5263a1fec3228cfd1a360f145b883b1011e37fc392858687670ecc28786f91a1e13146f88d06898b0ecc28d8d24888f04444da8a38876734943818beb07661be468789b512c10ece3e98a3880b3129c02c438388764554a8b855686d734143248d1885ff002c4fa836b0059095e3f98e0d0c321f420dec3391ba905d600583c9217e05348dd411f8d6603ee00582fe81a70a7c3e6405987623dfa02bc6450e31003e17394f2801723242e6895701f6034c08f800f1116002c04683030a5a257402c8057187622d448389a7021e06cc7e990b5024243aa07dc0d3001e002c08f808d0606074c49340d3801e002c2968b348017002c00740d187260eca007c00f1191033e91691ff0b7648f2060c71f067a0e3a007c5cd001e255a02dc10f1f6d006e3198f32801f003c00d8a60803f07c46d9400f801e03044d4811f00b6016436986a31ba21ac4444830106f6257400f40c1801e006c4d486d3111215744d1805b00ae3c5428780c1121215e48618fd1103607cc85740c1911213142e88984801f003c4d4401d8c8a1892007c00f00361fb400e8ae50386047c19e816d00b6015c0609111023e03ec02d805904b21c6434e93cb176d030608f805b00b22c7c1c1837f05ed007e02d805716b6007c7ea81f11fb1007e0f981fd21e1006e57289a9023e030407d805b00b2015c4ae801b09d61a7434a830106f6444200dcba90c5a006c12c8913113e225ca93887c8037007c32380d30c8a111c08f871f1352257419d8ba9019e006c068909506a6059c0ba836481a3016c02b81ff0bf61744322862d113e225c44d887d0b1e06cc4408c071112143c79540c19352047c38f80fb00b6015c007801d176e030419d871904ae296a060c0d10182016c02b800f003a0aac0de8964976f016c02c869d0d2a0bf212bd4dd01a6034402d80570c8a095c32e81f5299e17ea4d4c30b13512ea64ae8bb7175243025dbc159111214c46e24ba980b6015c86181f31fa12e7e37c878696b7016c02b90d91fa607dc86e4ae581a20304155805b00ae003c00e81bd22212ade8788fd903e643724cec3e523690ab697a928c823f26a415692b312ba047c464805715ca407c55b899d20752b9659a88c903ee26745724b35823e3cba58fc05b00ae4442572c8c900b62b9409091e703e647ea572c05b00b244dc0f99138855b232402d805701a20304156895d03fd2b6619c90fc95a34ccc39e902e87a712041e94acf8a76111208fc05900ae3fbc7f5811f1fa12afe1a1920d24b52ade02d805703fa07c48154a99904e1ea4aac883c84a30acc1284a91867e02a4323826894bb18dc2e98a5c86e745ec1b94a8f8c7a31b2530c527230529762c68f4c8d47016c02c86a31ba1296e0e189648ebf16343af4395872a287252bc1fd205529562c685d30b49294e11292b0949f08746de832f0d5e0afc0c387d71909)) (q (ReplayFast.packedGroup 6 0x19fc47448398e2e11ec23c876d01e6241a065c0fb0196020c66e4053a88a014c5ef88389b2b400c6ca91929af30edc3218439096611ca56bc0d92699137e2e984de8c3b4a9c56b422d845a35c2309c0c5018e197a065c65701f6187430980cb1af126aea9f953d135535f637c8c4a9a6b34d46be8d589b6b4a9c62b4db18bc619da113c64310de089c3114d7d87560ebc69d4d35875a0ebc6964cfb9a6a33ea21ec4d51afa542c21e88389b4f18e431b8d3a8ff71bf43fd4d9587ca46526c8c6b726ad35f601484412a15326e37c86fb193535e62cc8cdd2552197a6b8c43910dd126624c86269acb19346c34791887e1e426abc6fb19512dd631d86390c6e2dd26a8d47d0db1353e12f82690c8a406a6a6d251240e493c776924c99571bfc38486fd000e54846554d418c0235026a5c6431e4a03ea626c5b90bc1061e0c38c4d0ae1352636291689a3b195c68e923e9a83286c1c64d258b12161407a8495097d348e9de80292539107620e88ae9a3f41b48e2490b9e92242c0164d199fbe44541f2911a92eb25d47f14d179f963b148894d158dfa164c4604d139fa607c47ea4d0f96d614645c24d0b80520f2a684c4a9094a2bb267dccfb094e345220ec6f303e6107209ad511097e125c48380cd02690a368408624844f0a341134ce399ba4a248408599255133763128627010a03ea52bca571f2a407c0fb91e694af47ec52b91d099b30f144334cab88f610ba63acc4d0eda4bdc26148e185264e82011c02311c102ee07a80ba98ab31d4655486790ce315484f90449957412c91c83eb2461315681e83df207d313606c938298834d7c17e47858f0a08221a6c38f0712398c142834c89e3174c2c684f09617403c862900c95af313461e49278db2215442b8827124d2af634684ec8747051c1d14485890a4072527c08300fe099a13cc2b3149d06366f68db1157a09e40c6434386864eba39ac3431af116a62d4851b0e6a35842d4850f1b892afe3188abe8e6b1cd42d4851b188a16a4291873527b230ca562c0e9082d2afe37b878691771bdc31892a68e6b2dc437b862f254d16a645d8735183e16a4a4b8c408b5322ec39a8b7115621b7442a882718aa06cc95c868f0b520e9c85c47358e6a22ec5b886c50dae21543d48cdd183d1cd65858ad716e21b1436b885f0f1a214c3d988550f6e1ea445d8c1f126a1cd46718cd928962bfa39ad39916e22afc39a944b19552afe5438abf1589338e9868b0b91762c2c60f4b198c6e2c62585cb710d8a1b5c42a87a911762c2c6828d8a96172dc436286d710aa1ea46f488bb126a338c91a88570d6a2c64a928b0b09a6565a671cd571a0a2bfa56bc8bb15ae2dc436286d710aa1ea46718c1f1a0b06cc9cc4d018d6a18bca4c47358d8a4e6439a81f1291133fe0dc83c699f3099c9a0826899df23e486448bb96e21bdc45d4ceb925605b2672d4e5254d337e0fb9184965b4fcc4c881b11659236e08788da99bb3e8c53747539b823d447ac83930ea5336649a8b8299af12a45b94cd5895234c2662c6b71989334e3508f1697831a945e046778a2619da668c6ff0ff526ee19d89ba999f14b46fe4cb98cfe32e2666c71f0b11295631b8a54848f0cdc1234a1780f2285a26ac4d51d7509ae385870904d209ac1334cc98d763cea095c07902550e1e1818386924f1adc99a489f8e02227a190c321124d331e31e9326916301fc4584cc58c62422a661c62f2341255e26c895682f318cc0bc475387d61d4a65cc703244932de36291d4996b0a5c9d141db83e6076a15bc3ff2ac909f632282b6800709f4001472b8d761caa40bc6fb102d225e8d1889699570d0c5aa4ca5821628225efc0d717bd328600390a90a19327e04f816c97532dc436e8855104e215c35a894d266a2ea2242c3a709092ec6387871104c10abe12a82ae975b2ec42898bac86c71c7c1b14c97856631e264ac0652a25155e0a58c950aae1ac48504c958296156220ed0c3083a450a649c6fb0dee2b12644c51b1ab5136e01484db2779321662885131889060e19e81830715320e241850a8b7b0acc08883b10b79320637d86f71955301e603826098f304447b54c77a6e209a24d4c647223923761858e7087eb1afc4d440238046237482883f520b531d68df904507e248aa3f1c4d10aa615645e6856f0fc505264b081490ab131ce36282b3021e146c7dd48bd917a315a0f4ceff03d131b6050847698d301240b64c0d89ba3032633c71f24f1319637b8b2483d307a4141826086fb0ddc1be4c619d0655fa059c0b3000d311e08b8300983b1bec6484c0d8da651a2603d38b04c930160888da8980718f43994ba98df62ea25f2c4d10a192f86a9c8af897bf377ca8791ce97a313642b78be6979f0afc1a980b51732240496c90a28a07149c2814bcd8d7e1bfc26986b2816700240594bc98d7e1ce4453435f86ba0d7c06d4bc3a7722e725e0c6b105e214325dfc0b904cd25f6130897d04c92dc62f18b70977b1bec9fb4565876e11ca219c5650aa610cc9ac843d087e4dda5dbc6f71b152ea637b8ca486b70d6c06d4b718be22c725adc33729a1242e26d890a966b0c2c91d4b318992336c9d64b1f8a4a13da572c4410c452a3e19f80a902d1016e28d805a947328e46924a619a362fac31b952715cd296e38f9094949f044489d4a3980b2346c6198a390c6e) (q (ReplayFast.packedGroup 6 0x11649b19475092215ea532c3091d2d249e35a89270d0219fc7a945bd8c7a16f2525c6b5178e24ecac386d89173147431e88b891d354ac5cb48b991720eb44744a459a22148477a499b8a364f424b8c63f0c7a2cba479c8f30cfe1a2c89d49418372366a303c59b2ae1052600981488b2f07dc30341a98b2e06a2462c5991ae120263848eb68a671bf44a041498192052217fc6fb14950af615e82fe870714cc1c1460789022022190c0c70c0d02060408320916303b44584891851e17ec44892ef23f122462fd8fd88c3b18744a6478b836655723aec63d13aa2ba413c8aa48e7306c46ff446385660ad455043d59bfe1e1c0d886f9166509de5b883d504ee3fa439c8af518ca118c58a47398e72549c911959a8e7334f45db8d7b08c7488c7a643d584ee3fa429884630e7222446ea920b0eba2bd4564863d0daa1ad4382878b07a9224623182770eba2bd45818b250762331239ccde30e711d767f491e108c51ce623182771fd21ce457a89e316062c940889567198e25c44174739961229146978d450222163c318916a88c7378c4628fe884ef3fa43ae863720021d747f48a650a623b244bc8b3b067618dc35a82770df6549c58a8f3713361dac39b846284ef1d747f48a650a623b244bc8b3b0d7e0cec31b86450dfa328c56484a7036609dc14b8381250247b48f8850f0976101427b42778dfa19142a5827704c209a410d808701461ce44484b3b967634dc57a8c870366205a69bcb09160619dc58a4b3b8c7a2bd469b8c871a5e06cc59d4ec994ca1d747f486371d92549c58a85211ed13b263ae86371fd214c4aa5827d1cd92c2631e952694cb1d747f485311f0a3b2425b863714ca400437d952716060ec458495331f194006a938af49d9314c47c2875d1fd23b24aa589731cdb549c55989e304f22c0a3aecfe90a621d746bd89731cda32a437d8f4d8a422532736c97904fa29a49c68d5a8ebb3fa429889730eba32a437d82b5129a4a84a9984b68ebb3fa42988ec904fa2312231c6fd0c8a152c13b875d28ea129c14b864b04d224c404380a308c61ce639c940c92f3191446f927d1cda01fc051862b0cf2264c35780fb028636f21eac71f067650fc0b380e9025225e41a08a5b04b2152c35483d51a81375638f86d522563d3412c943e88673dd42198dd49e9b296c060835306153b267ba84b70d3a1a64800427d843a09f47a68013002e377c81c86af1d9236f281cd1cb13261112815c63d27f93e5628d8f949fd3306454f8bf50bd63fa460c8a9f0bd62fd41e18de31801409e1d88c00a03730041d8851b1d9540063228e6d11be49f44c988b10c553fa660885210dba21743bd88be9f0b1afc25b4829818a20a41c5462b843a091c1b08b5b093618aa77acef517f12eee79d8bba8a6314c47c28b7516e254aca938a8a9bff32e46ff87869f0b14c45b88a9f0e9e32e45ba86b5254632e42d386811f093dde088912698f72fc41d88bfc8a632dd460c8b1d173a06bc63d8b75173a306458e900116e23ddc2988ccd09420a6c5a5867d0d0a3fa44214f779a7a2e745ba8b711eee346a800cc1919132dc4462cd5b1912231263dcd7b0a4231ea7f4c7a928b13dde2918f769fc31b64a95893a9a0f0ec41d68d069fbf14ac7cd4fdd95162c74a958a9e9fb30a3c0fa4fcb9eca25327dfcf9518313eee19e87d883c307840f44fb78df22e3a48ec6ad0d4e24727d7c00706f6064a462c10f118906a616081a89f4f0d4c9df434d86160d327cac111118b231496286d684f31b1413c4a418c5e18e45204f8d91e6414ca1b4cdb8222336c4c04f818c721d727bfc0f104d13dee37c894c97c71294a3d8be29eef1294a564f73a3de411c0fe921a9ed325347acc6fb15912e265c488f29ea31bdc6a24f4d84fa012c93e4f4b8302036a0f0ceff03c20c4a799c6d30d661424174800695cb027405189ff15c93cbe897840f26b13cae2958ccc9e4b148c28d8d069e2f1c7c3ec4f158a2e407277ac51b0c913bb68798fdd03e6438208fc6fd023d3b560fd91fa96cb030ca5c49d196ca2742589cb130a2a2c0258cc62f16312e4631d8bdf172218dc2898b8090734d9441c477d8fd61c5c07495a0842303a41248264832306443be82109b132784579808f15112d9614f8b649a7734ec6b484251b1110d621a80da9d933a340a84ec58bce2e6a3f4d29f0fd1356658085e71ab10abe02482ae9a6318e46984b6585362d92577c63915dd329e56385e7194d3aee31d863715053adea3f847896a31be437d8b509d0b18ec31c8a7a9d0712cc8144b918c6e2e4273bc3af299539d641d847692a718bc4a94e63923e11e2230c4610e5934d614b937499ab129466a436b9a6a0daa3fbc6b70fed28ee25484a5147534b626893d92a8529465c28d2d011e29426c2cd85219932be08d895497431bec37b8cae8cdb2e843368b9a9c1b1e4c1ce859c9c0f18943138599088933768639001023a44a2116c0fb045a00b2572ccdd010603ec572802c9bff1a046c84df9893a55d25a9c63716a50c6e18d8df924b52d4e31d8b52972318ec5c84dfd874e377a4abc43b28a6255a6fcc20b025251026bac6f91ae9267635b93ee87ef426486883f7133937c61d892fd24b137562b380da86d30cac1b4832b02fe4ac26e0c0a700592f7e31d86371735032e2cd80ca920f06e427e91ce91d3) (ReplayFast.packedGroup 6 0x27fc2194545a84e0d5c0354503867a166c2cc84af921205b2256c43b273910d636a8b7f2a56146c2908bf88867190c74c862329ea10d2049c6fd087641e48fe81470aae024a1e7c2430daa0f3c2568b7f1fc22ef442a43cf8d6e1b7442a83cf2a5618dc79d8b58879f1b7442a8bc7177a2cfa121c08b026a37a41214383815250fa121c1350486143c66684b314c2145c1a6cc012a562e1a121c08b069a1b7442a87a929020e0c1218b5929de1c8a1c1c34d0dba2154a40880d01161c7c09a833d0daa190c93d8491079e15741c188dc879f1c7c19e87fb26b212cc300830b1ec50d36045871f067a1b541e7824306990f3e49d86d710b61cdc42a880d0c6e022c38f8135067a1b5432183cf24f61574248843311b9124638f833d06990e0e1c18b870a8a2e3a219c3831802151460543cf81161c7c09a8643258e0cf49ac8917094212cc2578b4b0cea0a5c3258a5b1d32188c3fe954d02d104d609a850304ed04d639a850f04ee06ac31b893b0db2215441385ad074e13dc13b81ab0c6e24ec36c8855104e16b4938858f183e162c98087350a1e14c40458c7b0922191441193b1067a333425b8c690d36070c0cc9431079e18a409a84331d05208e0158e72900f0f3c33c473584ee06ac78544ad8a42146c6454491975a1b14522431b91d23042165c4ad1111096e12d816c84f346bc0b34175912a2ed20abcc51190a14744268c328117178c045412d89aa134c0ba8dde811704b42d484910636022c0ab952b2aba06ac2bd82cb04f115ee19b821d11be49f4462807f014e1fb444b8ad71161055e36286d910ae1adc5ed863702ae2cfc3ae95251815055e36c885b0e6e21544138643294a055c92e864b0876128483c880708e5022e18d812d0b5212445da952b169a18dc3ae8d7d01162e22084c1ab02110c6e096857b0636208c12888a911761cd45328bf691771b1436c88550f5226044b88a6518c522a609686c50db2217c3c688550f6e55740d584910b52190c5178a21017254b2411c31b1046215436c86dd141a19fc342850f0c6e22a46e28c4490471dc46154807874e269a18dc12d0b52124449d86d910aa215c3db880717b60c6c64e86b71045201e49d86d910aa1dc45d3457b825a15eca958b4d16ce1cd45ac457b825a057c36c88550b5212445da857b0c6e201a2bdc7b717b60c6e18d8bc686d308741b444ad844a225a0afc6c5112a24ea0abc6d910aa54ac9fb86f9181504b62f1812c8293164c321875d0f0e10eca618c7120c6455410d802d029227fc2568c6c825b055c096863102bd055e0ab812d0af628342c786c50c62557c938457b917623ca0abc12d12762afa096c491025a191c4da86bf0af6307c537944318ba0acc0ab936f1229055e35f8c5d0566510c6588157122b24546bf4157867613ac78b8157026635ca2bdc9b5025a12444e98a790eba18dca93857b011529e64da8a658c6e022c4938dfd1939274e24886b712761b6431b88551e762f1c3ae8f0f181526d64da86371cd926d60968c1f13a6124460089b5182218dc3ae85131ef6302a4e9c6fd0922191c2a084eb0d3a1a643a789b4825b274c09682cb8c6e0b2a096c9d30d6e2cfc7f0863b10aa1ccc49386f9074e04b2525d52b1745274e4e98b3f0c7e505c6ff49d3aa5609e65a68b8704f227b24dac93b178e25c637d83b291e73e546224895aa562d32403c6b70e663c1c45081b516a11e1e05383bf11291d7621d91cb048e1ab41c1474f843a31644c98e7b0cf11ce642a87298d6e201a341c21d29c619541b44607875e3c522bdc6f9161d12462f18491001a140e0d5954e89230d1c248800d03561f6c6ff44918bd62a4a1a3c5e30c7a00340d58dfe801b0d1c0068d3c86e30b143034347801a0d1c31c8b7111e6042c534436f8be22b021a3c00d18310d161d884ec82bf1bdc045400d801a18dc09ed00117e9042662c92df11bd00360068109057e2dc4028813d16e218f449383a71bbe0b2c13e944d02bd0b2e49383a71bbe54ac7db808a827b18f435a8927074e0eb45f5813d0f0e253434186c30a1e306c72585031a2a302c2ae9277183d04f637c812d9bbe302a028cb7100a22dc431e95270259042609e8108835b164c453413d8c7a549c5b88927074e04f46ef8c9d02bf507c4a6413d8c7a2dc4096c92707622c0a084cb710c7a2f1c02886fb0117249c4da894c80a318f480d400d8212014400685eb04ee16a409e86c50db2215442f87a90f1a34140af81ad24fa237c0768297025a022c1b741ad8bd62cbc4b8873882bf1ad43ed8bba827b47845d5410980a2003413b8c2d0d8a17ac5e58f051a09014631e800d0bd6249c1d88dff2a4e18f42f582770b52292c3a7827d180100362f1800d154a1b1413b89d50b521ad436c88550f520144549952b130229ec574827d1e762ae2028c00d154a09dc56585a91d0a2a4c3ae827d0e6a2ae2006c5e3021218f409e8f0d035a06dc49388f3074e0ec41d683a90596057c55986c5254e1b6437c86fb00b2214c3d98051001a2c0c6ef8a051609057e4eb89cf1bbe4a9c37c89d8827b09dc08485a9154609dc4e9863d2a564a9c2de8a790df62b3413e8ab4821309dc31e86d5151a2994953408b86822d6a006c6c50db2217c3c6885d0ef6216c39b88550f521dbc0848ac306e200343948347068a4bc409e815f0116)))) (q (q (ReplayFast.packedGroup 6 0x186430f8399070e04fc21980db124a235c2e8820b037e1c7c13b812f9aea04bc6138b5516262dfc48b891e96ab35d40978c27164e245c48f8b9b170a2dec7fa8b8c923f0a6c9364917965a3aa4a168b3c8c33240430c83990b261b441118225057e552c5cc8353066a1bf406180c7122e1c34359891f272212bc2db4917818e030c48082bf04762e641a98335070e1c6434d86bf16aa4b640a88917005215c42228fdf107628ec1c58eeb08f52d5619a909516a33bac0b64917837e1afc06380c302a200a4222891716a22dc45aa86c11c412d565a886bf13d21d443988fbf1ab52d460df86bf16990e662c986d1057e552c5cc83870dfa55245e683990876154435981bf001a2d363bb8b3b9c422cce3a88b2c873313645cc814b0da20afc2c98bcd2a922404111823b2a960d4c19a83870dfa154c35987130e1a06fc1c58eeb073211dc00687771c4238dc71c906b165a114c6b34b2fa84e0e2a596cb1b1d522e6a04bc017012e1c04495806f018e03cc97c8caa963f18eca594ad39a4a296a210c5dd0536074c210944a85b70a6c0d7824105b649524e1c9c315a60a6c5b04b0d963e3c92352cbeb0e4631fa172c6a50d62219c172850c96130c14366830e95f3347c8074ad798aa0452398c1570e612b360cd957683af09bc0f881d6958b1d2c9ad84ff0b5e17ea560c70f08f52afe55694bf160d2646596899117a606bc5b04ab98a12142c26c92ae956b1c7484a4a798a5e01cc03880c30026046a3cecb8127a62fea333c04d009633e22abc05b0b5112b635f934b0359118682190490a7e3fe21fdca7907c60fec803445d8c6e118221ac09306721bfc321843b095a47f42ab869b0d5a160421a41798b1e18bc9348179101e20443ce875b251a199c22e44df8c9a137a3aac6bb22790c261848cfe896b12d43aa8f9e9547148428d8af8952f19a48c24a93a2663fbc5498e9d1fd52a4e7f78fd094f7463484391870956462253cd1ab07e24012537c0d928c9299668d8d0719f9292e41891a4948b53cc955825e9477004c6854a35923e1112517c0e91efe01ca513c0e902d9288e869900b023a44c208aca37022a2fa2424c01305862122510c4a519ad197e24b865e941b4a5477292f305f127c62fd85d90719274e214959c93870a7c14e8a82936b289c8a749a79dfe4d7c195499b8fe600b44ae839112e1261651d8a3492f71bfc34947bf8da61efa4baca9d13c23014580497185863a024abc6f91ad5135e26b84f492774c6c0b349158d762a6a484c6b90d762fea479d3e719c523a62f389e091bb1adc60148bba5a2058a458c111160122a65c2811113d5225e0d99556912b3c4434689f4870f1c041c34889983e06cc44448918c86255a444cc1f036a2a1a3fec10b13d51f56618853906d60f1467d84bb248d1efe161945c8ea734644ba47358976447a315d38908bd0e1e15f8353066a0e1a306c70f0e2e0e3a1d2c4390749181e1d7856a89cf0afc62c42ad8d0e1a2402c84e70bca0ab22b5c4a90f7d15166a383b11ac50f3e3218db908760f3a068c7d501a106b637e81ac8a8355e44bd94248a6703cc23d40578dfa015a291c0a302d90efe05383bf13e11246a628c1e86370d4c4cc42efa89a552c64e41759a720f2a0afc08b1bd2057c426831a82bf016c15482ef02be1b541868175096629843008b6b0bc6145ca5b921c859702946e441758bc6057c177850f0b121c442c1808b00b616a43218491059635e40ba856b0b2610d40b6846b15890c6e18d82ee892329845b5899b0bd254aa165c0a51ad905d60af856b0ad2016c2d48dc30a82022c165817485df022c6f4815f05de149424842ef85de124636a805b16190bbe36a805b061a057c2d4849114c218042f18dc30dba215440082a9243a06fc8f882ef0c0e52dc51142cb8fda0b2c0a18e54892314ac0af44358c8611dc311886f013e151a1eac14325610b2e07d8735017a0b2a1e7cdf90c45057e2f1815e876710e4016415f811637a40af434da79238ea0afc05b0daa0d3431b830902be18047e5415f909a057a1a6c15f109a0c6e2918a6082bf016c2d4808b086a18dc0af831b0c6e10d436e88550d6e549c399867f07a90c6e31b805b0daa10d436e885506121adc18d87330a723d7a18dc6dd10aa1adc3998f07124e3d7c7b28041082a103c3a942ef85524f345ae860d152d057e0af809328461bec5e3952b16b1024e19c84ad0d5a024a15ec8cf0579055e28d948c80b7178c02d4135a63e0e2202dc135011637a436a81570e3e016c04586bf026a1bd4248415781160cf409a805b1a723dd426882ef0c86055c85c83bb0fda0b2c68a898506aa0c6c14689c302cd0c6ea0d80fa82af04d402d86bf01160cf4177815710aa209c32184d10daa0c6c1d3928d0b160d34367853308d605b21a6c33d109a17e40b68167125606e44aa42ef826a0c6c0ab83a710aa209c4638a4b183d05d60ba86c505dd0c6e85c805a85df32741d941578dba1b643628156848718ac427405b811604d46f482ef0486022c05a920b00b618c418d405b811602d460f94432a562e0c02d8b54863705d418d8d4906990bbe1e781bf026a190c37e808b0daa0bbc34c85930a060df41aa88911fb90bbe09a86430a8a21ec1774735a2e23a64112802c8a8b0f3c36a8243026a022c19e830b0a8a46742fd8c9f0daf) (q (ReplayFast.packedGroup 6 0x163c31a82b5041a1c8c6f387b10f5a1e9c01f813b0ec24e144a482410c1e184418c80e102b6115413f848b02e64da229eca6f27d203d44ca853d281114ce495807328ee14ca4e1c6370bce06cc9c485ac8f1717ac3c549a7aada1a1c35149918bba48724bad10b0dd2447a4b0c7a91a0922366ee8f9907ca3e1a06fc30f1881024606f8091111925763bb893b811623e2492d3f513e5247e8dc91b107ca403a48bc33b00ad242623192a091d318dc35b8f0e91c7027c02d4295a7ce0a5245dc1110b5522d65368a59084a290a456c357131922a65948a8d14ea06d455648a78ea22c745ce81af1831224633c876690f7149ca7c48158ada367a401c9ff29c51136077844c8aa315442db47df8b2624da116c335042e0d541974221983e2dc49fc40a589c210ec32184771abe224405280fb045a08848aa416b835605aa242c4c909091f563ea863718311f5631b8c8882d70cfc054816b0af11d060728e79006a1d023e8cc5b0c9a31723e5c0a304c91eae82681f7243d1e16a69904c8ec74a3c517475f8d761eaa092c6370366049434588ac8d0b06cc72f882f0f120b343459466876b06cc14f86371e0e1e12131d43b0ea21d8c3e882a913861d7c3ea85fb0c0216bc0df830f23ba26441ba87c90f961ea442b86d90d0a098c81a8123059e3062131c3dd081a20c48ee92152432485c02083b509fe0e4c85287dd04c6010a3eac9c30fa20aa4187921c8ebf270c3b187d10dba217c3c6875f06ea26423afc9c3037e1d7a3e8cb710ec51f1e7628a888f8323a4533475f85521d7a3b1c2a9037e2744599875f861e4772248d46709211cc65448b23158e2ccc9ea8a9c8e2f229c49142158e2e1c3c30682150711041e52089f7102e284a064c0c90302041c0164459864e4efa215d3ff0855113623891db1c21034629d844c807b408c01e845901a1049e3b181268e5b4f2407c46f181fe4ef236bc6b71cb11b467228e410e310b6614d81b105b1131614d81b10bce13120b5c16b04164cba309c147043a184a361c9611d4a00b2270c14509c242fa049c093016918664eb810b1529185e38092e925d918563c6877506ea34d40b1461384ae1f422d5c6b9148d020619d8c59043a2d6c12388c5065e126c94480808a930cec322821d16b6091c24d86132512301a281c64518b20874357828c8a03042c45d8fa289f30b449bf87af0b561dcc55e425b98d2096c49d81c284b7096c0df443390f627fa083c6ad0d5e041a1ccc6b712110d2e361875f26e50b7e16f8af886370c6c1a5900b07ce40321a5c3eb07de470a18dd1b5200e0ff48db42df85be0fc41f4900a85bf46d41ff900684471f3403f93fa83ff027c05a412f91522cf204fc12f16e2027caa583870bf606fc8ba809f066a240411282bf134e0d4c3e386d3025e552c0df82770c860e1c04f85fb03fe4dbc19a8b711202089415f89a706a60c4437e836d06360e048bf8b7123522dc416a827b04460d2c0bd91c9231e13f40f88dc51546471a111cb7105aa1f049ca81d7231d07fe0978b711d6504be04f954b070e04bc2ec85fb02bb06fc5998edc825f0cd44808225057e027c4d3945b0416552c1a983870dfa1b4c9378301023205740ff86430c2e176435988d709f21404897812e83ff2e641a983351202089415f809f134e1b4c180815d25b20464937945b04760e1c37e936f03fe188446b895d09f205b469c886905bd07fe19a8901044a0afc04f89a728b61bf438c838126de2e641a986d30602057496c811924de088c11d838703fe235c4ae84f90c4634e432f91d705bf03a402584170fa907fe5cc8353066a240411282bf013e269c369830125b2082caa5838705aa140c37885d90bf606fc09793d9144e33ec25d81ff1a9905761a983351202089415f809f134e1b4c18083872a92235426c86210bb217ec2a984fd1b8a1ddc86b409f92020afc11d954b06a60cd40ae809f05be1c4c38687df165e06fc4ff827707163bac07a847685bf1bf4aa58593013e05741cc8901044a06fc13b864320c61b4415f86b304762e641a98335121606fc13b810516e21b4469c92d902a2120c18080c30b860b7c285835112a9027e5cc82bf0dfa164c368809f0e1a1acc0ae870f0fbe0e1c1cc8d752a960d4c21992d909060c042e1934517be1cb440188d717be06fc2638d750eee142c287897509d2245c6ac90ec88672e6415f86fd0b261c340ae870f0fbe2404112823b066a04fc4ff816d0132257204fc5930da2240404f85d10866238c30a85c688670e1caa5809f1cca10cc0df8e86886750b4596409f866a0d4c5cc954b165e05741cc85930da2240411282bf04760e1c37e809f25b205442db8301002600a43598bc90e261ddc3ef85c31c81027e19a83531202027c5a88a5a813f0cd41a9954b165e05742c982bf047610cc32190630dae425404f88b508ed10ce1c383990b26240410582bf2a961bf446b812e82bb2404111954b06a60cd430c82ab0716107c1cc85930da22e6409482bf2a960d4c1c386fd0e1a1c7c35984c708664b648ac81c902ba2dc4398885510b620341a48549171e2c3c8f18c0a8e631b74460873082bb164c37e88c10eee057440a854882bb2e346048a590c76042ca1c815c902b20543ba880f259e057450189eb27522782219cb99057e1bf42c986d1120208ec38f82232a96) (ReplayFast.packedGroup 6 0x29ec8824421a5ba39ac0d0871d026e06fc210837b0b2a03a440c841320d606fc223844da1d643a487184ab21c9111e59481d32185108696e83350d96081c19683e18372563428542e18b720a0480b8a92840f1ac416393bc834316d40d0828f0ecd060e00d94eb0d8105d626e84f282730cd49588447065d02ae05580ad017204e2059c4dd16f9026687c90fb07e643d204bc1b30c7a0ec427c401b803602cc103809701321af4735833d0d961c746788ceb04f253e47b392dd09b6059c0bf93bd0a1613442a681750c6a53541aa883b07c1026638e86cb012e13a473592dd067a1d946788ceb0d7a4254a1385b90132059608d8a928133009c009802912724e6c4858167037240b204bc71d19e2025c19e8ceb1525025e38e8cf129d60f1419e8e6b25ba09e430790950c66025c25d93c507c205940d98d1a812f39ac96e81b901321c74365818319e21af41bd809705b2046c10785ce82cb059444883c514ca45ba0b2c3c5203e47d40338a6481331c743658cf129d60f1496e86ad0d4e4b849de809902ca4ec425d80e907c2346c0d98a8c85b303fc7a441838e3a33c436582d903062a4c55c807283071b2c2c993190dfa4b7435e81830de21aca16cc6fd013244ba103c01b0166081c6c392dd0e3a1b2c3318dc50ba218dc0d982d9187e30dc08783b115a21a444e142d99b8a357438e86cb0cc6174408782b3036618dc4e1932907621eb43ac85a71a7e1a1c16c93c70ebe2dda16cc9c3076234cc54a88a4840f02cc16885cd0e3a1b2c33185d125ba1af46e28b93040e53546298d831aaa320431794cc840f1bd464081b30c6e1242059c71d0d96198c96e86bd05b22ad41038c1305c2173437a8c1f178a131459c805f24fe25ec48880a91a4602ca170c2d90e3a1b2c33182071b8a2ff46098bf105c214545848c1085c30ec438e86cb0cc60b6455a85d127be210c1708a5708422be46084421ab263e02170c819082633345b784a718210b6638e8cf1067a0b6468d806705c233ac2268421199a41942548c10889b14646e28bfa884339ac19e8ceb1a36019c38e86bd1626017c72e81bf166e11c480f829b1f9a40ec11b9037050240ca170c6cb0cc633c468d94eb17de0f145fd84a50a320eac82a883116dd0b6638e86cb0cc610841708b0919e253ac1e284bb0e762f8c16c8ae1248d0b8638e86cb0cc633c421094eb078a2f7417080670a320ebc82a8831161215ac60844218e3a1b2c3318b090e3a33c419e8ceb0b9a307c35e8c111b8a1cec589805f037e2fac03384a9203e121444b42e1a9d62fb216cccf1089e0eb4a7584bb078a491a00dc01b0b5e0b4638e82078d96389204cc569067a333498e943f097e0264226418389ba1c7496e811b284e060a00dc2d910ee006c96e8dc50842174438e86bd040e2e72089c2b30d8e1ecc39582e1098e044c28442078b1a06cc41e8207105e2d143c4810f0e460b445a086f51685108696e81af084218ec3bf945905a61a3c34585d125ba043c6c88c3c8eff1eb43ac92ad0842315a25ad0f920d643dc84990f4803721dc6e285d105b2006c103871d0d7a356c48b810f096a362a3b2d1a30ec913a638e92dd0d7a017c2e6927f12f6348c003401ba5ba315c2d792dd0b1a20f4412875709d244bc2b18de9278e31746258c390fa2006a274d2dd18a2163441e882d0ee63114087851509d21a44452420783a60acc363858d036620f4412882f0f661dfc3c482e1040e0474994481f81d2207c134489f804e004c966889e94af39ac1bd8a572762071c5494b1399d616c257cc71d0d962c2433142d996262be460f85cd0b5e2ad438e86cb0cc6174496e8bb517ea074c16c8c11094e481425d84052866480c8138c1896272be460f871d0d96198c2e892dd176a0b6460885151b8a300216cd3c718320b6459f4b09867a4b746668167106206e45494af98c9a16bc3018657156a4b748c081d317692ad696e828f25562ad21d2c3b707492b9687190eb07e643a2236c46d09752b4e45493ba95a30ec4a608344958f2c248a349158d6e245255ed527183d2ade2f18d8e8b2b2adc68981fd03ee4362066c0cd0b2a522a551c2df15cd2a5628a8d2a9503527c5404a8da2e63ff409190c09513206427b47f78e0a1fdc3c4955894db043c2d54a6787625542168c2d10d2237c252ccc1f16e242da02bc33f00ad291e35a84a7299219fc5a54a4596e21b62520c303032527360d78816923f01643518d1a9123147c28c8d528c331864086810f139917be28b8eca87f70fec48f43df8bde3e7a01ec3df00791d060fe8740847708ec44847cb867e1f2a30bc6ff0c2d28be081908494274a5c5224523867e148a48ec5e321951a86350891c887b134c21e40b181de02c24fdc701272d194e329906e93ef4c6c9db81c293e71914572491d8d3224724f5c63b1b25032e2c980ca887b00a421e49d187ba343a4a4c09f179d240e1d885aa90cb0ad448186fb2542219440b8619270a05aa3d8c63b13f518d637a8d1a8c671c742968ad2847f132411f943c8c1f24f484a40978dfa1bfc04b94208b23107c3cf4549835618520ebc03515a2075a245c63b102d006e2c8801a890b18c42f68e76810302042a4445186be139a1b4c801101a121218cc33706d109063198f70817f02fc737845113e9083631b8d3082e718fca27415b836a))) (q (ReplayFast.packedGroup 6 0x1ab426d83cb002a079c985865d0c96186440c93eb21821364358801115ce0f441d389d713ba27644f48b31113202043a78ca280c7018c03693d9160501b696e94eb0c322a9c5748afb078a2b7431e8e310f1d018e57a871d0d96198c2e892dd15de043c03189031559018e4f189810f5a1ebc3ac8773163a4964346834480c3006c030871d0d96198c5848b1480c3016438e86cb0cc6174400d92dd0d7a15cc0308dc500c61734a6a8b1908c6324ca518afb15fe2aeca63886514f9018e6e280630a2a2c0a031c063094e2bd2031c71d15de4b74678806d021e018c5578b1715e20acc1d88f6a80c7043c36592dd0112157403189410a0d018e087806309e22afa031c063154901b66e28b0280c3006c030806d15ce147c2b9871d0d96198ca7583c515ba2ba425184bb16dd01b6030833d00362b9c28f8b130ae6016438e92dd0d7a1734a6a805f29ca324c48494eb11662bfc57d88b71576056c53e4061867a006c573851f162615cc02c871d25ba1af408780610b9a535402f94e519262422030c061021e138c573851f25ba2a941598add1ed5018ea5f8aea80c3043c573851f0ae6113c251873480b32a7c00dce6b0e3a4b7435e801b00c21b2433185f709b60164031806d127a51dc495807300e24a3c5449025018a030c06380150026046c816809718221cec04c80f706ee4bec07a8d4f0d660c8c12f40f7a736263411c40f5a5f61acc1648323145e426c43089e4813313642db8beb10c2181c4fc40978e3a292c331406d80da378c360809700ce01b46f18fe50a32300204bc71d0d92198c2fb8bea81031c7436486630bee4b7435e82d9023621c406180d720ae160a036cc1100c61adc96e86c90e3a198c2fb806d0d5a164c3ef92e1277a307c2ae81750dee1cec0f7406d98224b74364871d0cc617dc35e8beb00ce147c2d880b3095241943b6816480c74b7438e86c90cc617dc0368d1b00ce02040318fe48103147c28c8c111bc62fea036cd1b127a51dc0398071251e2a2481280c5002a23e45fd8ae503ce146404c81f122090166030871d0d92198c2fb801b25ba016468d806300da24f4a3b807300e24a3c81280c5002a2b940f3809903e2441488083f3220501b654980630e3a1b2433185f71a364b7435e81b91b8a0f4403680810d2606fc2c4858510e2004c16c91530b82107403389e91fa5020696e871d0d92198c0318dc50bee1af41e88d1b010221c49d88a3b05b21d4c2e091d90b29020668d930f09ba046c3b6831a80db17dc68d83c500da12ec66a80671fc501b636485f70d7a01b41e888710ad202cc3a993b1097e170407a859480db160ca88811b09ba4c1a031cdc511f1016600d8dc50d820184364871d0cc617dc0d98059251e430202cc06100b2368c35140598d921c7433185f70ba2019c02c8c4e80c353ac0c182d10e3a04dc00d92dd049e06e403080e91032104c03682d10e3a04dc0308413103203a496e824f0372020400d8183012e1aa437f928700c6061c858406381721c740318249071501b6103906a80c703a40dc871d0172025c1c5834f04d5018673592dd049e06e4040801b03061b2c35e83d1020201840df859506f6509c776811b004e004c01480f709ba03fc9f186b3218616741708603031e018c036942b0839018e7e781f32179018635e8e6b25ba1b2c127818300360f4408081b901021c7416880b900c60dec0308eeb1c3e021c77690c302de04ac1708315217505be0b793ad0f5e1da40d0816314d5068615a81d329d2315a030d2dd0d7a1b2c1e8810100c2430c095816f995a074c2eb8c248257211c5e24061a5ba1af436583d1020206e41cc80612186306c09581d3176504ae37d8c1b03a627bc45781f308b9018696e871d0d7a1b2c1e88101026e4eb403086fb0d45018e1c581a1038d01860dc80611faa22bc53181d3141101860dc87af0ee61eb439b906b00ee17441ee8063218607cc0fb80610942101409581d314120fb42dd867a825706e45318c5307da1bcc6c2867b039e4ec402a816f02350186861806300c2013c20b83a7039a298c6aa8c5307da26d427681cf039604aa0e6c06300c2013c0e881d3039a282461e83ed136a13b4095c481099604ac85d424f849e2a4a170cfd703e6436a127c01b03061c7416881370d964b740748819082641ac1f085090d52025c103c1bf05c2108204bd06b0462284c25a8447012e074c4f785d71411068601393b103d61652040c01b03060b441aa820725ba39ac0d083350e3a04dc36586bd09b60f84116808106f60d5c7d8824f11be165444f80e91032104c0e393bd065a0e842854081866a1b2c96e86bd0101025e5268a631416280415980970d2628fa223c3ed1b0a424c4da4207a5ba39ac0d0871d026e1b2c0df820706f616540748819082641ac22383e105c1111e0df842193d21132196d06b08ea345c51f82e187da21846c284ab1369081e38e92dd066a1f14103832d0ece06e459782e10715081e96e86cb040d0d5696e83350036060c16886cb0d7a10841aa80818f8a020426d889f277a1ac426c832d25b2320a1aac01b05a21c7409b81831cd6108496e81a1066a1b2c35e837b06ae0d54223824fa762071c38093bd0a161ac426c8483257646f474781c3049e011420b84950b02495a223c2310b2a237c07488190826195c25a90ef03e2) (q (ReplayFast.packedGroup 6 0x12ec3008c5501fe03da06acde31b8a0b04161805310fa0afc35780b30da602e426885270a5205b43f18adf0202035426a8f430fe5035616082c300a621f415f86af0da602e40b687e30a1e149c29480b309a22b7c08081ab074e12ec15f8c99268a035467d89b50256041a06ac2b101a904ae64c812a820332641d38cf90c8e11b40069345026d014e1d382c305820afc35780b30da602e42688de3020201341e0804b0cce3714294846d02da4d14029800d0fc62b7c5d0813799f626d4521812b94be22d43cf410189a24d2a07fc333281e4e945e040f795c617e468e40f5810a0eca06acb71001a253436e81ab1f8e1f6a059c0b301ee148c268934b1bc653ac07f8101009a011427b87970a1e06ac15f812b01aa2dc407a412b8976219c12e80228203191405986af01ee005c268934b01fe53ac15f85231bc60034080809b0f6a012c3cb80d50256188c25e83f6825753fc81482e48227189461486288203134407b934b01660afc291800d01fe53ac6f180b90d7e4f6427a80d5008e040432282690dfa0e0425d860118a904066f194eb0c8a02e408940ff816653ac15f80f70a4600446f182c305821abc32286d301721f8c5e88ddf16561e44a0288c904d2222c39040f781660b0c16086af0c8a02e426880f7149e42e443e8629043203fc4a3888124020b0c15f905d17ce0d9207fc0b305820b0c05c864501ee293c01690b929d61abc43e862301fe13546f182bf001a10f406a86450256047c87382df06361ba4080412ba66231da08fc92b1efe01ba089c6fd0d7e0c5a080c00d19364d143258da719f6286c73740ff87721e5a07ac0f501a903de05982c1038503d636e88550f521a92059cdc501ea34542948527016503d66e295451a2a149c07a8013022e17fc571807112a903d629395451bc61bf446b859b1a2a134407a81ab03864a3c026934b280a2b8c2ff809f0b16327425d80231a36268c6c840f5aa8a378c68a86450da602e426886bf149e047c9a585ff15c6037e13b8cfb09764712059c5ff016503566868be918fa116c51b40b3861e2b8c8ce4021822e1b4c43d81170da6008429494f88043004c010802901aa01c49d8811709a21afc36980b3061e25643df81930e2e17048c98d95233a45b42d18d1a81ab045c16180290026008401380b909a21afc06f8971133613cc294830f016625646e683272af1026604c8013022e01c4a7580d481bf009ca84864712f902ae04c81170026031c055900900de035650d8954815712540638c0d12e202641c886d301561af429488488157004c04c806f061e2b5c5b8919c81333034293852f08120264187919d16e21ddc86440998da6137408b850d01aa3034204840308164ec41d3827101be25c40a6854f0ada14bc28781810132045c1618013004e1b4c0628359060208ac0f28283015611dc46885d90c5a190c5d4908d0cd902664b8854f0ada14bc295850f0302045c15d80990bb2255204cc971029a04a408b802701ea02642c982268133482c07b84770c5a2ea43bb8b331c06026207bc0ed12aa33745b887770e622ccc4c440f58042009c05c86470142052467c40df81aa1b4c26e81170a1a3034204840b0a5e143c4b881810586009c99183531202027c180828904520bbc4aa8b711cca35644a98d270f8103562938c0c8167045c16180270da6037c78e409997fe323c2458b84812f3b6c6e64089809a011420b40819c5638b438c406d802a0c2a031cac501f10186a7992ab04c1016606293e48037147c031401580360164030801480c712a42be40159b8a186400a806d13ae2774040806315cd020628c83af222d018e96e806d139e0acc4ee80631b8a275c30c8637172602244ed406d80c64b7438e86cb0cc6371430c85d100da020404b8afd154e2bec7cf87ad0f4e1d6404c8a7d0c7e561204ccdc525ba2a9c1598afb15fa163445b88b3089e1c74365866312f62bdc37c872b022607542fe83dd099a06dc3154097810201b403192dd1b8a186404b897b01322ab458383df297e14645888b9315cd0266031897b25ba371430c83af15ce18dc5c980990566022458a409995521be42648aab0a2a427204bd2dd163a025c5698aae812f0acc59095831515022628a8e3f25410206036806325ba1c746e2861919e22b9c0408519075e38fc55683df160e25ec75d94cc8103018c96e8dc50c321aec5538afb1f3e18dc3c4808112f63d8457b408195f606fc53e81b5218101b600a80630e3a1b2c3318dc50c32174488b8e3300da33c4573851915f644b43498a7c80db4b7438e86cb0cc6018c6e28619002a38cc88b85d100da14540408ebb0b55020605c897b0c8e025c98e84c919b62aaa036cdc501650056735806325ba1c7436586631b8a18642e886bd074e20641e8801500da020404c808901672bf45538afb1f3e29743d640898112025a04cc1b909b242fc6cd8871259a02ca04bcb07155244b41598a7f18f202e43238515263a2c12044c1b909922cc466d8aad154244b4920813914ea087455840818d76273c4eb89dd13be0acc363858d225a272c4bd89d90df208fa036c71d0d96198c40c8a92802b1c74365866310322a4c96e871d0d96198c6e28cf107c2186426d83cb00962b9c40c80151fa221841f790ce802b4b74031871d0d96198c6e28cf11476046c06a80d7277a) (ReplayFast.packedGroup 6 0x41fc2dd907a823f1c6c5a38101921a044c19c811f021e040449485191b5a333c497411f867201dc03d94eb1286236408f892c825727ac31d926a823f1e543dd813b13d5045e99f86168227091498e401b8036271c083c52d002903de322821d100d006e00d80f7138e041c08980150a52260a08ac52f0029044e00a850f00f201f450e8dad10221d84089810d10fe045447b85cd183e37b44824115802a143c03e80790ffe0eac29788f4822701f403c92e51439041e00a871d0d7a01dc47f852912d609140878101125e0e1c48c85011242223a080c7b90f2903de00d89a1130e005428785291822354c0878dac8037271c00d824513f5006e49f80150e3a1af403c8077020209147dd80f7182221fc29788f5021a006c72d816081ef01e403b807b0f2a1eec3de875b0ed235bc4498dd912de18ec07b4101802a04042948d528203005408087950f761d6c6ec85290f2a4e1437d807900f6256c4b786d712f618ec4724101802a14a447d40f7910e25ec43c40398daa016c0af80e30072040431e80cd00b603dc0af810716be2d245b686c50bd21b6442d8737144219f414f8a80820f041c080c0cd01ee057c0808b6916862dcca8086c50a3a1b6442e877b144215f2080c0e302be016c36a803881c703dc0af81011aa6303c0718cf7041a17a42f7410181ee298408985130bd20ebc080411381ee057c0838cf5186a14749308855186a2fb44b08ae8820f041c2f488b8820f03dc53041018c6e3b2a07fd25b05ba0d0c3d040f781ee4f64071c0e318a236c462240e38aae03fc31e80cd01c6354c5c385e3148e4a9caae829712ce3072071c63d0762038a07fcc111b62300207bc63702be04f2071c5e3124d037e5b885210db9035636a8262819b033411888a6819b2dc431f8dfe81930d641ad40958c762cda023c6bb1d4100f602981c28073032400482311b8a0c348649089007246540239197090e0e5c01e853b120e377c04a9199080e0f1a04ac0e308a610ac04a403d80124f640378de3061a43240649089232a011c8cb80cd072e121c01c8e970462138c01e84bb2332038c22980950e961d1c9ad879907a60f6c21683e90c0616a46a1899d1a7500f68448455007a466498481511ff634f40458a42819b0c34a84919308aa34f4045951e808f00246e2830d0192465484493d909c6033402380292a1240a48c9803d2331011e00493d91b8a033418684d109ea1e4c43e9285008e439c51c40cd861a241c6ef8d2d0f2621f402383c681930024186806f27b200243da80c91b2a346c045811481931ed4a8488730186046c1e3406f8172059c26884f50192135400b802927b2378c00481b90d7e01bc3678be503024bb44cf81470ae2036449180cc80df4f6406480b9002e01bca758009037217e4571895480df01bc075816c819337a426884f527b2148c1e440ab93fa098204cd3e104d1014e01580218c8a166c10d81128013134405980530012008442685270f2e0ee404c86ff0896001c3698509009a1b4c08b810105d22832010c6bf09a21b4c059805300120084a7580ab15c617fc947838c8157208c3f440218042026635f86d30012134494f804ba806070a010c00929d602cc2688021009613d2010c00909a24a3c0c9802105ce548427a402180121344059805329d60084014928f00561bfc35387090e021b4c05c85cf0d2e54741328de309ea26fc0c280ff17c9008626894030d4e1afc85c804b27363d6c01085251e660352025c6ff0d4e1b4c06382130326012c17382ed1941012e30085ca80431bfc369939b1eb6495c7748be5251e03fa004d3d92172002407b8de329d6014c36984d128ee008402582771a82235c50d8cfb013212ec17692388133334c28488f12242419c08e913e8097041c01081e301ee0024a3b80b929d6134435f864726961354527802d022e02ac02580a9013102ae3238053016602e435f81931b9a26a41bc8fa71761008608380f7001251dca7580b900a6378c36984d10d7e0084323934b149e02ac0c987bf0fa502ae05c8647149e1b4c6a0837d188e1f4a025c2691a820e02010ca1b01bd002607b810729d6014c6f184d10d7e002431687090c8e235c74484f509e611b42c583c9074e011c287830f143648e467d86dd10aa209c62a85a51a35002685c80b9149e041c02994eb0da6134435f800904d224ac02580ab0e0e3a243e983c915220082055ceb10e31002605c8a4f0d7e047c49589bf01561c640c9800905ce001a055c107049606a44df804b01da24ac07b805329d61b4c26886bf0e0e235c74487d30792045c23780a9025602ac09b80c91f06172209bc0530e0e334c46b40ab8156127a095c5c5026d047e05c80f7020e378ca7580b30d7e0c5c5df82810e021502083d4eb0bfe53ac02980b30da602e426886bf0256191c85c934b09aa047c08388d71352167477c81a3177e0984237813707020dfc8594137861e07d45514107a9d62b8c083412ba9d6014c05986d309a21afc571810711ae383427a410781721344384838d09ea011c08f4023804626b457341018dfe03fc1cd929c81ff064c0e3800681ef53ac30040d583264bcc0374053a1720b0c160805301aa01fc01683bb0772378c07b9545104609dc25d860119f6286c8e240f7a9d6014c16082c301aa01fc0168de3077224ac1dd80b3061e))))) (q (q (q (ReplayFast.packedGroup 6 0x40ba0b2cd9700223c9c11886bd0d7e080c3f38e650e7e19bc3a48b7116362c041d8880b15e6109c4f080a91bf5046601b80351d9903c644680f1228a372a078c3e307e2371a05bc6bd140d013e0da8c16802308d42d786bd0492092c129801101e202dc27e860107ba1024207804f1d163a8c74d8eaf1d563a7c13d817b091a039c93193db02c902de0788011046e091412486950496046416a82350b5e1a6435e869b261e522c30083dd049e3a1c745818b03e6076c05b88351d45093e7a1888b037d03c61248695046a1a642e5401184921a5411a86990b96093c12282490d2a092c08c82350d321a6c985930f050e522c12e80f1252a004480b425d9bae54cc6d04253846e0dec74a424b8492091411b82350d2a1a7417e837b2a61092611b82350b5e1a6c12485c304963e6c74a837b04a63a8c75a8e491d3609fc0bb953b07ba10242078e9f1d56039c00d4253846a1a6c7cd824f929e36aa125c24505e61c5411b870d05da0e22124ceb30d7a09141248b7105da08d434c86bf0d3639946ac86591f36043c8c5850f093a092c0df8b331d0d092e35f86bd048a2dc46ac8e65003208dc34e871511162f448508ca7056a4c0c41f8f6b0b3e35a2124c7150e1a1af435f87131ec62dc47328d59021e0202122c6bd06163a5211fcc57114e08e6aae8c18846f1af41878e94846b1af42fd86bd0bb23aca0aec6bd02b908be3268d8a845735946c14229a9c2081a10cc6bd037e1afc1858dbf1d8e45e459988a903e6016c57d8c731535084e10c93e70fdd083632380a9086e0edc23c420795ce247c5f541f58a921d520f8cac70dd502fe2c780be8147027405184e7057e0d7c6de8993028603ea07bc0f70b26264a0f7c147045a26ec15d40e181c208f4150408580aa21543d480950e462d4a041c083010a21ba0f4c2c514a507966088ca3041a3322071c0e30c39078e38187290c762e020eac637034907463ea894c839f228439941cd8d6a48d439941cb9a122b9a089c3bd0226286485241a58d6a06920dbc00d03561ea435a87330fb61c8c5c541a9944a00b20d2c65100a9068e1ce8e6283431b5459a419b99be400a0c3c0551aa100860108054830b1ad4a9241838c7627320a2c83d1f5205120bad2a10d2236a204ac637012905be02a88550d6a037e39986f9023d01560b78de302de002406f805482df2dc436e851b1802356c522867f0d462c0a066c6a3180101566bd80cd172d006e00d805482cb006ca17415ba8222d9c14f8a8a82a3002429c41458d4606cca484061a52e018209ec9ff10060a2ca97413b8366299a09ccf970bce18dc0d98f070f91047e08f8d6a826f46b4095c10f12ed047e6058b0f0d461a1c3458e16822f045c11b823d1e11045e75e82351d81044e1de8cb5046e4772081c10303ee080c90441039daa4882080cb710eed023e074833b127a4a3c306826880fb22c454e407b892a3d2a03cc6430dfa10ec4268ddf09c2134c8a083bb1a960f3c1fa86c3034a455203bcbf31406023c59e401b803626bc46591e11219008642a86b51e1d006e010801b128a2b0c3b487cf1f2e232a010c0211145010e35b914a8043271c00d80430042251403c88e700ee01ec476890d0d7604aa03cc079004202d421a8945134a23b403e807700f627ac3cd876b020501e601088ed127e01e403d890d1846232a03ac4671c2100ae6a9810f1821008648980a9004201e403e802b1349008601089a500ea02a408084a712d1040619f86bd00f201f403d916322b6094c125861f0fb245748b3866922c21b9c8b2407590d23c6a010c1010e1e008403a89a50282051408981470152045a089c09d0146032c31186290436151c15e41039b4a25a206bc0cb239501d64d280a900f201f4015c07712d253ac4cb89831b4a312450e40218152230c08980210202230c383870f014602a401588cf057a10fc065819b2af500ae08088c3015200ac38388c3260a1af43658ed10a1a28d406b91b2805702a402980a300ea04fc0a18fc300590086080870f00ea047c01180211349008e04e80a30152184c09f8143043a237c4018053019623ca010c0750202047c46188690e1e027405180a9067e008c01088690e1e00a4220839b06ca04dc1258e7d0dca207c20b40238202047c434870f067e26fc081802b005216642208365260a04dc30f8139125607a42fe8022827342ac37386e512563fca09bd3e91761040e03a8101023e230c434870f014602a4010c1031762008415e8a6f0889008604e80a9004224c40a0843f08664a22081c70701460cfc35e821b04960864310802d2676499c08186b30dbe1b3436486e30dc216d48fc92990ae9047e46180a9022726944b48113027e051c7e1844a822f25a4089c9c100fa01dc6d287f10eae4e1431c807900f6184460a893e82030cfc35e80570202091438c404380860cfc9e38113020301f403b807b0e021bfc21181011bea045c704410188464c6c37f87010152040422c822f000e0364217410188464a4403e807b1ca23c6446984571e3d010e38d807d00ee01ec0218423262637d478c8e4708ae161a021c01b048a047c0808537263a469402181371526104ca4a41378672404498240438a6e0ce461d813700861fd47088017027240449a9413980f201f48a64137936e01e403b807b20ee285c332865b20ea) (q (ReplayFast.packedGroup 6 0x1af438981c9000a17ec2ec8eff1bba3d147d9800f00323b7413081fd16662a14541866b0695006600887150e26065c11a400f846206fc0088f451dba08cc7904005800a006400180370032019400780050006018c00d406580061af41ee860129c1018e0df85af00c6170c7d98f991dba07f496440638d7a098c1b681bf0b5e018c3358edf03fa00d44158f9c80c73ed47c78ed704e607f401a811d0e7a1d0c99687a52a2603847d08fc91c15006e35e800f037e001400c85af000601942e1860100c60f7400d8f8e80cb538420c820680c702642d786990d2a1af42e3860107ba19ac7ce8f891dbe13fc032811c801f001400c8003001e00de6ee85c31bc219ac6e9400f800a0064001800f1f1e3e642e1866b1f39003e00280190b5e000c00887150e2600dc2e18fb329c2081c20c905904d23b747e48035023a003c7d54037846200142d780030d321a5435e85c70c020f74031801b00ea3e2401b84ff0fba4f6c3a4874501f2047470a93371dbd01d6335800480370044ab086bd1f6a3df4139801b1eae0c2c17382ed1ede05dc730406380221c54389905904d23f240318ed71f4200d464a811c80c719ac76f8fad006a0474007c06528a9001600c85af0006004438a87131e8a3cf46dd85c301ce3cd47a383eb00c601d46fb80b104c253cc793800f05da3cb4729827f02ee006c00280771e6102c6008800300323d1479a8f3d00c6229c760407580223d1479e80631d821c54389808704d2229a031c0110d7a416499b81bf1e6237dc11880628033004400c8dbb00063cf41ff82070ba216bc79a841907fe004482c8ec100ea080203bcfc91e7101d62409434803317442d78003003219cc7c783f1040e106482c82030022558438a86bd0e263b5c01a886b1f423f247058269047a2f0c5994019800619cc6e9400380ea000c07280190ba2106a027c5d3156d00ee2729302800701d41ee801901ca000c01d8dd700ee013c7d2407780223d0476c87150e263f242329013016209a4707800d01b5013e00c803b1bae00447a080031db200d47c980e510da16bc08c403b80223a4400180e5007636ac03b8035009e3d5203bcecf009e00cc710404f8d7a071c436403b9b5601d41ee80030022013c227846508de3b4c79c803b1c09013e0278fc91d4d013e35f8dab0006004438a86bd0e2609a4058800d01e23b046fb8e2914a201dc027812e81e3000c006871300221c5413486bd01e22ccc6f540f181ca080c001800d0d7a362206dc6030ba21a5435e86bf0e8208f409786411296389a058c71502d901d60b280e48033039435e8a1b01ca006400180110e2a1c4c08080f10242125c148807504d2098407780b101b501d608080f1023203942e886950d3601d437786651296154c08b94f30d7a25241314117820201d433281210522039400c80110e1a1af43c088ad04c502c634d8be729e501d608081210522125c072801900061c5438988510316045c07780b110d201d406d801702ce0504741418b81ca2f0c35e87c701c9045e00881171bee37ac1198df2824303942e886990d2a1af409040f181ca174434c86950d7a03c4090c5c70bb103c6080829101e10466a9a80e4820303942e886990d2a0912078c4fd01ca03c42bf84950032174434c86950d3a1c54389869b023242840c08b65041e20cc1d2810110d218a40cf8665014e06a2080c0110e2a1c341c580030d7a1c4c08041198d7a004438a870d0716039400c80030e26036c077810184d2098a078c0190d7a1afc3e680ef27f6040470d40e580060044078811907ba0394201840f01323e1c6ee8f451dba3e6408e873d265a498c42585af091a123c7de88411f8104760fe94f082331af43008eb281e30394078840f1d6503c6a9d8f6300221c5438686bd27b9039607885af000604641ee80e51b5e3b747678ed9080a0264766818b00223b0435e902f1d720484763830b05da3932072cdab1d46046407284051d65039601a80f102320f742d780110836047479881fd01ca01a439e932d2666551c77785c307b23e2208ec11d00223a4208ec393006a0f742d781fd01ca01a439e932d07ad046600186bd040e046408e86011f7104760018dab040e004438a86bd0d7e1c4c1fc83ef1ef23cd41e2846f04d2380411e89d0823336bc76783ef1db100ee0fe834d007503c6aaa8eb2813304646e380411b5d000e04c8002810300440fd81f91b75000e00185d101021a6434a81dd01e204742e582371c310476a9a800281e3020400181dd01e20f7408e8da083bb174400886990d2a1c3435e86bf0bb204042e58e4f212a0c3a08ec1dd023a38ba122c5cb2a69077608e80110d7a38d471487e70e7a4cb493181c78b5e1762001c0f107ba020438a870d0e2607740e38f87006e1b4408e8e67000608de00887150e26065c17694f3046b25f40df400380223d140728f990d321a5438a86bd0d7e172c78181f700063f0411a8f2110420b540dc816712b908d624b9572838f1af404085fb276203c420780110e2a1c341878235038e0e2a11ac69b1f3507760788ddd081e0972078c2072a7603c20b2c6bd143502060408f4f0133013400887150d7e1c4c0df882303860f342378098810306ac35e81bf1b7e05947b18601081e02047ae418b8e7a4cb493140818e2a1c343898123010105ee0fb826f03ba) (ReplayFast.packedGroup 6 0xc35940e18c8a11f4273821d08a21f3424c40db9eb21ca205bcb790f39024602a88550d6a073a01cc10f10ea3e2a00cc09100f2057c1e28019016e00e410385e9011616a435a8b0d0dba215442f88570f6e1e3406d8c45180234bca9595630c7a54945c381ab023e191419f86132a5a324206dc7a927be30e449a8bf4816f01e401c8de3040e01e400c8ccb0a2e02c42f4815f0c923302058c6c5185d024603c8de3007101e603c801901a901e603c8005800a315a03cc06f00f2306200cc0910032016c03ccc5718e6356a00ccde3040e016c00c8079269e255c02d87b1173901e602d809106c64d3c45e805b06c64d3c7f888550032024403c80b7067a059c0a38b7501273324654407986c6016c4778019012201e4049812d194a2dc45db8ce480f3024400c805b1bbe0e9c1b1934f11de02c403c94e5175102de269800d102613d204ccc57114e557200cc09900b60064048934f0163315c65b8a688133006402d86d5269e286c30081a100de14e200cc01900b6081c04c83831a790266001805b18ae1b1425b8b711b1618bc2528b4b052e030436a830a8033024402d8b7118ae0064534409180b62a6c36a8601040e17d436a830b23390206366866080fb219c1034077867e33aa03ac5db040d01a6051927c80cb18dca0540638dd20e32022c5e7076900de19c9310806b12941034033875e081a017c62f02e9009e001924a803f1f540b7401b83662a6200cc10b04a100460d88298801f166c0138225058a07a48aa9366800b2dc400282d50d8a022c36c88550f523e8c534400585aa022c60c400380061c4c38a8005037e01140e181990421001600c80050006004438a86bd0e26003c208840b082a03a4134847b02ba2ccc7f680b6801f003ca9980050006004438a86bd0e263b6459980e904d1003e38980110e2a003c13480050d7a2cea00cc0050006004438a86bd0d7e1c4c947892b19d609a45a640058d7e001400c86c0800b001400187150e264a3c67585330019001635f80030e2a1c3438980051c7a2dc436884130b12055a002c00308221054008870d0e261c54002401980061c54513400f81d2000a002ce291c7219cc3684003800a000c00886bd001e16bc00d801f003236ec7848ee72ac24464999873d005e0f748f286011e8900be0088069006638a200cc6bd003e006c00785af000a000c00887150e2600640df823112fa06240179561006e3bec13781d9272a4ccc3d1873d05420db401a83dd23ca18047d94037802255843898715037e25f40c482310b5e00dc031836d00ca01a40198e230b2e38d2032c73d0e864ccc3d281d9054209b47714063806e1af438980110e2a06fc4be81890b5e00d439e933303b20c3c8bc40378d7a0f7430082b6806b01a40198fc4805f006c38980110e2a00640df897d0312099435e801f001e16bc00280031ba636cc33981d91bba1e0c30093db07ba018a00fc01b001e001400180110e2a1af4389801f037e099401780351ba636cc6df8db70102377430083dd0b5e1af418582d503be1e0c9ed8062806b07dc745402f80360044002800f00061af479e8dbb1e123b9c79380811e8a180401a8f31081200bc7a040358b5e004435e8f3509fe1f8498a830b05aa077a017c011024638a200dc0050006004435e801b037e066412682310386013401780351e7a3b9c6fb8f31010203e47a28ac51e6900d6017801b0332070c02681bf0462093400280030d7a00d410181f71df637bc7778f0301f22b1477940358006006c126802f0332070c02681bf0462001435e8dd31b6636746e3808100c900be00d824d000606640e1804d005e06fc118800f000a1af401a80371ba636746e3867300cb03e46ee8ac51b9500de389847b0b5e1af435f80371df6382c7be8e3915ba0f740bd809105aa056449d807c806f16bc01b8eef0b2e3de201bc5af20be1cf439f932d0e9213fc07c8e00806b004479e8dbb1bee3cc4396905e8037004400c8ec1000a36ec01a80031e7a007c00785af10563cd200cc6bd000a007c00785af0006004438a8713003600dc6e98db30ce6551c6ee87830c0200649ed83dd04d2018e6e5951309fe373a01bc00f0d7a001400f801b0b5e000c00887150e26558401b8efb0ce63c0c300801907ba09a477982d70e7a4cb4a2a84ff1dee3f247774037801e1af4002801f003600d42d7954726661cf481791e500c9006e2d78005000636bc75c801b1dad007e01b801f1b5e07dc75c401f83fa007a01bc0111b763b040f98ee68033003c2d786bd0c020f7400c85d1000a000c0088ebb006e36ec7608ee72ac2076c16b8b330d8a1cf47569333126500de2d788a71b5e3ae400dc5971d9d006600280030022374c77d8f3d1dae55840fb90192a8d003e002800300221af42fd85d91bba3d147d98f032ac209bc0fb866b1f8208a41ee800f0cb63eac00c8edd03ae0b5c16a87431e021e941b682a10462086200cc1bf049a08c47098e3b279228f2007c6bd0bb217ec7d980111e8a07dc3358fc10ce2558438a870d0e263c84007818f003206ac00d8d8f1636117c4178789006e0b5441080330da100de35e8a9d00223d14780836d0e4604c200dc6bd0bf61764790800f0cae180c3d08191260208e200cc00f00223d1438a86bd0e263b7413081bb1666075c13182d500b5001600180110e2a))) (q (ReplayFast.packedGroup 6 0xac402a88550f52164c37e86d5044e098c21d815702de025404282cf0f3a04444f440ff9bc600e600f82b100aa21543d4808b01b600e400f80ff0012006c36a89ab27261b5430080210dfa017c39080210c862dc437e808b0daa0544299923b20d20b8c085810281ff0afc5b8801b109a3ffc07cc01b1aae074206dc01b173a516460c40398126007c16082bf0d62015442a87a90036079406d82770356070c02684f501be1c8c64685130071037e00d8c1881b7007c15f801b00aa21546ab81b70042191437e86d50d6a1c84399854b0fa902c637e80e51326472c9c8833723960874090401f8042164c08c86fd1182007a04cc8f905a5024e36a853104c5024642680188043008402a8855003634046c54021804200de00d80048043024400d8d8b012601ec6bd80370162006c0104093803630646c5809116e205ec04c8c43195100de00d8d8b0c5e3064048803700aa55240498854806f15cc00d8c1901222dc40458c5701323cfc42a87a90f6e037c054816b1952051c01b80db1b35037e00d809116e2030613b81ab0181036e40a81ee8163006c0d440918daa098c04885a90036022c0588021823e362c3178020816316a402a885f0f1a21543db87a90036339c60c93af02d60d0456c8ca8812316a402a885500362edc0e6408b80362c7202dc64504c20a5413340518dfa03e40c440419bbe047a00dc01b01be01bc04580910037178c06d80510082022c06f85570c8a193c02d801b01fe02c408081bb17961b6c08f410180a2006c020805b01fe30b40c58aca81ff18dc02880410116037c2ab86450c9e0cfc301801b046230e436286d910aa214c42f88270f6e1ecc3c68101190e03fc4b6952c820330e436281bb173e047a06dc05101b501065b880410786057c080818d0082015442f878d10aa2dc400d8637190e06c415f914901be042465c415f8082006c0af8f51003648d40d2415f80aa21544138b7124b21a04343815e820301045b883c3003609dc00d8b7100aa21544138101035642dc6a24101831a01045b8801b11c6321c47180df0c8a1bf433b8101194506c60208b7100360f0c660418d8df607520afc05510aa0ec481582208083010406dc01b1a5d010600d80db02be06c415f8041023e0e8c08c404181b6057c0d882bf0622015442a8837101a209c5b880df046207244bf8d610b1e231c212824100820ea4105818d0662133ca2b41c981b6057c0d8805510aa209c5b890b71ac106c615f80df08fa18dc02a8855101a209c5b8864511c636f403481bb0252071c0d5811f083e1fe42d3415f8c6e015442a86b5183a1cca06dc01b068d002ea37800a8123002406f401b8122057c02a8855003606c40d581b301b6037c323821d11c6068a0d8c15f00aa21545b88cb90e51006e0af809100aa215400d8c650e510616106821b09c200b2098c4b308721592048c15f00aa215c06f86d5039e06c40488637030a047c05c87210261024631b81cf02be07246e1809083af144c1b441b182be073c4718055036221520e7c15f00aa307c37b87388393015442a80df0eba23a408f41b18ee22f1a06fc0d500b6015442a882716e2037c3a890b681bf18dc06f81b1157a2a1a0d8c63701aa016c5b8805510aa209c0d885ad074e169c2c5853110b61cdc0e4811f20f24afc32584a11239072606a805b0c6e00820d8c0d500b618dc06f805510aa1ad4444809f1e7629da0cac553023d037e0ca864b01aa016c5b8805510aa520431f88270d6a14c43a88a590b4e162c83c80de832b035402d805510b61cdc5b88b1f10aa520454f418b85aa016c04586d503620b542ab860300b61b142f586d504c61b64118885510a6217c41387b70f661e340c5878b032a06ac22f80ff17b5065616a855700b61e2c36285eb0db2217c3c688550f6e1914a968bda8317062c2f1836e83171b1436c885515922f1c4b08ca882f730645ce82db163905a61d58206818308e462b4007800e0cf40ca87090dfa1c0467c931b02d1001e0608193067a05ec003818b067a09544fb816883171bfc37e84431cd252bc2178561093619ac2d9417b867a50fc1bd8279013a110c9c782230dfa1c043548dd111c1054e647930317fd01ee03d80c181d250fa03dc07b14b605ec0c581c901823dd40e784950972054a0e7cf2b031505ee0c5807b0392296c0608f7526b212e4258815381920c2a03dc18b03920e0c0bd82a300f61a7c35389f1039e4d6479781530b8d073e37f94b51f5d01ee15182a51eea0cf4080825902d2073c666807b225d073e295818a839314dc00a418b80de041c1c1833d0e3e062c13b83c5143618041b591b0838f050c10e80d72396189c3e58593293506ee0a3821d0c260d844dd83210cf106c619f8262835b144c9ec8d5a83532dc431786f71b69068e19b94090625068632984e7109e02841af419f8c8e04020c8c6bb0ef1063e323853282d705ac391402f8dee00ba001c003034502ae00180aa812f000c04b40578006015a0c5c00304b5062600181ac82f7000c25b417780063c5a0b2c0030ff50576001837c82af000c633414180061bd2098c00319a104be00194fc825b000ca6a412380060de2090c0032755017e001805e823b000c92941198006235208bc0031b31042e00183808203000c27540f980063a22078c003253d039e001871881cb) (q (ReplayFast.packedGroup 6 0x1b4a1f8211042614ac7ba807b067a1c7c495821501da0c2c2b480c8842b1bf49898457136610c42a1860b00a5084e296806c842301b4296807b0e3e0cf41c582ab02ce06042dc828300da39c444d84fd03020c2c27d81b706020b0c0ea406d867a1c7c036838b287e333419e816703021c7c50a8ebf02ae0e1400980ef10b2005444d903080db50fc66680ef0e3e28547ba80c900da21620fdc1d503f503b61c780e701da096410a420f83d207dc803420da46e14fc8b0420988fe07dc2b042078d6e1fda102c149036600c200dc01b03a1080e2e885d929ee1b341018aaf0bce314a101c5dd0ba62ab2100c1eb247107f6369801883f705c40ca4179899205e20fcc401040d07de1f4820683e70f9c10341ef87ca081a0f5c3eb040d07a61ff820683cf0fc4103406780ce081a0f2c5ed040d078e1f1820683bf146410341dd8952081a0edc3fd040d0766288820683af17cc10341d58a760d920aac53b02a9047e2aa811e83a3156408f41cf8ab6047a0e6c43b023d052e0a5811e8393110408f41bd8ada047a0ddc56f023d06de2b1811e829b053408f4147828e047a0b8c4d9023d027e04f8c4281ef05c407b41b18e162c4a051c645042501fe03f80a2835b18dc88741a982e2200a0a9c33902a505fe0bf8b2e834b1b2c4e9419f8d6e11720c6c63729b1062e19b868283131f1412141878c6e05220c2c5e5040d05ee56a8bd519c231ac65e8ce882ef0eb4103416fa32a1ba48db40d587f6081a069c0d3036a03520b5d38b04f9002e19b800f014e11ac00541618946081a0afc74d0061054e16383d48107309c1a082bf25621c1494181290eea020c07c816082a33364103404f806202940278069025e024431e8f76800b00140a94149800a3632099c0051b1d04c60028b32825f00142a24121800a1ff208cc0051b4d04260028bde8207001413a4101800a1dda07fc0052b0103e60028bd881c70014a4e40df800a272206dc00518dd03560028b7a81a700145f940cb800a2c9a060c005172902ce00288ea8157001467940a5800a351a04cc005196502560028d808127001462f4091800a358a045c00516ad02160028c8e810700145164079800a287a034c00514e1016e0028b3c80ab00145804053800a307c029949d0d463632029c005164500fe002821f1b1900f60028952807300145d24031800a3082010c3272679007e117822a8037134c08f40198e020afc072400d853e30ba002c00d0036355c0028019003e022c35a85f1030e21546f489730e650066006800500421bf4045801b0daa00646ab80310be218ec13180930c8602440ab80e28063006c5ce401981260084321800d0036355c00c805510aa2dc400286fd0daa1ad413181570e6602545a98b9111b6078a00cc6d504c6015442a87a900310036002801f001a00c401c803d055216e494481bf000a0ce4010827706e204bc8b8837f095d00f600f8005001a00e436a85fb0062022c0df830b23f100e6a7981eb051e5122018c021043a19140028159003e022c36a85d90bf6193c0dd818710b60d2401c89790062220c3e5803c806306ac10e82310c060a5c1518255040a0824281837b0062484201cc6d5003e006c2fd80210c8a0034002833900c2022c1838d870bbe315a006c021001a19143218092801b008400f8005001a0ce426082bf013e184c10e8069014636f4a04884f02860a34a4d8a6f132a032c1658e06801b027c06a40058036001401c80df0042006c02a80b310aa1ea401f800d0356026201fc021007202cc5b8801f00361b5447c85fb221a00fc187850f013e03e201fc01b11f200e401086fd0daa448c8868fff033e0c3a01cc0d5011617c400f818710aa1ea401c80198032024a01cc08b0be2007c0c388550f52006c60c88f9114e0b4a00cc0210116006c4268019013e036c60c82b5195100de14d829f16c5007e00d801f006e022c2f8823e806f008401c821d0b26472c4c983370c8a006c00f80790dfa1b3c9ec80370162474c16380ab007e014c41182af207206f49c94053804209dc02d403f8d9e14ac9de40398036007c03c83dd00421bf4045803900a621340cf8ca918ae35ec6ad8f3f0a26215442e880d0ef600fc2bb84a10106047c0eb8ee1026629a2041c171014a052201fc80d1002144c227860300361574a58811f0abe075c80e85d514d200fc099839480a7008432280390676014c0bb82770036007c03c80830aba315c69e8d7b094e1b140d692bc8107164c36786fd09b20394566850c80a7008400d801f0072164c0298085278217440604039803e008401c803700a6020c042c59329e6079c32a801c8107006c00f8ff70042164c041930a806f007c6f48036807300840b8801b003e01e42c9803922aa1e1c0c281488073007c00d8ff70072020e325808b0036339c5b8897301a500e636780210b26007c00e94f30b9d007e0418093003e0afc01080830562015442a87b70f52215c2c98039023e02140b787db059a06ac13b800d067e016c10591570639021635a8b8b2a4900e601c801f004205c404182c305820ac4358805510aa1ea406f82cd0356003402b856713e6475a041c021003e00e42c98083010a040407f82068203190c1df81310fe503fe00f82bf01fe040400d8d5a82032dc428b80f8810b006c010801f057e0b0401c80ff0c86) (ReplayFast.packedGroup 6 0x6ac131801b00d200c435d81870016040c3828091009e191408880b90c29012e0ec80330095013e0c3801b0122009401886b900a61bdc382878900d2524c04c401b830e024402780390036026401881830195013e00580990a0a00c2026c02501b5008e391802305a5012e0c2889480930cf4073403f867a327a01ecb0b201607cc803402d92fa065c5d8402981d611840f5922f22be14fc914401d803a079c0fb9044803b08048254019813e441a007d19d152e467a005c03d001e213c10e83370016502493e81ab09ce0afc6de936b0c8a05240018701003a0bac5378f910aa203c400c85932762032402581cd009d007601e800f109e087419b800b281247cc01883c7007a003c93e81ab109e002c15f8dbd066e08749b584e70c8a052400180fd05ea545400e804d0a7a00fc08c80b10b2617ec2ec8f6528cd003e01e800b043a0cdc27386450006021c0078029014e026c08c816b180e0a5c74b80828053000c01e800b001e0afc6de821d066e5024322864f003a041407e80510d420a3200ec2bf1b7a087419b940926d6191432780fb01ae0a342a88050801f00f400582bf1b7a087419b94090c8a193c001800f002600a40a6801d015a031c037401d807a1914327800b001e0afc6de810509ce0ba405080e11ba1003e10e8003066e007400788c51b81007615f821d09ce0bac32280b101f601240d1400b80fe00749698003007a0874322864f02920cdc00588df180e06ac024800f118a1fb40168dbd0316053409986f9033d002e03f8003007a002c0a48e1f006215ec0348091012616f4052407f803a4b4c01e8863109d0076001803d043a0cdc1238b5b065e186c00e884f014647cc184401d843a284416282c716b6091c24d8337065e1914327801d00fe052c04580a701e9022e0568017159d01fe10e8a11058e2d6c123849b066e0cbc32281a92a2a4a240e68c06803b087450882c7066e0cbc04a824680170874322864f066e01fc35782c70c520074197808b00160256061809b2a2a07243f6408b858a1ac4025927c803b087403f86af003a264c322862925a602f40d4800b27d2213a005c645001605aa03fc21d0c8a0cdc18c8c591d1a03147498293180e213c0058626807b00f4071805302921adc39787590b1e00c441e80ca804b006c012407982e206dc0a3811e80b707340e8403f839a11ca012c0250062032c4d38148804b0404000d4eb27b2286c9ec94eb00020c2c300919c801305dc9244001a9d6378c004810902921b4c26893d909ea06145dc83a7007e016c05980c103ba01e4012808b0df6449403f87e5103607e445f800101a64d2c26a87f301ca162c4fa407f904e237452a88c701a604cc02984d5095901e602d81210afa221440e403f8062134427a83a702924f640c281b5115620bc3c482cd0d162eba011c07902220212010c205102d006e00d8021000607fc18581bf026245b2010c031029200940da8023007e18fc01086f928ce081c0c283a7140a04ba011c701004500fe0018643007d01be5678f90804b000c01c402382ae006a010c14728e5006e13180038672006c03d9201027e050c01180210006014c012807f02d9009632280251d261f5c0c44003a402006c03d80230042051c09f81290292000c74988831bc603b2001c6032402008c192801b00f600840a3813f0e0200941ae86d300de01ec32380a91106000c73a8a6f01a101be00d8de3029248040a3812901d9008e00d8de300463164508820b042e052400d807b2402051c01e806f00a604fc09480250d6e23342c786b7169e107c052883b1abd008e9008147004601be26480908047006c9008147025201ec0a48023101e01bc0298645038e107c50e809080df1adc3189524804700c490083290562051c09481490d6e4b3c0118053059a23340d585790149008e967801b00620ac4900807b26f61914012802324f9006e06f80a5012a052435b809d003602ac390805701c605c403781d1025e1642055c01b013a08b44dd817102aa047a00dc0df012a1be400d8053014a10940a486f9014a1adc3cf806f025d006e04e814901be029431e801b0672191410e8dbd065e0ac41a080f702be00c405581ab270e26e204ec0df003604fc0a380ff043a164c32281a9132618a404e8acf104649f207fc1470252037c0a4805300de03b60528091025e05e206fc3391cd1006e091814700362a3c052401b8246051c0998149089e03b406f805301fe05fc422841f003604ba091c1bb00a6037e0a48123014a18f432281330b1a025406f870101da17640a98843104e4a3422f812f0356152c4bc872082a708740a986450cea3e04325829703131f2c3924123843a191438080a9025a220c3908123031106ee099809502920ce40dd80a50c8e137c018880500de23f404841bb884a05fe30181490266163407680ff0bb2330a0aac1bb037a0aea076c4a7012903ae1069232819354540aa80c31d1a08ec131409f9fb607bc884406d9bc601b404f40af87160cec4f3829b231d027e083810080c7040430c80150326075c031406d80da01ec38f833d02ce05fca1f858701de44bc295852d2a9a032404f80eb02ae11c4057801303f503aea1f892b1a81032619e871f061639c499080ec80db01b4296943f019203ac03684fd0afe288c295820f0c022552064c33d02ce)))) (q (q (ReplayFast.packedGroup 6 0x1c6354049800e0c12021c0030a5e019a020d495000500d600381e100c100c602f83c4805f000c28780d50ba21ba40b78b0b03de464a011c02f000e2b6c54f8023022200c405c8b1d0c6e00d445d81c1260650e457a83a702522b240b18647010e11ec0208c6503ea010a020c0071b7a213c357895080632a7c0188b1c8047278c0208023162a2a7c0328b1c8083001c37c8f5918ca05c40a3811f04ae00e600381bf114e056c1548ec2804b001c0df88a702b60aa48f34023963a008c57a80250df23d6454f807900710096001802500462bd458e863d0e362a7c01c8057114e01040bb82068083000c38d8025163a008c57a8a9f0072015c4538c3b033e2c82012c00300462bd458e802518762c84020831f160501060038003004a30ec5908b1d00462bd431e8b250d6e07c42e88040804b2c740118025153d011e296800280472c740118a9e807300e44f14041a09e02fa01cc02f006b18f41d888ba8047000c0008b03021e00d44f18039162a145486490d51c3a008c374940b0942435c31685a1131d00e600180011606043c38d80310c8e045c7918ac8806b18dc01a80030e36050456480010a0a2c0a01acb1500022c0ca0586f91eb231940b8814700b500c60038adb037e2a2c3a8815b05523b0c0b9402595ea0094017c001160500960bb863d14d9008e09b8b02803b00046a98c111af600cc0c291cd2aa10066a3b8040801300246ad401581720592004c0071996300409c8b02800f000c004801d000e000408a8019002a1e7419d83830c8e23e401140198006007408a803903660056001801d03ae001c00080531aa6077400c80150dd2019c01291f706a24082012c003003a075c003800100a6354c0ee80190606005437493b1251e01343b68cae8013000c00e80070002014c6a98019002a1ba401c80091a5206cc2f3811503ba12ec026928f23ed002600181150006007401285e7000e00040298d53094e005400c86e909760f140044025800e01ea00ec003000e00040298afb004a045400e4025800600040178619000e2bec31b805300721c7409683831576009440b402f800604540018007000200640298d5315f618dc01c80150dd2143c0ee81851c86011a012c039000202da003c039000e043c001868b0d1200e49608014800f00e4087802f0062000c316801500321ba4003871d00922dd472e877d004900c60018019002a1ba4003862d269100be00180150a1e05d401c40238006006400a86e90ec600c200ec00300320054374800109760f140e58add030a492200cc00300321c740d240198006563c000802f00c600640258b028033000c00e8039005e01acac7801900d2018c39385d1221600d4037803300da44b44e5802313a901be001958f00d600640178069003a0004885803500c62ba40118001007206fc5bc90de80db000c01c80150a1e00cc2778ac880d7000c031802f2b1e007401c80150a1e00041c389e316062acc0198c9680c7007401789dd00022bec01c8111219100be035800300c6000cac7806f003200e40d9806d00f6020c0ee808d000600e400a850f005e28a498c8d768107000c39380150a1e25d203dc0011ab501b601c81b3003a01b2037c01d007201bc0d9806d007201bc0d9807a80ff0234001407b800600041c3833500720054287871d071e0e241ab88a71ab626c4152802f027a362a037c00300d6018eac790df251e018a035c001003a00e447c806b0d0e0512036c00111f101ae000801d00721a8c47c406980da007401c800117c10066001808d00061c743b68019026a31d419d8c4d00d5006600184bb003211bc3b6806914821a4c03d85e100d600740008a3b121e053c376806e80f7000c00e84bb003201a4520869308ca11bc236876d01b2125424b81a701ba3134037c01d0002243c0e28ffb022627b2034c4070033000c3b684bb003a1c7400c80f309860364037838f026a01a4804406f867620e2034c00301e6130c24984bb123620243498c4c8033007400086c10031018e0338fda807f129ca54401d803a00fc00083c500c601ec00e8069007e12ec03e406980c60074047406380061c7419e8389071e0a149778003003a00fc19e871d071e02ec000815080ab06fc453916c807f000c38e833d07060e241c78285007e0aaa029c107000501460f28488809718dc01982ad0095008e0018693031e008a01cc003002a14b408a8c1103ba2a7c0018015022a019c01c80010a1e306460080330c6e013e0fc8de50fc900e600181150071013603381d720cd00e60c281d715350096001800700021c740ae810b003a009401c81d7015d00e6003810b13160092018c06703ae3f9a012c001003a186486b8fd103ce433a00ec1150005001e001811500061c2c3809009004a0e340118007003a11fc0f184490fea4052012c0030e3a24f441480728047000403183d0803b08241c64005803a410400e8005246100860a389c48037043c09581268017000c2e894d703ad00160f4922a800700040188003004a0262001c003030e04049814003800a008c001801b0016061c010400b800a043c02a40058016008c03d8003030e4c0c6518005020614540ba4023804a00e406581830131006e08780848017002c018801b01f2061c981804c8017006c01886bb030e013c131800b02061c143c48022809f) (q (ReplayFast.packedGroup 6 0x1bec0138bc680570ae403d4021800200840198c008043000431b8c01002a000c00985d100ce077c0108077036200c482a4021800230043608e3f112900460f280512536004200cc079002b000400a8019021e002200ac00f0002300400a802b00f5005635c802d002a0d0415f83390656008437c802300f600bc10e8b3f0c764ed2017c02d002a0d0415f80210082304428a89c50252010405a8c1f1bd230645078bf4805b000436080188057008c5e386fb0572306200ac00100320104608802b001218640868515017a0a7c00a81dd013e5644681402b8056000459f8c0100f6008c31d86b900724ed2015c0010082304419f8c0100f6008c28a829f002a129c7348bf48033008c00c90d70bce3062014d40b0256018200cc01900820004011829f134e0dd43e48d5b0256007628a8d7a8033008c4d3805a802f05d4344868b1ed900561b9857c80070274001401380d6000a007c0490005002e14e829f14e5001e04d80090732431c0378e1d288e001c49b80150fb5001e1ba87c90ede058c04387a90136483c09582d30a1e077c0d5889d246a49f45c54005a46a015c5ba400380fe000c00b8007000a024403c802d00164672002c0030026000401680672005000e00c80030026064c00b801d006a00a400280b100560bc401785c1001d0016001819300560bc401785c1000900be0018097000d00ae00180992166173a014c013078d0076003801d0052027c24b8c61098612ec07791d702c900a600e84a10c96004c00b80030e220cfc19c808100de06fc2e885c312ca24547ac8ebb1cdd007600b800323320074388833f010201e40ee8036803b006400980030132001c00e802b05ee0be469080a709fa0b0404f807d0052529c43e402b802e004c00385c3005500760018019013200740c0817d05ee2f0417d401d802e000c00981930032007404c8007005e013403c85bf0b86047417b8d2100fa075427e8001032a039c2348052805f004c003802b813e001200ec0030132001c15f89990b8a025a00cc007013e005c003802b097601643b680190106013400e86ad0cb200ac00b80030162006415380590eda020c25d8c610342015200ec00303fa164c6f480b4803312ec02c876d025a020a009c017002600bc003801912561fac03980c309ad0066017892b000e00644a787eb06a24664519803d220e43fc064801d0115006600c8002805f000c03c801980320202009c007013e004c67780170056128407984c3002612ec329805d000e143c35b81850c6e00bc6a989631d4100be019804e8057466400081dd0056432200bc02f002e400a01ec02b097600f48cc810f007d005e00b8007013e17f200bc007013e24ac001808123ae001c04f8001002e01d488680010d8100be0118043000d005e72b90c88007001c031809f008a005c0019198802f001c0318017013e011c000876d023628ec0174045802e02540348711037200040b38044805300a40e74063802e02dc003402f805e001a030c81b1bb5014e25d8150808b1b04864403d897651ec8cc4037837e28a48b6401d8976030200cc0e923ad005e000801c8027001c048892b00e61fac03883510032030c0638013002e4664a8a8ffb017e11d45188ac102ca034200ec01d006b027c003402d8c32432200ec07f000e432401581dd23320d441e3400d806e2a1414e806c800f008c00680cd000e000405485d1003a306c6ae8d870366269c2729550803b01fc00080d70a2a30040928d5a800f003400380cd015a3d7c01180a50e1e00d40678c1b0d46361a006c00700fe007405880c0800f008c0038093014201e4031870f01360074000800d053e077402d808d233200cc0ec839f0196489a006c007014201e404980630136000400e802324363ca40ec800c800f02cc2e880071836014c0118d87053e18dc79494e6800f0154011802d22f2074c00380c5007a0174030809900c61c3c388881e807b008c016819b22f100b677f80a30e221c3c0168054800f001c0698ef10172229c8ee4007804645e40e9803d00ca02640038990807b008c01e85fd0002011460c807b053e3ca415c40458ba2008c022805b0c6e1a12022c40d00ba008c14f8045243648546ad84e521fd01865da8c57008a018201ec02312ca4db406a86570cbe466401e8089038601540cc819d0c8a0a3206ac0d50045035e60881251af503568bc87ab0f0a16ec4af40d39dfe07b477880991762018a066c0790141022e576829f0115032e9b690591ee500d63888eff004a00d477e802c819305a40b08d52818307748cc40bf83ba261201ec1db03e64102001c5d1007a076c0f58002801b03346ad4007800e003205ec0071249000e0b78002807b00f400140bb800e05ea01bc007006d020604080028173001c0ad40b794f2000a059c7c3000502c600389bc815f292400140ad800e526a055d3c7000502a6a6b8002814f2f5c00140a58852000a051cf13000502863558002813f14bc001409d8dce000a04dc71b000502663668002812b1b2c00140938d92000a048c5350005023e0038a2a811b001c665408b800e32ea042c007197d020e003836680f7001c5ed40798bee000a037c007055101b60038ad480d71ba400140698cc2000a032c6090005018e302800280c3001c617405b800e339a029c00719d9013637280028097) (ReplayFast.packedGroup 3 0x1600780070016008c012802114d2000c16a85af01562edc00a80110406195c00f8013000a0642009c00300be24442d940078002008c14f8159002a004c004800b02220084003801d1a05006e0ef8067003500960108b9d000202e40118021001606bc6ad805b021e39fc169400380060052010c00b024a008a005c00b004500462fe80148017306400a8021001601e401c88a7033e306a005c027006601ec010800b002a004c2e88025114e2cfc0c681db0021009e0008c008043009c00a802100f201ec60d8a55105e209c3c68843035a192c3268c1f275e0d045ad82ff178d009e0008015000630041d88bf50056))) (q (ReplayFast.packedGroup 2 0x46000801500b60234007803300f20014005808f0222269a007c00100b618dc00a85d1001606cc2d6882f0f12528404640078002016c00a85d1011a001c019800b2aa6008a003c001002a17440468005001601e4011813b01090016010805b0002002c01080051ab635ec0878515002e04ac38187c90051) (q (ReplayFast.packedGroup 1 0x600080230012006c00540038046000400180150ba2016c31b8007011a001400581b3001e00cc03c80110282012c05d805700de06fc006803b015d) (ReplayFast.packedGroup 0 0x400c80051b0e008c00581390005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37329 : (runProg 6 (evenMask 217) (s37329,get4 s37329 0) p37329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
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
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h56 h63 h64 h74 h76 h80 h84 h90 h99 h107 h110 h114 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s37329 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,(R (R Z6782 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z986,(R Z4947 u90 90),(R Z7595 u28 28),Z986⟩,⟨Z1844,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1844,Z1844⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6074 u99 99),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4060 u90 90),(R (R Z6932 u16 16) u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5066 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),Z5535,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),Z6272,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4284 u90 90),(R Z7120 u74 74),(R u65 Z428 65)⟩,⟨Z1393,(R Z5155 u84 84),Z1393,Z1393⟩,⟨(R u107 Z2228 107),(R Z5666 u114 114),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6440,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4586 u63 63) u127 127),(R (R Z7422 u16 16) u80 80),(R u71 Z746 71)⟩,⟨Z1643,(R Z5271 u114 114),Z1643,Z1643⟩,⟨Z2488,(R (R Z5852 u63 63) u127 127),Z2488,Z2488⟩,⟨Z3505,Z6612,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,Z6804,(R u65 Z28 65)⟩,⟨Z1062,(R (R Z4978 u63 63) u127 127),Z7728,Z1062⟩,⟨Z1873,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1873,Z1873⟩,⟨Z2764,(R Z6114 u74 74),Z2764,Z2764⟩⟩,⟨⟨Z289,Z4116,Z6978,Z289⟩,⟨Z1203,(R Z5088 u84 84),Z1203,Z1203⟩,⟨Z2030,Z5567,Z2030,Z2030⟩,⟨(R u121 Z2955 121),(R (R Z6320 u16 16) u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z555 12),Z4352,(R Z7165 u74 74),(R u12 Z555 12)⟩,⟨Z1479,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1479,Z1479⟩,⟨(R u12 Z2261 12),Z5703,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6486,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z851 65),Z4667,(R (R Z7455 u16 16) u80 80),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),Z5308,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2573,(R Z5958 u74 74),Z2573,Z2573⟩,⟨Z3546,Z6654,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R (R Z6841 u28 28) u99 99),(R u1 Z45 1)⟩,⟨(R Z1098 u30 30),Z5008,(R Z7798 u99 99),(R Z1098 u30 30)⟩,⟨Z1914,Z5469,Z1914,Z1914⟩,⟨(R u62 Z2792 62),(R Z6162 u74 74),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4172 u84 84),(R (R (R Z7068 u16 16) u74 74) u80 80),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R (R Z5109 u84 84) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2080 u120 120),(R (R Z5607 u63 63) u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3018,Z6358,Z3018,Z3018⟩⟩,⟨⟨Z629,(R (R Z4420 u63 63) u127 127),(R (R Z7293 u16 16) u80 80),Z629⟩,⟨Z1553,Z5208,Z1553,Z1553⟩,⟨Z2313,(R (R Z5746 u63 63) u127 127),Z2313,Z2313⟩,⟨Z3353,Z6518,Z3353,Z3353⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z4719 u63 63) u127 127),(R (R Z7478 u16 16) u80 80),(R (R Z913 u84 84) u114 114)⟩,⟨Z1753,(R Z5333 u90 90),Z1753,Z1753⟩,⟨Z2643,(R Z5991 u28 28),Z2643,Z2643⟩,⟨Z3609,Z6710,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3866,(R Z6867 u99 99),(R u12 Z155 12)⟩,⟨Z1124,(R (R Z5041 u63 63) u127 127),Z1124,Z1124⟩,⟨(R Z1949 u46 46),Z5509,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2877 u127 127),Z6214,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4227,(R Z7086 u74 74),(R u7 Z337 7)⟩,⟨(R Z1365 u28 28),(R (R Z5132 u84 84) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2128 121),(R Z5638 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3103,Z6400,Z3103,Z3103⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4532 u114 114),(R Z7357 u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨Z1600,(R Z5241 u114 114),Z1600,Z1600⟩,⟨(R (R Z2427 u43 43) u63 63),(R (R Z5785 u63 63) u127 127),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3428,(R Z6560 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z954,(R Z4919 u84 84),(R Z7515 u99 99),Z954⟩,⟨Z1820,(R Z5355 u90 90),Z1820,Z1820⟩,⟨Z2676,Z6026,Z2676,Z2676⟩,⟨Z3649,(R (R Z6741 u74 74) u99 99),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3715,(R (R Z6787 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R Z996 u28 28),(R Z4960 u114 114),Z7628,(R Z996 u28 28)⟩,⟨Z1858,(R Z5395 u90 90),Z1858,Z1858⟩,⟨Z2732,Z6080,Z2732,Z2732⟩⟩,⟨⟨Z261,Z4082,(R (R (R Z6936 u16 16) u28 28) u80 80),Z261⟩,⟨(R u71 Z1167 71),(R Z5071 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),Z5543,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2943 57),(R (R Z6296 u16 16) u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z446,(R Z4306 u90 90),(R (R (R Z7130 u28 28) u74 74) u99 99),Z446⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5167 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u107 (R Z2239 u99 99) 107),Z5680,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨(R u126 Z3197 126),Z6450,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z811,Z4624,(R (R (R Z7437 u16 16) u80 80) u99 99),Z811⟩,⟨(R Z1655 u80 80),Z5287,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z5858 u114 114),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3515,Z6626,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,Z6813,(R u65 Z32 65)⟩,⟨Z1072,(R Z4985 u114 114),(R (R Z7748 u28 28) u99 99),Z1072⟩,⟨Z1888,Z5427,Z1888,Z1888⟩,⟨Z2770,(R Z6126 u74 74),Z2770,Z2770⟩⟩,⟨⟨Z293,(R Z4124 u84 84),Z6990,Z293⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5094 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u56 Z2047 56),(R (R (R Z5576 u63 63) u114 114) u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2959 121),(R (R Z6328 u16 16) u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z599,Z4375,(R (R Z7191 u16 16) u80 80),Z599⟩,⟨Z1490,(R Z5193 u90 90),Z1490,Z1490⟩,⟨(R u107 Z2271 107),(R Z5711 u114 114),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3321,(R Z6495 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z859,(R Z4676 u114 114),(R (R Z7459 u16 16) u80 80),Z859⟩,⟨Z1718,(R Z5315 u90 90),Z1718,Z1718⟩,⟨Z2584,Z5968,Z2584,Z2584⟩,⟨Z3564,Z6664,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R Z6845 u28 28),(R u65 Z67 65)⟩,⟨Z1103,Z5014,Z7810,Z1103⟩,⟨Z1921,Z5484,Z1921,Z1921⟩,⟨(R (R Z2821 u114 114) u120 120),(R (R Z6174 u16 16) u80 80),(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R (R (R Z7072 u16 16) u28 28) u74 74) u80 80),(R u71 Z324 71)⟩,⟨(R Z1282 u90 90),(R (R (R Z5114 u63 63) u84 84) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u57 Z2089 57),Z5615,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),(R Z6364 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z638,Z4475,(R (R Z7299 u16 16) u80 80),Z638⟩,⟨Z1564,Z5215,Z1564,Z1564⟩,⟨(R Z2320 u46 46),Z5761,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3373,Z6532,Z3373,Z3373⟩⟩,⟨⟨Z917,(R (R Z4732 u63 63) u127 127),(R (R Z7486 u16 16) u80 80),Z917⟩,⟨(R Z1761 u114 114),(R Z5340 u90 90),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2662 u99 99),Z6000,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3615,Z6722,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z164,Z3875,Z6879,Z164⟩,⟨Z1128,(R (R (R Z5046 u63 63) u114 114) u127 127),Z1128,Z1128⟩,⟨Z1956,(R Z5515 u114 114),Z1956,Z1956⟩,⟨(R u56 Z2885 56),Z6232,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z344 7),Z4240,(R Z7090 u74 74),(R u7 Z344 7)⟩,⟨Z1373,(R Z5138 u84 84),Z1373,Z1373⟩,⟨(R Z2159 u46 46),Z5643,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3117,Z6408,Z3117,Z3117⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R Z4551 u63 63) u127 127),(R (R Z7398 u16 16) u80 80),(R (R Z702 u80 80) u110 110)⟩,⟨(R Z1604 u127 127),Z5247,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u107 Z2432 107),(R Z5826 u114 114),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3443,Z6572,Z3443,Z3443⟩⟩,⟨⟨(R Z966 u84 84),(R Z4931 u114 114),Z7520,(R Z966 u84 84)⟩,⟨Z1824,(R Z5361 u90 90),Z1824,Z1824⟩,⟨Z2680,(R (R Z6044 u16 16) u80 80),Z2680,Z2680⟩,⟨Z3663,Z6748,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,Z6793,(R u65 Z20 65)⟩,⟨Z1046,Z4967,(R Z7650 u28 28),Z1046⟩,⟨Z1862,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1862,Z1862⟩,⟨Z2744,Z6092,Z2744,Z2744⟩⟩,⟨⟨Z268,Z4092,(R (R Z6941 u16 16) u80 80),Z268⟩,⟨(R u71 Z1174 71),(R (R Z5075 u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1997 7),(R (R Z5550 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),(R (R Z6306 u16 16) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z459,Z4316,(R (R Z7145 u74 74) u99 99),Z459⟩,⟨Z1447,(R (R Z5172 u84 84) u114 114),Z1447,Z1447⟩,⟨Z2253,(R Z5687 u114 114),Z2253,Z2253⟩,⟨(R u126 Z3203 126),Z6460,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z827 1),Z4636,(R (R (R Z7444 u16 16) u28 28) u80 80),(R u1 Z827 1)⟩,⟨Z1659,(R Z5292 u114 114),Z1659,Z1659⟩,⟨(R u57 Z2518 57),(R (R Z5871 u63 63) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3522,(R Z6636 u99 99),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3784,(R Z6822 u99 99),(R u1 Z36 1)⟩,⟨Z1076,Z4992,(R (R Z7752 u28 28) u99 99),Z1076⟩,⟨Z1897,Z5450,Z1897,Z1897⟩,⟨(R u62 Z2777 62),(R Z6139 u74 74),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z297,(R Z4147 u84 84),(R Z7037 u74 74),Z297⟩,⟨Z1235,(R Z5098 u84 84),Z1235,Z1235⟩,⟨Z2061,(R (R Z5583 u63 63) u127 127),Z2061,Z2061⟩,⟨(R u121 Z2963 121),(R (R Z6340 u16 16) u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z606,Z4392,(R (R Z7197 u16 16) u80 80),Z606⟩,⟨Z1498,(R Z5198 u90 90),Z1498,Z1498⟩,⟨Z2279,(R Z5732 u114 114),Z2279,Z2279⟩,⟨Z3326,Z6502,Z3326,Z3326⟩⟩,⟨⟨Z877,(R (R (R Z4692 u63 63) u114 114) u127 127),(R (R Z7466 u16 16) u80 80),Z877⟩,⟨Z1729,(R Z5320 u90 90),Z1729,Z1729⟩,⟨Z2619,Z5976,Z2619,Z2619⟩,⟨Z3570,Z6680,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R Z6856 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1110,Z5019,Z7848,Z1110⟩,⟨Z1925,(R (R Z5493 u63 63) u127 127),Z1925,Z1925⟩,⟨(R Z2851 u63 63),Z6188,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z328 71),Z4196,(R (R (R Z7076 u16 16) u74 74) u80 80),(R u71 Z328 71)⟩,⟨(R Z1312 u28 28),(R Z5120 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5627,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3059 121),(R Z6376 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z647,Z4496,(R (R Z7303 u16 16) u80 80),Z647⟩,⟨(R Z1579 u63 63),Z5227,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2339,Z5770,Z2339,Z2339⟩,⟨Z3382,(R (R Z6543 u28 28) u99 99),Z3382,Z3382⟩⟩,⟨⟨Z924,(R Z4907 u84 84),Z7497,Z924⟩,⟨Z1768,(R Z5345 u90 90),Z1768,Z1768⟩,⟨Z2666,Z6008,Z2666,Z2666⟩,⟨Z3619,(R (R (R Z6733 u16 16) u74 74) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3879,(R Z6896 u74 74),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),(R (R Z5056 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1966,(R (R Z5520 u63 63) u127 127),Z1966,Z1966⟩,⟨(R u56 Z2894 56),Z6247,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4260 u90 90),(R Z7096 u74 74),(R u71 Z366 71)⟩,⟨Z1381,(R Z5143 u84 84),Z1381,Z1381⟩,⟨(R Z2183 u110 110),(R (R Z5649 u63 63) u127 127),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3121,Z6420,Z3121,Z3121⟩⟩,⟨⟨(R u7 Z716 7),(R Z4567 u114 114),(R (R Z7405 u16 16) u80 80),(R u7 Z716 7)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5257 u63 63) u127 127),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2451 u127 127),Z5833,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3454,Z6584,Z3454,Z3454⟩⟩,⟨⟨Z971,(R Z4938 u90 90),(R Z7529 u28 28),Z971⟩,⟨Z1828,(R Z5368 u90 90),Z1828,Z1828⟩,⟨(R u56 Z2684 56),Z6052,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3671,Z6759,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,Z6797,(R u65 Z24 65)⟩,⟨Z1053,Z4972,(R Z7692 u28 28),Z1053⟩,⟨(R Z1867 u99 99),(R (R (R (R Z5407 u63 63) u90 90) u114 114) u127 127),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2755,(R Z6102 u74 74),Z2755,Z2755⟩⟩,⟨⟨Z284,(R Z4100 u114 114),Z6953,Z284⟩,⟨Z1193,(R (R Z5081 u84 84) u90 90),Z1193,Z1193⟩,⟨(R u71 Z2018 71),Z5562,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),(R (R (R Z6312 u16 16) u28 28) u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4339,(R Z7149 u74 74),(R u107 Z538 107)⟩,⟨(R Z1469 u30 30),(R (R Z5179 u84 84) u114 114),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u12 Z2257 12),(R Z5696 u114 114),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6472,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4648 u63 63) u127 127),(R (R (R Z7448 u16 16) u28 28) u80 80),(R u65 Z843 65)⟩,⟨(R u1 Z1674 1),(R Z5299 u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2550 121),Z5918,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3531,(R Z6646 u99 99),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3805,(R Z6832 u99 99),(R u1 Z40 1)⟩,⟨Z1083,(R (R Z5001 u63 63) u127 127),(R Z7761 u28 28),Z1083⟩,⟨Z1903,(R (R Z5463 u63 63) u127 127),Z1903,Z1903⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6150 u74 74),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4152 u84 84),(R Z7044 u74 74),(R u7 Z311 7)⟩,⟨(R u57 Z1248 57),(R Z5104 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2074,(R (R Z5597 u63 63) u127 127),Z2074,Z2074⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6350,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z621,Z4404,Z7216,Z621⟩,⟨(R u126 Z1536 126),(R Z5203 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2294 u76 76),(R Z5739 u114 114),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3337,Z6510,Z3337,Z3337⟩⟩,⟨⟨Z885,(R (R Z4708 u63 63) u127 127),(R (R (R Z7472 u16 16) u80 80) u99 99),Z885⟩,⟨Z1740,(R Z5328 u90 90),Z1740,Z1740⟩,⟨Z2630,Z5984,Z2630,Z2630⟩,⟨Z3593,Z6694,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3861,(R Z6863 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1118,Z5034,Z1118,Z1118⟩,⟨Z1937,Z5499,Z1937,Z1937⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z6196 u28 28),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4215,(R Z7082 u74 74),(R u71 Z332 71)⟩,⟨Z1358,(R Z5125 u84 84),Z1358,Z1358⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5633,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6386,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z652,(R (R Z4512 u63 63) u127 127),(R Z7333 u28 28),Z652⟩,⟨Z1584,(R (R Z5234 u63 63) u127 127),Z1584,Z1584⟩,⟨(R Z2346 u110 110),(R Z5777 u114 114),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3388,(R Z6551 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z940,(R Z4913 u84 84),Z7508,Z940⟩,⟨(R Z1790 u43 43),(R Z5350 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u56 Z2671 56),Z6016,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3635,(R Z6737 u74 74),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4055,(R Z6922 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5060 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1975 u110 110),(R Z5526 u114 114),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R u56 Z2902 56) u64 64),Z6260,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4274 u90 90),(R Z7102 u74 74),(R u1 Z392 1)⟩,⟨Z1389,(R Z5150 u84 84),Z1389,Z1389⟩,⟨(R u107 Z2219 107),(R Z5657 u114 114),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6428,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z723 7),Z4582,(R (R (R Z7413 u16 16) u28 28) u80 80),(R u7 Z723 7)⟩,⟨Z1634,Z5264,Z1634,Z1634⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z5841 u114 114),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3495,(R Z6602 u99 99),Z3495,Z3495⟩⟩,⟨⟨Z977,(R Z4942 u90 90),(R Z7578 u28 28),Z977⟩,⟨Z1833,(R Z5375 u90 90),Z1833,Z1833⟩,⟨(R (R Z2713 u114 114) u120 120),Z6060,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3679,(R Z6769 u28 28),Z3679,Z3679⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3710,(R (R (R Z6783 u16 16) u28 28) u80 80),(R u1 Z6 1)⟩,⟨Z989,(R Z4950 u90 90),Z7608,Z989⟩,⟨Z1855,(R Z5390 u90 90),Z1855,Z1855⟩,⟨Z2719,(R Z6076 u99 99),Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4064,(R (R Z6933 u16 16) u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5067 u84 84) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1986 7),(R Z5536 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),Z6284,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4288 u90 90),(R Z7123 u74 74),(R u65 Z430 65)⟩,⟨Z1427,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1427,Z1427⟩,⟨(R u107 (R Z2236 u99 99) 107),Z5668,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨(R u62 Z3181 62),Z6442,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4587 u63 63) u127 127),(R (R Z7428 u16 16) u80 80),(R u71 Z748 71)⟩,⟨Z1650,Z5273,Z1650,Z1650⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z5853 u114 114),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3506,Z6616,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3764,Z6807,(R u65 Z29 65)⟩,⟨Z1064,Z4981,(R (R Z7741 u28 28) u99 99),Z1064⟩,⟨Z1876,Z5424,Z1876,Z1876⟩,⟨Z2766,(R Z6118 u74 74),Z2766,Z2766⟩⟩,⟨⟨Z290,(R (R Z4119 u63 63) u127 127),Z6980,Z290⟩,⟨Z1210,(R Z5089 u84 84),Z1210,Z1210⟩,⟨Z2041,(R (R Z5571 u63 63) u127 127),Z2041,Z2041⟩,⟨(R u121 Z2956 121),(R (R (R Z6322 u16 16) u80 80) u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z561 12),Z4356,(R Z7168 u74 74),(R u12 Z561 12)⟩,⟨Z1484,(R Z5188 u84 84),Z1484,Z1484⟩,⟨(R u12 Z2262 12),(R (R Z5704 u63 63) u127 127),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3317,Z6488,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4670 u63 63) u127 127),(R (R Z7456 u16 16) u80 80),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),(R (R Z5309 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2576,(R Z5959 u74 74),Z2576,Z2576⟩,⟨Z3547,Z6656,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3827,(R Z6842 u28 28),(R u65 Z62 65)⟩,⟨(R Z1100 u30 30),Z5010,(R Z7799 u99 99),(R Z1100 u30 30)⟩,⟨Z1918,Z5471,Z1918,Z1918⟩,⟨(R u126 Z2806 126),(R Z6163 u74 74),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4175 u84 84),(R (R (R Z7069 u16 16) u74 74) u80 80),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R Z5110 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2081 u120 120),Z5609,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3020 57),Z6359,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z631,Z4431,(R (R Z7294 u16 16) u80 80),Z631⟩,⟨Z1554,Z5211,Z1554,Z1554⟩,⟨(R Z2316 u46 46),Z5748,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3357,Z6524,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4720 u63 63) u127 127),(R (R Z7479 u16 16) u80 80),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1756,(R (R Z5334 u90 90) u114 114),Z1756,Z1756⟩,⟨Z2646,(R Z5992 u28 28),Z2646,Z2646⟩,⟨Z3610,Z6712,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3868,(R Z6868 u99 99),(R u12 Z158 12)⟩,⟨Z1125,(R Z5042 u114 114),Z1125,Z1125⟩,⟨(R Z1950 u46 46),Z5511,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 Z2881 56),Z6216,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u7 Z338 7),Z4228,(R Z7087 u74 74),(R u7 Z338 7)⟩,⟨Z1369,(R Z5133 u84 84),Z1369,Z1369⟩,⟨Z2136,(R Z5639 u114 114),Z2136,Z2136⟩,⟨Z3104,Z6402,Z3104,Z3104⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4539,Z7383,(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R Z1601 u127 127),Z5242,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u107 Z2428 107),(R (R Z5788 u63 63) u127 127),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3433,(R Z6562 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z958,(R (R (R Z4920 u63 63) u84 84) u127 127),Z7516,Z958⟩,⟨Z1821,(R Z5356 u90 90),Z1821,Z1821⟩,⟨(R u56 Z2677 56),Z6028,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3651,(R Z6743 u74 74),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3733,(R (R Z6788 u16 16) u80 80),(R u1 Z17 1)⟩,⟨Z1023,Z4961,(R Z7633 u28 28),Z1023⟩,⟨Z1859,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1859,Z1859⟩,⟨Z2735,Z6082,Z2735,Z2735⟩⟩,⟨⟨Z262,Z4083,(R (R Z6938 u16 16) u80 80),Z262⟩,⟨(R u71 Z1169 71),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1993 7),Z5544,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2944 57),(R (R Z6298 u16 16) u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u12 Z452 12),(R (R (R Z4310 u63 63) u90 90) u127 127),(R (R Z7132 u28 28) u74 74),(R u12 Z452 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5168 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u107 (R Z2240 u99 99) 107),(R Z5681 u114 114),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨(R u126 Z3199 126),Z6452,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4627 u114 114),(R (R Z7438 u16 16) u80 80),(R u1 Z814 1)⟩,⟨(R Z1656 u80 80),Z5288,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2507,(R (R (R Z5859 u63 63) u114 114) u127 127),Z2507,Z2507⟩,⟨Z3517,Z6628,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,Z6814,(R u65 Z33 65)⟩,⟨Z1073,Z4986,(R (R Z7749 u28 28) u99 99),Z1073⟩,⟨Z1893,(R (R Z5430 u63 63) u127 127),Z1893,Z1893⟩,⟨Z2771,(R (R Z6130 u28 28) u74 74),Z2771,Z2771⟩⟩,⟨⟨Z294,(R (R Z4126 u84 84) u90 90),(R Z6995 u28 28),Z294⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5095 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2052,Z5577,Z2052,Z2052⟩,⟨(R u121 Z2960 121),(R (R Z6330 u16 16) u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z602,Z4376,(R (R (R Z7192 u16 16) u28 28) u80 80),Z602⟩,⟨Z1495,(R Z5194 u90 90),Z1495,Z1495⟩,⟨(R u107 Z2273 107),Z5712,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3322,(R Z6496 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z864,(R Z4679 u114 114),(R (R (R Z7461 u16 16) u80 80) u99 99),Z864⟩,⟨Z1723,(R Z5316 u90 90),Z1723,Z1723⟩,⟨Z2585,(R (R Z5970 u16 16) u80 80),Z2585,Z2585⟩,⟨Z3566,Z6666,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3832,(R Z6846 u28 28),(R u65 Z68 65)⟩,⟨Z1105,(R Z5015 u114 114),(R Z7823 u99 99),Z1105⟩,⟨Z1922,(R (R Z5487 u63 63) u127 127),Z1922,Z1922⟩,⟨Z2825,(R (R Z6176 u16 16) u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R (R Z7073 u16 16) u74 74) u80 80),(R u71 Z325 71)⟩,⟨Z1296,(R Z5116 u84 84),Z1296,Z1296⟩,⟨(R u57 Z2091 57),(R (R Z5616 u63 63) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6368,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z641,Z4484,(R (R (R Z7300 u16 16) u80 80) u99 99),Z641⟩,⟨Z1574,(R Z5216 u114 114),Z1574,Z1574⟩,⟨Z2332,(R Z5762 u114 114),Z2332,Z2332⟩,⟨Z3375,(R Z6535 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z919,(R Z4904 u84 84),Z7490,Z919⟩,⟨(R Z1762 u114 114),(R Z5341 u90 90),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R Z2663 u99 99),(R Z6002 u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3616,(R Z6724 u99 99),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3876,(R (R (R Z6886 u16 16) u74 74) u80 80),(R (R Z188 u76 76) u84 84)⟩,⟨Z1129,(R (R Z5050 u63 63) u127 127),Z1129,Z1129⟩,⟨Z1957,Z5516,Z1957,Z1957⟩,⟨(R u56 Z2888 56),(R (R Z6236 u16 16) u80 80),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z361 71),Z4248,(R Z7091 u74 74),(R u71 Z361 71)⟩,⟨Z1374,(R Z5140 u84 84),Z1374,Z1374⟩,⟨Z2160,Z5645,Z2160,Z2160⟩,⟨Z3118,(R Z6412 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R (R Z703 u74 74) u110 110),Z4559,(R (R Z7400 u16 16) u80 80),(R (R Z703 u74 74) u110 110)⟩,⟨(R Z1605 u127 127),Z5248,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u107 Z2434 107),(R (R (R Z5827 u63 63) u114 114) u127 127),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3446,(R Z6576 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R Z967 u84 84),Z4935,(R Z7525 u28 28),(R Z967 u84 84)⟩,⟨Z1825,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1825,Z1825⟩,⟨Z2681,Z6046,Z2681,Z2681⟩,⟨Z3665,(R (R Z6749 u16 16) u80 80),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,Z6794,(R u65 Z21 65)⟩,⟨Z1047,Z4968,(R Z7688 u28 28),Z1047⟩,⟨Z1863,(R (R Z5403 u90 90) u114 114),Z1863,Z1863⟩,⟨Z2746,Z6094,Z2746,Z2746⟩⟩,⟨⟨Z269,Z4095,(R (R Z6942 u16 16) u80 80),Z269⟩,⟨(R u71 Z1175 71),(R (R Z5077 u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2007 71),Z5559,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2948 57),(R (R Z6308 u16 16) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z493,Z4328,(R Z7146 u74 74),Z493⟩,⟨Z1459,(R Z5176 u84 84),Z1459,Z1459⟩,⟨Z2254,Z5689,Z2254,Z2254⟩,⟨(R u126 Z3204 126),Z6464,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z828 1),Z4644,(R (R (R Z7445 u16 16) u28 28) u80 80),(R u1 Z828 1)⟩,⟨(R u1 Z1663 1),Z5294,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2544 121),Z5878,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3524,(R Z6638 u99 99),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3789,Z6825,(R u1 Z37 1)⟩,⟨Z1077,Z4994,(R Z7754 u28 28),Z1077⟩,⟨Z1899,(R (R Z5453 u63 63) u127 127),Z1899,Z1899⟩,⟨(R u62 Z2780 62),(R Z6140 u74 74),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4149 u84 84),(R (R (R Z7038 u16 16) u74 74) u80 80),(R u7 Z304 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2067,(R (R Z5586 u63 63) u127 127),Z2067,Z2067⟩,⟨(R u121 Z2964 121),(R (R Z6342 u16 16) u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z609,Z4396,(R (R Z7198 u16 16) u80 80),Z609⟩,⟨Z1499,(R Z5200 u90 90),Z1499,Z1499⟩,⟨Z2280,Z5733,Z2280,Z2280⟩,⟨Z3328,Z6504,Z3328,Z3328⟩⟩,⟨⟨Z879,Z4696,(R (R (R Z7468 u16 16) u80 80) u99 99),Z879⟩,⟨Z1734,(R (R Z5321 u90 90) u114 114),Z1734,Z1734⟩,⟨Z2620,Z5978,Z2620,Z2620⟩,⟨Z3572,Z6682,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3858,Z6858,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1112,(R (R Z5020 u63 63) u127 127),Z1112,Z1112⟩,⟨Z1928,(R Z5494 u114 114),Z1928,Z1928⟩,⟨Z2863,Z6190,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z329 71),Z4199,(R (R (R Z7077 u16 16) u74 74) u80 80),(R u71 Z329 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5121 u84 84) u114 114),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2115 121),Z5630,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6378,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z649,Z4499,Z7309,Z649⟩,⟨Z1580,(R Z5229 u114 114),Z1580,Z1580⟩,⟨(R Z2342 u110 110),(R (R Z5773 u63 63) u127 127),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3384,(R (R Z6544 u28 28) u99 99),Z3384,Z3384⟩⟩,⟨⟨Z926,(R Z4908 u84 84),Z7499,Z926⟩,⟨(R Z1787 u43 43),(R (R Z5346 u90 90) u114 114),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u56 Z2667 56),Z6010,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3620,(R Z6734 u74 74),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3881,(R (R Z6917 u16 16) u80 80),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),(R (R Z5057 u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1971 u110 110),Z5522,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u56 Z2897 56),Z6248,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4266 u90 90),(R Z7098 u74 74),(R u71 Z367 71)⟩,⟨Z1384,(R Z5146 u84 84),Z1384,Z1384⟩,⟨(R (R Z2185 u74 74) u110 110),(R (R Z5652 u63 63) u127 127),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3123,(R Z6422 u99 99),Z3123,Z3123⟩⟩,⟨⟨(R u7 Z719 7),(R Z4568 u114 114),(R (R Z7407 u16 16) u80 80),(R u7 Z719 7)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5261,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2454,(R (R Z5834 u63 63) u127 127),Z2454,Z2454⟩,⟨Z3456,Z6592,Z3456,Z3456⟩⟩,⟨⟨Z973,(R Z4939 u90 90),Z7533,Z973⟩,⟨Z1829,(R Z5371 u90 90),Z1829,Z1829⟩,⟨(R u56 Z2685 56),Z6054,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3674,Z6761,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R Z6799 u99 99),(R u65 Z25 65)⟩,⟨Z1056,(R Z4973 u114 114),(R Z7693 u28 28),Z1056⟩,⟨(R Z1868 u99 99),(R (R (R Z5411 u63 63) u90 90) u127 127),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2757,(R (R (R Z6110 u16 16) u74 74) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z285,Z4106,Z6955,Z285⟩,⟨(R u56 Z1195 56),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u71 Z2019 71),Z5564,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2952 121),(R (R Z6314 u16 16) u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z540 u76 76),Z4340,(R (R Z7153 u74 74) u99 99),(R Z540 u76 76)⟩,⟨(R Z1470 u30 30),(R (R Z5181 u84 84) u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u12 Z2258 12),(R (R (R Z5697 u63 63) u114 114) u127 127),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u126 Z3302 126),Z6476,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4651 u114 114),(R (R (R Z7449 u16 16) u28 28) u80 80),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),(R Z5301 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2551 121),Z5930,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3533,(R Z6648 u99 99),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3806,Z6835,(R u1 Z41 1)⟩,⟨Z1086,Z5005,(R Z7764 u28 28),Z1086⟩,⟨Z1905,Z5466,Z1905,Z1905⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6152 u74 74),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4160 u84 84),(R (R (R Z7053 u16 16) u74 74) u80 80),(R u7 Z314 7)⟩,⟨(R u57 Z1253 57),(R Z5105 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2077 u120 120),Z5601,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6352,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z623,Z4407,(R Z7238 u28 28),Z623⟩,⟨(R u126 Z1541 126),(R Z5204 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2295,(R Z5741 u114 114),Z2295,Z2295⟩,⟨Z3341,Z6512,Z3341,Z3341⟩⟩,⟨⟨Z887,Z4714,(R (R Z7474 u16 16) u80 80),Z887⟩,⟨Z1743,(R Z5329 u90 90),Z1743,Z1743⟩,⟨Z2632,Z5986,Z2632,Z2632⟩,⟨Z3594,Z6700,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3862,(R Z6864 u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1119,(R (R Z5035 u63 63) u127 127),Z1119,Z1119⟩,⟨Z1940,(R (R Z5502 u63 63) u127 127),Z1940,Z1940⟩,⟨(R Z2874 u120 120),Z6200,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4216,(R Z7083 u74 74),(R u71 Z333 71)⟩,⟨Z1359,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1359,Z1359⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5634,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6392,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z657,Z4515,Z7338,Z657⟩,⟨Z1585,Z5237,Z1585,Z1585⟩,⟨Z2347,(R (R (R Z5778 u63 63) u114 114) u127 127),Z2347,Z2347⟩,⟨Z3390,(R Z6552 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z941,(R Z4914 u84 84),Z7510,Z941⟩,⟨(R Z1791 u43 43),(R (R (R Z5351 u63 63) u90 90) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u56 Z2672 56),Z6020,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3642,(R (R Z6738 u28 28) u74 74),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4056,(R Z6925 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5062 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1976 u110 110),Z5528,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R u56 Z2903 56) u64 64),Z6264,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4275 u90 90),(R Z7103 u74 74),(R u1 Z398 1)⟩,⟨Z1390,(R (R Z5151 u84 84) u114 114),Z1390,Z1390⟩,⟨(R u107 Z2221 107),Z5661,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6430,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z725 7),Z4583,(R (R Z7417 u16 16) u80 80),(R u7 Z725 7)⟩,⟨Z1637,Z5266,Z1637,Z1637⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z5842 u63 63) u114 114) u127 127),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3498,(R Z6604 u99 99),Z3498,Z3498⟩⟩,⟨⟨Z980,(R Z4944 u90 90),Z7584,Z980⟩,⟨Z1834,(R (R Z5376 u90 90) u114 114),Z1834,Z1834⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6062 u28 28),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3689,(R Z6772 u99 99),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3712,(R (R Z6785 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R Z992 u28 28),(R (R (R Z4951 u63 63) u90 90) u127 127),Z7623,(R Z992 u28 28)⟩,⟨Z1856,(R (R Z5391 u90 90) u114 114),Z1856,Z1856⟩,⟨Z2723,Z6078,Z2723,Z2723⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4076,(R (R Z6934 u16 16) u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5068 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1987 7),Z5538,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),Z6292,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4291 u90 90) u114 114),(R Z7124 u74 74),(R u65 Z431 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5165 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u107 (R Z2237 u99 99) 107),Z5670,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6444,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4588 u63 63) u127 127),(R (R (R Z7434 u16 16) u28 28) u80 80),(R u71 Z749 71)⟩,⟨(R Z1653 u80 80),Z5275,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z5855 u114 114),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3509,Z6620,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3775,(R Z6808 u28 28),(R u65 Z30 65)⟩,⟨Z1067,Z4983,(R Z7743 u28 28),Z1067⟩,⟨Z1879,(R Z5425 u114 114),Z1879,Z1879⟩,⟨Z2767,(R Z6120 u74 74),Z2767,Z2767⟩⟩,⟨⟨Z291,(R (R Z4120 u63 63) u127 127),(R Z6982 u28 28),Z291⟩,⟨Z1222,(R Z5091 u84 84),Z1222,Z1222⟩,⟨(R u56 Z2042 56),(R Z5573 u114 114),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2957 121),(R (R (R Z6324 u16 16) u80 80) u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),Z4364,Z7176,(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨Z1485,(R (R (R Z5189 u63 63) u84 84) u127 127),Z1485,Z1485⟩,⟨(R u107 Z2269 107),(R (R Z5707 u63 63) u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3318,Z6492,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4671 u63 63) u127 127),(R (R Z7457 u16 16) u80 80),(R u65 Z854 65)⟩,⟨(R Z1706 u99 99),(R (R Z5312 u63 63) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2581,(R Z5960 u74 74),Z2581,Z2581⟩,⟨Z3550,Z6658,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3828,(R Z6843 u28 28),(R u65 Z64 65)⟩,⟨(R Z1101 u30 30),(R (R Z5011 u63 63) u127 127),(R Z7801 u99 99),(R Z1101 u30 30)⟩,⟨Z1919,(R (R Z5472 u63 63) u127 127),Z1919,Z1919⟩,⟨(R u126 Z2807 126),(R Z6164 u74 74),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4176 u84 84),(R (R (R Z7070 u16 16) u74 74) u80 80),(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),(R Z5111 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2082 u120 120),Z5610,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3022 57),Z6360,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z632,(R (R Z4467 u63 63) u127 127),(R (R Z7295 u16 16) u80 80),Z632⟩,⟨Z1558,Z5212,Z1558,Z1558⟩,⟨(R Z2318 u46 46),(R (R Z5749 u63 63) u127 127),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3359,Z6526,Z3359,Z3359⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z4730 u63 63) u127 127),(R (R Z7481 u16 16) u80 80),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z1759 u114 114),(R Z5335 u90 90),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2652,Z5996,Z2652,Z2652⟩,⟨Z3613,Z6714,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z160,Z3873,Z6874,Z160⟩,⟨Z1126,(R Z5043 u114 114),Z1126,Z1126⟩,⟨Z1951,Z5513,Z1951,Z1951⟩,⟨(R u56 Z2882 56),Z6224,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4231 u114 114),(R (R Z7088 u74 74) u99 99),(R u7 Z340 7)⟩,⟨Z1370,(R Z5136 u84 84),Z1370,Z1370⟩,⟨Z2151,(R Z5641 u114 114),Z2151,Z2151⟩,⟨Z3114,Z6404,Z3114,Z3114⟩⟩,⟨⟨(R (R (R Z700 u74 74) u80 80) u110 110),Z4540,Z7390,(R (R (R Z700 u74 74) u80 80) u110 110)⟩,⟨(R Z1602 u127 127),Z5245,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2429,(R Z5817 u114 114),Z2429,Z2429⟩,⟨Z3437,(R Z6563 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z961,(R Z4921 u90 90),Z7517,Z961⟩,⟨Z1822,(R (R Z5357 u90 90) u114 114),Z1822,Z1822⟩,⟨(R u56 Z2678 56),Z6036,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3653,(R Z6744 u74 74),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R (R Z6789 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z1032,(R (R Z4965 u63 63) u127 127),Z7639,Z1032⟩,⟨Z1860,(R (R Z5397 u90 90) u114 114),Z1860,Z1860⟩,⟨Z2740,Z6084,Z2740,Z2740⟩⟩,⟨⟨Z264,Z4084,(R (R (R Z6939 u16 16) u80 80) u99 99),Z264⟩,⟨(R u71 Z1171 71),(R (R Z5073 u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1995 7),(R Z5545 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),(R (R Z6300 u16 16) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z453 12),(R (R (R Z4311 u63 63) u90 90) u127 127),(R (R Z7135 u28 28) u74 74),(R u12 Z453 12)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5170 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z5685,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R u126 Z3200 126),(R Z6455 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4628 u114 114),(R (R Z7439 u16 16) u80 80),(R u1 Z817 1)⟩,⟨(R Z1657 u80 80),Z5290,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u57 Z2509 57),(R (R (R Z5862 u63 63) u114 114) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3519,(R Z6632 u99 99),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3782,Z6816,(R u65 Z34 65)⟩,⟨Z1074,Z4989,(R (R Z7750 u28 28) u99 99),Z1074⟩,⟨Z1894,Z5432,Z1894,Z1894⟩,⟨Z2772,(R (R Z6132 u28 28) u74 74),Z2772,Z2772⟩⟩,⟨⟨Z295,(R Z4136 u84 84),(R Z6999 u28 28),Z295⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5096 u84 84) u114 114),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2057,(R (R Z5580 u63 63) u127 127),Z2057,Z2057⟩,⟨(R u121 Z2961 121),(R (R Z6332 u16 16) u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z603,Z4383,(R (R (R Z7195 u16 16) u80 80) u99 99),Z603⟩,⟨Z1496,(R Z5195 u90 90),Z1496,Z1496⟩,⟨(R u107 Z2274 107),Z5715,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3323,Z6498,Z3323,Z3323⟩⟩,⟨⟨Z873,(R Z4688 u114 114),(R (R Z7462 u16 16) u80 80),Z873⟩,⟨Z1724,(R Z5317 u90 90),Z1724,Z1724⟩,⟨Z2586,(R (R Z5972 u16 16) u80 80),Z2586,Z2586⟩,⟨Z3568,Z6670,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3833,(R Z6847 u28 28),(R u65 Z71 65)⟩,⟨Z1108,Z5016,(R Z7825 u99 99),Z1108⟩,⟨Z1923,(R Z5488 u114 114),Z1923,Z1923⟩,⟨(R u56 Z2826 56),Z6178,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4188 u63 63) u84 84) u127 127),(R (R (R Z7074 u16 16) u74 74) u80 80),(R u71 Z326 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5117 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2100 57),Z5625,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3048 121),Z6370,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z644,(R Z4491 u114 114),(R (R Z7301 u16 16) u80 80),Z644⟩,⟨(R Z1577 u63 63),(R (R Z5221 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2334,(R (R Z5767 u63 63) u127 127),Z2334,Z2334⟩,⟨Z3378,(R Z6536 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z921,(R (R Z4905 u84 84) u90 90),(R Z7491 u28 28),Z921⟩,⟨(R Z1763 u114 114),(R Z5342 u90 90),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2664 u99 99),(R Z6004 u99 99),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3617,Z6727,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3877,(R Z6893 u74 74),(R Z189 u76 76)⟩,⟨(R u7 Z1132 7),Z5052,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1962,Z5517,Z1962,Z1962⟩,⟨(R u56 Z2890 56),Z6244,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4251 u63 63) u127 127),(R Z7093 u74 74),(R u71 Z363 71)⟩,⟨Z1375,(R Z5141 u84 84),Z1375,Z1375⟩,⟨(R Z2161 u46 46),(R (R Z5646 u63 63) u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3119,Z6416,Z3119,Z3119⟩⟩,⟨⟨(R (R (R Z704 u74 74) u80 80) u110 110),Z4560,(R (R (R Z7401 u16 16) u28 28) u80 80),(R (R (R Z704 u74 74) u80 80) u110 110)⟩,⟨Z1606,Z5251,Z1606,Z1606⟩,⟨(R u107 Z2438 107),Z5828,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3451,Z6580,Z3451,Z3451⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z4936 u63 63) u127 127),(R Z7526 u28 28),(R Z968 u84 84)⟩,⟨Z1826,(R Z5363 u90 90),Z1826,Z1826⟩,⟨Z2682,Z6048,Z2682,Z2682⟩,⟨Z3666,Z6756,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,Z6795,(R u65 Z22 65)⟩,⟨Z1049,Z4969,(R Z7689 u28 28),Z1049⟩,⟨Z1864,(R (R Z5404 u90 90) u114 114),Z1864,Z1864⟩,⟨Z2749,Z6098,Z2749,Z2749⟩⟩,⟨⟨Z270,Z4096,Z6948,Z270⟩,⟨Z1177,(R (R Z5078 u84 84) u90 90),Z1177,Z1177⟩,⟨(R u71 Z2012 71),(R Z5560 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2949 121),(R (R (R Z6310 u16 16) u28 28) u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4330,(R Z7147 u74 74),(R Z519 u43 43)⟩,⟨Z1461,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1461,Z1461⟩,⟨(R u12 Z2255 12),Z5691,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u126 Z3206 126),(R Z6468 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4646 u63 63) u127 127),(R (R (R (R Z7446 u16 16) u28 28) u80 80) u99 99),(R u1 Z830 1)⟩,⟨(R u1 Z1666 1),Z5296,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z5902,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3527,(R Z6640 u99 99),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3801,(R Z6829 u28 28),(R u1 Z38 1)⟩,⟨Z1079,Z4995,(R Z7757 u28 28),Z1079⟩,⟨Z1900,Z5454,Z1900,Z1900⟩,⟨(R u62 Z2781 62),(R (R Z6142 u74 74) u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4150 u84 84),(R Z7039 u74 74),(R u7 Z305 7)⟩,⟨(R u57 Z1242 57),(R Z5102 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2069,Z5590,Z2069,Z2069⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6346 u16 16) u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z615,(R Z4399 u114 114),(R (R Z7200 u16 16) u80 80),Z615⟩,⟨(R u126 Z1530 126),(R Z5201 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2282,Z5736,Z2282,Z2282⟩,⟨Z3333,(R Z6506 u99 99),Z3333,Z3333⟩⟩,⟨⟨Z882,Z4704,(R (R (R Z7469 u16 16) u80 80) u99 99),Z882⟩,⟨Z1735,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1735,Z1735⟩,⟨Z2623,Z5980,Z2623,Z2623⟩,⟨Z3589,Z6686,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3859,Z6859,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,Z5029,Z1114,Z1114⟩,⟨Z1931,(R Z5495 u114 114),Z1931,Z1931⟩,⟨Z2864,Z6192,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z330 71),Z4200,(R (R (R Z7078 u16 16) u74 74) u80 80),(R u71 Z330 71)⟩,⟨Z1341,(R Z5122 u84 84),Z1341,Z1341⟩,⟨(R u121 Z2117 121),(R (R Z5631 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,Z6380,Z3071,Z3071⟩⟩,⟨⟨Z650,Z4508,(R Z7310 u28 28),Z650⟩,⟨Z1581,Z5231,Z1581,Z1581⟩,⟨(R Z2344 u110 110),(R Z5774 u114 114),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3385,(R Z6548 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z932,(R Z4910 u84 84),Z7501,Z932⟩,⟨Z1788,(R Z5347 u90 90),Z1788,Z1788⟩,⟨Z2668,Z6012,Z2668,Z2668⟩,⟨Z3632,(R Z6735 u74 74),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z194,Z3914,Z6919,Z194⟩,⟨(R u7 Z1141 7),(R Z5058 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1972 u110 110),Z5524,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R u56 Z2899 56) u64 64),Z6252,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4267 u90 90),(R Z7099 u74 74),(R u71 Z370 71)⟩,⟨Z1386,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1386,Z1386⟩,⟨(R (R Z2187 u74 74) u110 110),Z5653,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3124,(R Z6424 u99 99),Z3124,Z3124⟩⟩,⟨⟨(R u7 Z720 7),Z4570,(R (R Z7409 u16 16) u80 80),(R u7 Z720 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5262 u114 114),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2459,(R (R Z5837 u63 63) u127 127),Z2459,Z2459⟩,⟨Z3458,Z6596,Z3458,Z3458⟩⟩,⟨⟨Z974,(R Z4940 u90 90),Z7542,Z974⟩,⟨Z1830,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1830,Z1830⟩,⟨Z2686,Z6056,Z2686,Z2686⟩,⟨Z3675,(R (R Z6764 u16 16) u80 80),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,Z6801,(R u65 Z26 65)⟩,⟨Z1058,Z4975,(R Z7695 u28 28),Z1058⟩,⟨(R Z1869 u99 99),(R Z5413 u90 90),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2758,(R (R (R Z6111 u16 16) u74 74) u80 80),Z2758,Z2758⟩⟩,⟨⟨Z287,Z4108,Z6957,Z287⟩,⟨(R u56 Z1197 56),(R (R Z5086 u84 84) u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2023 71),(R (R Z5565 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2953 121),(R (R Z6316 u16 16) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u12 Z548 12),Z4344,(R Z7158 u74 74),(R u12 Z548 12)⟩,⟨(R Z1472 u30 30),(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2259,Z5700,Z2259,Z2259⟩,⟨(R u126 Z3303 126),Z6480,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4652 u114 114),(R (R (R Z7451 u16 16) u28 28) u80 80),(R u65 Z847 65)⟩,⟨(R u65 Z1694 65),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2556 u114 114),Z5954,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3534,(R Z6650 u99 99),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3809,Z6837,(R u1 Z42 1)⟩,⟨Z1088,(R Z5006 u114 114),(R Z7765 u28 28),Z1088⟩,⟨Z1908,(R Z5467 u114 114),Z1908,Z1908⟩,⟨(R u62 Z2789 62),(R Z6154 u74 74),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4162 u84 84),(R Z7054 u74 74),(R u7 Z317 7)⟩,⟨(R u57 Z1254 57),(R Z5107 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2078,(R Z5602 u114 114),Z2078,Z2078⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6354,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z625,Z4416,(R Z7252 u28 28),Z625⟩,⟨(R u126 Z1542 126),(R Z5206 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2308,(R (R (R Z5742 u63 63) u114 114) u127 127),Z2308,Z2308⟩,⟨Z3351,Z6514,Z3351,Z3351⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4716,(R (R Z7475 u16 16) u80 80),(R (R Z911 u84 84) u90 90)⟩,⟨Z1749,(R Z5330 u90 90),Z1749,Z1749⟩,⟨Z2635,Z5988,Z2635,Z2635⟩,⟨Z3595,Z6702,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z141,Z3863,(R Z6865 u99 99),Z141⟩,⟨Z1121,(R Z5036 u114 114),Z1121,Z1121⟩,⟨(R Z1945 u46 46),(R (R Z5505 u63 63) u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z6208 u99 99),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z334,Z4223,(R Z7084 u74 74),Z334⟩,⟨(R Z1363 u28 28),(R Z5127 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5636,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6394,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4516,Z7348,(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1590,Z5239,Z1590,Z1590⟩,⟨Z2401,(R (R Z5782 u63 63) u127 127),Z2401,Z2401⟩,⟨Z3422,(R Z6554 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z942,(R (R Z4915 u84 84) u114 114),(R Z7512 u28 28),Z942⟩,⟨Z1818,(R Z5352 u90 90),Z1818,Z1818⟩,⟨(R u56 Z2673 56),Z6022,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3644,(R Z6739 u74 74),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4058 u90 90),Z6926,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5063 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,Z5530,Z1977,Z1977⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z6268 u99 99),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4276 u90 90),(R (R Z7108 u28 28) u74 74),(R u65 Z424 65)⟩,⟨Z1391,(R Z5152 u84 84),Z1391,Z1391⟩,⟨(R u107 Z2222 107),(R (R Z5662 u63 63) u127 127),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6432,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4584,(R (R Z7419 u16 16) u80 80),(R u71 Z742 71)⟩,⟨Z1639,(R (R Z5267 u63 63) u127 127),Z1639,Z1639⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z5846 u63 63) u127 127),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3500,Z6610,Z3500,Z3500⟩⟩,⟨⟨Z982,(R Z4945 u90 90),Z7586,Z982⟩,⟨Z1836,(R Z5377 u90 90),Z1836,Z1836⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6068,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3691,(R (R Z6779 u16 16) u80 80),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3713,(R (R (R Z6786 u16 16) u80 80) u99 99),(R u1 Z15 1)⟩,⟨(R Z994 u28 28),Z4955,Z7625,(R Z994 u28 28)⟩,⟨Z1857,(R Z5393 u90 90),Z1857,Z1857⟩,⟨Z2729,Z6079,Z2729,Z2729⟩⟩,⟨⟨Z247,Z4079,(R (R Z6935 u16 16) u80 80),Z247⟩,⟨(R u71 Z1165 71),(R Z5069 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),(R (R Z5541 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2942 57),(R (R Z6294 u16 16) u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4294 u90 90),(R (R Z7129 u28 28) u74 74),(R Z436 u74 74)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5166 u84 84) u114 114),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2238 107),(R (R Z5671 u63 63) u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3195 126),Z6448,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4623,(R (R Z7436 u16 16) u80 80),(R u71 Z751 71)⟩,⟨Z1654,(R (R Z5276 u63 63) u127 127),Z1654,Z1654⟩,⟨(R (R Z2504 u80 80) u110 110),(R (R (R Z5856 u63 63) u114 114) u127 127),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3512,Z6622,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,(R Z6811 u99 99),(R u65 Z31 65)⟩,⟨Z1070,Z4984,(R Z7744 u28 28),Z1070⟩,⟨Z1885,Z5426,Z1885,Z1885⟩,⟨Z2769,(R Z6122 u74 74),Z2769,Z2769⟩⟩,⟨⟨Z292,(R Z4123 u84 84),Z6988,Z292⟩,⟨(R Z1229 u84 84),(R Z5092 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u56 Z2044 56),(R Z5575 u114 114),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2958 121),(R (R Z6326 u16 16) u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),(R (R Z4366 u63 63) u127 127),(R Z7178 u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨Z1487,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1487,Z1487⟩,⟨(R u107 Z2270 107),Z5710,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3319,(R Z6494 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z856 65),(R Z4674 u114 114),(R (R Z7458 u16 16) u80 80),(R u65 Z856 65)⟩,⟨Z1712,(R Z5313 u90 90),Z1712,Z1712⟩,⟨Z2582,Z5964,Z2582,Z2582⟩,⟨Z3563,Z6660,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R Z6844 u28 28),(R u65 Z65 65)⟩,⟨(R Z1102 u30 30),Z5013,Z7808,(R Z1102 u30 30)⟩,⟨Z1920,Z5483,Z1920,Z1920⟩,⟨(R u126 Z2818 126),Z6172,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4184 u84 84),(R (R (R Z7071 u16 16) u74 74) u80 80),(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),(R Z5113 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,(R Z5611 u114 114),Z2083,Z2083⟩,⟨(R u57 Z3033 57),(R Z6362 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z635,Z4474,(R (R (R Z7297 u16 16) u28 28) u80 80),Z635⟩,⟨Z1559,Z5214,Z1559,Z1559⟩,⟨(R Z2319 u46 46),(R (R Z5752 u63 63) u127 127),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3372,Z6530,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4731 u63 63) u127 127),(R (R Z7484 u16 16) u80 80),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1760,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1760,Z1760⟩,⟨(R Z2660 u99 99),Z5998,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3614,(R (R Z6716 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3874,Z6876,(R u12 Z161 12)⟩,⟨Z1127,(R Z5045 u114 114),Z1127,Z1127⟩,⟨Z1954,Z5514,Z1954,Z1954⟩,⟨(R u56 Z2884 56),Z6226,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 Z341 7),Z4239,(R Z7089 u74 74),(R u7 Z341 7)⟩,⟨Z1372,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1372,Z1372⟩,⟨(R Z2157 u46 46),(R (R (R Z5642 u63 63) u114 114) u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3115,Z6406,Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z701 u74 74) u80 80) u110 110),Z4548,Z7391,(R (R (R Z701 u74 74) u80 80) u110 110)⟩,⟨(R Z1603 u127 127),(R (R Z5246 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2431,Z5819,Z2431,Z2431⟩,⟨Z3439,(R Z6564 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R Z964 u84 84),Z4927,Z7518,(R Z964 u84 84)⟩,⟨Z1823,(R Z5359 u90 90),Z1823,Z1823⟩,⟨(R u56 Z2679 56),Z6039,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3661,(R Z6746 u74 74),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,(R (R Z6791 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z1044,Z4966,Z7641,Z1044⟩,⟨Z1861,(R Z5399 u90 90),Z1861,Z1861⟩,⟨Z2741,Z6086,Z2741,Z2741⟩⟩,⟨⟨Z267,Z4091,(R (R Z6940 u16 16) u80 80),Z267⟩,⟨(R u71 Z1172 71),(R (R Z5074 u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),Z5549,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),(R (R Z6304 u16 16) u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z456 12),(R (R (R Z4312 u63 63) u90 90) u127 127),(R Z7141 u74 74),(R u12 Z456 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5171 u63 63) u84 84) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2242,(R (R Z5686 u63 63) u127 127),Z2242,Z2242⟩,⟨(R u126 Z3201 126),(R Z6456 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z823 1),Z4635,(R (R Z7442 u16 16) u80 80),(R u1 Z823 1)⟩,⟨(R Z1658 u80 80),(R (R Z5291 u63 63) u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2512 57),(R (R Z5868 u63 63) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3521,(R Z6634 u99 99),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z3783,Z6820,Z35⟩,⟨Z1075,(R (R Z4990 u63 63) u127 127),(R (R Z7751 u28 28) u99 99),Z1075⟩,⟨Z1895,(R (R Z5442 u63 63) u127 127),Z1895,Z1895⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6138 u74 74),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z296,(R Z4142 u84 84),Z7003,Z296⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5097 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2058,Z5582,Z2058,Z2058⟩,⟨(R u121 Z2962 121),(R (R Z6338 u16 16) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z605,Z4391,(R (R Z7196 u16 16) u80 80),Z605⟩,⟨Z1497,(R Z5197 u90 90),Z1497,Z1497⟩,⟨(R u107 Z2276 107),(R (R Z5716 u63 63) u127 127),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3325,Z6500,Z3325,Z3325⟩⟩,⟨⟨Z875,(R (R (R Z4691 u63 63) u114 114) u127 127),(R (R Z7463 u16 16) u80 80),Z875⟩,⟨Z1726,(R Z5319 u90 90),Z1726,Z1726⟩,⟨Z2613,Z5974,Z2613,Z2613⟩,⟨Z3569,Z6672,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3840,(R Z6849 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1109,Z5017,Z7835,Z1109⟩,⟨Z1924,Z5490,Z1924,Z1924⟩,⟨(R u56 Z2829 56),Z6180,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4192 u90 90),(R (R (R (R Z7075 u16 16) u74 74) u80 80) u99 99),(R u71 Z327 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5119 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2102 57),(R Z5626 u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6374 u99 99),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z646,(R Z4492 u114 114),(R (R Z7302 u16 16) u80 80),Z646⟩,⟨(R Z1578 u63 63),Z5223,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2336,(R Z5768 u114 114),Z2336,Z2336⟩,⟨Z3380,(R Z6538 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z922,(R Z4906 u84 84),Z7496,Z922⟩,⟨(R Z1764 u114 114),(R Z5344 u90 90),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R Z2665 u99 99),Z6006,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3618,(R Z6732 u74 74),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3878,(R Z6895 u74 74),(R Z190 u84 84)⟩,⟨(R u7 Z1135 7),(R (R Z5053 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1963,Z5519,Z1963,Z1963⟩,⟨(R u56 Z2891 56),Z6245,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4256 u90 90),(R Z7094 u74 74),(R u71 Z364 71)⟩,⟨Z1378,(R (R Z5142 u84 84) u114 114),Z1378,Z1378⟩,⟨(R Z2162 u46 46),Z5648,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3120,Z6418,Z3120,Z3120⟩⟩,⟨⟨Z705,Z4563,(R (R Z7403 u16 16) u80 80),Z705⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5254,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2440 107),(R (R Z5831 u63 63) u127 127),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3452,Z6582,Z3452,Z3452⟩⟩,⟨⟨Z969,(R Z4937 u90 90),(R Z7527 u28 28),Z969⟩,⟨Z1827,(R (R Z5367 u90 90) u114 114),Z1827,Z1827⟩,⟨(R u56 Z2683 56),Z6050,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3670,Z6758,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3754,(R Z6796 u28 28),(R u65 Z23 65)⟩,⟨Z1051,Z4971,(R (R Z7690 u28 28) u99 99),Z1051⟩,⟨(R Z1866 u99 99),(R (R Z5406 u90 90) u114 114),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2752,Z6100,Z2752,Z2752⟩⟩,⟨⟨Z271,(R Z4098 u114 114),(R Z6949 u28 28),Z271⟩,⟨Z1182,(R (R Z5080 u84 84) u90 90),Z1182,Z1182⟩,⟨(R u71 Z2013 71),Z5561,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2950 121),(R (R (R Z6311 u16 16) u28 28) u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4332,(R Z7148 u74 74),(R u107 Z535 107)⟩,⟨Z1464,(R (R Z5178 u84 84) u114 114),Z1464,Z1464⟩,⟨Z2256,(R (R Z5692 u63 63) u127 127),Z2256,Z2256⟩,⟨(R u126 Z3208 126),Z6471,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4647 u63 63) u127 127),(R (R (R Z7447 u16 16) u28 28) u80 80),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),(R (R Z5297 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),(R Z5915 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3530,(R Z6644 u99 99),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3803,Z6830,(R u1 Z39 1)⟩,⟨Z1082,Z5000,(R Z7760 u28 28),Z1082⟩,⟨Z1902,Z5459,Z1902,Z1902⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6146 u74 74),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4151 u84 84),(R Z7041 u74 74),(R u7 Z306 7)⟩,⟨(R u57 Z1245 57),(R Z5103 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2071,Z5596,Z2071,Z2071⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6348 u16 16) u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z620,(R Z4400 u114 114),Z7204,Z620⟩,⟨(R u126 Z1535 126),(R (R Z5202 u90 90) u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2285,(R (R Z5737 u63 63) u127 127),Z2285,Z2285⟩,⟨Z3335,(R Z6508 u99 99),Z3335,Z3335⟩⟩,⟨⟨Z884,(R (R Z4707 u63 63) u127 127),(R (R (R Z7470 u16 16) u80 80) u99 99),Z884⟩,⟨Z1739,(R Z5327 u90 90),Z1739,Z1739⟩,⟨Z2625,Z5982,Z2625,Z2625⟩,⟨Z3591,Z6688,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3860,Z6861,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1115,Z5031,Z1115,Z1115⟩,⟨Z1934,(R (R (R Z5498 u63 63) u114 114) u127 127),Z1934,Z1934⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z6195 u28 28),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4211,(R (R (R Z7080 u16 16) u74 74) u80 80),(R u71 Z331 71)⟩,⟨Z1352,(R Z5123 u84 84),Z1352,Z1352⟩,⟨(R u121 Z2119 121),(R Z5632 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3092 u64 64),Z6382,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z651,(R (R Z4510 u63 63) u127 127),(R Z7322 u28 28),Z651⟩,⟨Z1582,Z5233,Z1582,Z1582⟩,⟨(R Z2345 u110 110),(R Z5775 u114 114),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3386,(R Z6550 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z938,(R Z4911 u84 84),(R Z7502 u28 28),Z938⟩,⟨(R Z1789 u43 43),(R Z5348 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2670,Z6014,Z2670,Z2670⟩,⟨Z3633,(R Z6736 u74 74),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4052 u84 84),Z6920,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5059 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1974 u110 110),Z5525,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6255 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z387,(R Z4271 u90 90),(R (R Z7100 u74 74) u99 99),Z387⟩,⟨Z1388,(R Z5149 u84 84),Z1388,Z1388⟩,⟨(R (R Z2188 u74 74) u110 110),Z5656,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6426,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z722 7),Z4575,(R (R Z7412 u16 16) u80 80),(R u7 Z722 7)⟩,⟨Z1633,Z5263,Z1633,Z1633⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5839 u114 114),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3491,Z6600,Z3491,Z3491⟩⟩,⟨⟨Z976,(R Z4941 u90 90),Z7559,Z976⟩,⟨Z1831,(R Z5374 u90 90),Z1831,Z1831⟩,⟨Z2700,Z6058,Z2700,Z2700⟩,⟨Z3677,Z6765,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,Z6802,(R u65 Z27 65)⟩,⟨Z1060,Z4977,(R Z7696 u28 28),Z1060⟩,⟨Z1871,(R (R (R Z5414 u63 63) u90 90) u127 127),Z1871,Z1871⟩,⟨Z2761,(R (R (R Z6112 u16 16) u74 74) u80 80),Z2761,Z2761⟩⟩,⟨⟨Z288,Z4114,(R Z6972 u28 28),Z288⟩,⟨(R u56 Z1200 56),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2024 u99 99),(R Z5566 u114 114),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2954 121),(R (R Z6318 u16 16) u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4348 u114 114),(R Z7163 u74 74),(R u12 Z550 12)⟩,⟨Z1476,(R Z5185 u84 84),Z1476,Z1476⟩,⟨(R u12 Z2260 12),(R (R Z5701 u63 63) u127 127),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u126 Z3306 126),Z6484,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z849 65),Z4659,(R (R (R Z7452 u16 16) u28 28) u80 80),(R u65 Z849 65)⟩,⟨(R u65 Z1695 65),Z5305,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2572,Z5956,Z2572,Z2572⟩,⟨Z3545,(R Z6652 u99 99),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3820,(R Z6840 u28 28),(R u1 Z44 1)⟩,⟨Z1095,Z5007,(R Z7768 u28 28),Z1095⟩,⟨Z1911,Z5468,Z1911,Z1911⟩,⟨(R u62 Z2790 62),(R Z6155 u74 74),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4168 u84 84) u114 114),(R Z7055 u74 74),(R u71 Z318 71)⟩,⟨(R u121 Z1274 121),(R Z5108 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2079 u120 120),Z5603,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6356,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z628,(R (R Z4419 u63 63) u127 127),Z7285,Z628⟩,⟨(R u126 Z1546 126),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2310,Z5743,Z2310,Z2310⟩,⟨Z3352,Z6516,Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z4718 u63 63) u127 127),(R (R Z7476 u16 16) u80 80),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1751,(R Z5332 u90 90),Z1751,Z1751⟩,⟨Z2640,(R Z5990 u28 28),Z2640,Z2640⟩,⟨Z3596,Z6708,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3864,(R Z6866 u99 99),(R u12 Z152 12)⟩,⟨Z1123,Z5040,Z1123,Z1123⟩,⟨(R Z1948 u46 46),(R (R Z5508 u63 63) u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6212,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4224,(R (R Z7085 u28 28) u74 74),(R u7 Z335 7)⟩,⟨(R Z1364 u28 28),(R Z5128 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2126 121),(R (R Z5637 u63 63) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3102,Z6398,Z3102,Z3102⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4524,(R (R Z7355 u28 28) u99 99),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1591,Z5240,Z1591,Z1591⟩,⟨Z2403,Z5784,Z2403,Z2403⟩,⟨Z3425,(R Z6555 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z943,(R Z4916 u84 84),Z7513,Z943⟩,⟨Z1819,(R Z5353 u90 90),Z1819,Z1819⟩,⟨Z2675,Z6024,Z2675,Z2675⟩,⟨Z3645,(R Z6740 u74 74),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4059 u90 90),Z6931,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5065 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),(R (R Z5531 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2938 57),Z6271,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4283 u90 90),(R (R Z7118 u28 28) u74 74),(R u65 Z427 65)⟩,⟨Z1392,(R Z5153 u84 84),Z1392,Z1392⟩,⟨(R u107 Z2225 107),Z5664,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6436,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4585 u63 63) u127 127),(R (R Z7421 u16 16) u80 80),(R u71 Z745 71)⟩,⟨Z1641,Z5270,Z1641,Z1641⟩,⟨Z2485,(R (R Z5849 u63 63) u127 127),Z2485,Z2485⟩,⟨Z3501,Z6611,Z3501,Z3501⟩⟩,⟨⟨Z983,(R (R Z4946 u90 90) u114 114),(R Z7593 u28 28),Z983⟩,⟨Z1837,(R Z5380 u90 90),Z1837,Z1837⟩,⟨(R (R Z2716 u84 84) u114 114),Z6071,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3707,(R (R Z6780 u16 16) u80 80),Z3707,Z3707⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37329 ok37329)
