import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s31479 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112160655638556) (lf 90117) (lf 90117)) (node (lf 8707709974640019669132) (lf 1008926169741606952) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14967054487) (lf 1035940071595622476) (lf 14967054487) (lf 14967054487)) (node (lf 141303889002688) (lf 7969849198544423469064) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 112711552835717) (lf 16643981370) (lf 112711552835717) (lf 112711552835717)) (node (lf 136352328261814) (lf 100059450884148) (lf 136352328261814) (lf 136352328261814)) (node (lf 15034212570) (lf 1130485979237498892) (lf 15034212570) (lf 15034212570)) (node (lf 3375413) (lf 6125012668180596998164) (lf 3375413) (lf 3375413))) (node (node (lf 14631010459) (lf 774704906270769180) (lf 14631010459) (lf 14631010459)) (node (lf 15235375299) (lf 1116992771199549494) (lf 15235375299) (lf 15235375299)) (node (lf 15638257865) (lf 1130500274633703462) (lf 15638257865) (lf 15638257865)) (node (lf 3539303) (lf 6051252716781923729434) (lf 3539303) (lf 3539303))) (node (node (lf 29140078370853) (lf 1008892086894460956) (lf 29140078370853) (lf 29140078370853)) (node (lf 42336231399437) (lf 116556688949306) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 118761215402072) (lf 1859763) (lf 1859763)) (node (lf 981870486713761803) (lf 972868784883286054) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 1597603) (lf 14630469672) (lf 1597603) (lf 1597603)) (node (lf 3288703017) (lf 94566456131628) (lf 3288703017) (lf 3288703017)) (node (lf 14564368585) (lf 1117009264277127252) (lf 14564368585) (lf 14564368585)) (node (lf 3211529) (lf 6051198665889813790732) (lf 3211529) (lf 3211529))) (node (node (lf 1712305) (lf 136352864600136) (lf 1712305) (lf 1712305)) (node (lf 69823350956079) (lf 7114014772) (lf 69823350956079) (lf 69823350956079)) (node (lf 9445746397715736690848) (lf 1130507970007253012) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3277119) (lf 720657308937617428) (lf 3277119) (lf 3277119))) (node (node (lf 8117288054694580748428) (lf 8264961085922410414108) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13758931077) (lf 918834386655871030) (lf 13758931077) (lf 13758931077)) (node (lf 109412288176132714901618730) (lf 1130514568553513002) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3424627) (lf 828753601639006240) (lf 3424627) (lf 3424627))) (node (node (lf 126456052375714) (lf 112155286732840) (lf 126456052375714) (lf 126456052375714)) (node (lf 8707854109071898132620) (lf 8265042170506912530496) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023655) (lf 6051198663690790535176) (lf 2023655) (lf 2023655)) (node (lf 94561892663307) (lf 101166881816624) (lf 94561892663307) (lf 94561892663307)))) (node (node (node (lf 10000375941) (lf 11543756844) (lf 10000375941) (lf 10000375941)) (node (lf 29140480991253) (lf 864785694911365164) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765696389844702937114) (lf 136347898544234) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3293463) (lf 828747003226963980) (lf 3293463) (lf 3293463))) (node (node (lf 7748434236364146507923) (lf 126458467762266) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 175926223028256) (lf 954875276826345524) (lf 175926223028256) (lf 175926223028256)) (node (lf 15637979301) (lf 1130494776270176282) (lf 15637979301) (lf 15637979301)) (node (lf 3490121) (lf 6494019607249497178132) (lf 3490121) (lf 3490121))) (node (node (lf 35736342749213) (lf 7527136358968959959068) (lf 35736342749213) (lf 35736342749213)) (node (lf 57730333745221) (lf 1008906380545622070) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826438324303) (lf 138000521347120) (lf 69826438324303) (lf 69826438324303)) (node (lf 3473789) (lf 8560036937906308562980) (lf 3473789) (lf 3473789))) (node (node (lf 58827831861283) (lf 100064014286888) (lf 58827831861283) (lf 58827831861283)) (node (lf 5704933395) (lf 981890280339488832) (lf 5704933395) (lf 5704933395)) (node (lf 1153058410315055288) (lf 8560009900915381501960) (lf 1153058410315055288) (lf 1153058410315055288)) (node (lf 116553870163979) (lf 13960151110) (lf 116553870163979) (lf 116553870163979)))) (node (node (node (lf 1188989886728839174) (lf 112162400469046) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 105015777091735) (lf 8265096202707324796972) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305037) (lf 1130496974085505032) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 936838891842076684) (lf 3162407) (lf 3162407))) (node (node (lf 10256632915856606773254) (lf 85765799608348) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9445602264933595545776) (lf 1035951066443415604) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 127558852821158) (lf 1130507970812559392) (lf 127558852821158) (lf 127558852821158)) (node (lf 3490139) (lf 1044936278552674324) (lf 3490139) (lf 3490139))) (node (node (lf 6644080675) (lf 8486421093999130017820) (lf 6644080675) (lf 6644080675)) (node (lf 1044953874766045320) (lf 1008916274136809530) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 974931) (lf 1130525565012131902) (lf 974931) (lf 974931)) (node (lf 12885426183) (lf 1044925280886259748) (lf 12885426183) (lf 12885426183))) (node (node (lf 11068532859376786292748) (lf 105561572507688) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12544308436063486623764) (lf 1008916274808094792) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2105565) (lf 828759097586614280) (lf 2105565) (lf 2105565)) (node (lf 116556688949259) (lf 1044942872669372484) (lf 116556688949259) (lf 116556688949259))))) (node (node (node (node (lf 155659) (lf 126454307012636) (lf 155659) (lf 155659)) (node (lf 4228259887) (lf 119855223881768) (lf 4228259887) (lf 4228259887)) (node (lf 135254830153938) (lf 1117004866230616140) (lf 135254830153938) (lf 135254830153938)) (node (lf 3219847) (lf 7969876220142187741192) (lf 3219847) (lf 3219847))) (node (node (lf 385055) (lf 116561118134336) (lf 385055) (lf 385055)) (node (lf 32439015923739) (lf 981884780365135924) (lf 32439015923739) (lf 32439015923739)) (node (lf 1585320401457315872) (lf 1130494775330652172) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3506485) (lf 7231817312605183361044) (lf 3506485) (lf 3506485))) (node (node (lf 18143888236565) (lf 918820090991247388) (lf 18143888236565) (lf 18143888236565)) (node (lf 46734412161093) (lf 8043645207327418089526) (lf 46734412161093) (lf 46734412161093)) (node (lf 61030211084387) (lf 1130511269750145062) (lf 61030211084387) (lf 61030211084387)) (node (lf 3457387) (lf 7231844337501482516506) (lf 3457387) (lf 3457387))) (node (node (lf 94569074278532) (lf 85770363551772) (lf 94569074278532) (lf 94569074278532)) (node (lf 12249124496039062568972) (lf 1117012562409111610) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 958549) (lf 138004280246376) (lf 958549) (lf 958549)) (node (lf 1116978477548142603) (lf 1044926380397887526) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 1409359877) (lf 16643981352) (lf 1409359877) (lf 1409359877)) (node (lf 12953460909) (lf 7527091331768779194412) (lf 12953460909) (lf 12953460909)) (node (lf 16711885001) (lf 1035947769519194202) (lf 16711885001) (lf 16711885001)) (node (lf 3178765) (lf 828743704692031500) (lf 3178765) (lf 3178765))) (node (node (lf 1812127763) (lf 123158993305676) (lf 1812127763) (lf 1812127763)) (node (lf 69823216705567) (lf 918839882200645684) (lf 69823216705567) (lf 69823216705567)) (node (lf 6913024067) (lf 1130493676490096662) (lf 6913024067) (lf 6913024067)) (node (lf 3408193) (lf 720657311621971988) (lf 3408193) (lf 3408193))) (node (node (lf 8117414157133615890572) (lf 819740902544556060) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12027628456416746422278) (lf 8265096208204882935862) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7315742765) (lf 138000118693930) (lf 7315742765) (lf 7315742765)) (node (lf 3408249) (lf 101165807747104) (lf 3408249) (lf 3408249))) (node (node (lf 26940786663433) (lf 126450682724392) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989323) (lf 8265060184905422045248) (lf 6375989323) (lf 6375989323)) (node (lf 13872496543863466164312) (lf 7010429355525432049672) (lf 13872496543863466164312) (lf 13872496543863466164312)) (node (lf 94566456066059) (lf 972874282441424944) (lf 94566456066059) (lf 94566456066059)))) (node (node (node (lf 13221666949) (lf 13422362676) (lf 13221666949) (lf 13221666949)) (node (lf 1387172460461588500) (lf 8265042159511796252716) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245066955) (lf 138000118751274) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277083) (lf 936833394283855884) (lf 3277083) (lf 3277083))) (node (node (lf 29139004465157) (lf 126458870415456) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115691389105) (lf 1117004865827602484) (lf 106115691389105) (lf 106115691389105)) (node (lf 129757540286628) (lf 1130507970409906202) (lf 129757540286628) (lf 129757540286628)) (node (lf 3457357) (lf 828759098391920660) (lf 3457357) (lf 3457357))) (node (node (lf 1297071879269629980) (lf 8486367050803601473564) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 12101532535098123534404) (lf 900825483422728250) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7315726385) (lf 16845832262) (lf 7315726385) (lf 7315726385)) (node (lf 3383707) (lf 7969759141945038684196) (lf 3383707) (lf 3383707))) (node (node (lf 90068884532267569981440010) (lf 119852807700520) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698586323) (lf 9150620994035402981440) (lf 14698586323) (lf 14698586323)) (node (lf 1040507) (lf 828752500516749320) (lf 1040507) (lf 1040507)) (node (lf 136347495383051) (lf 114362766786634) (lf 136347495383051) (lf 136347495383051)))) (node (node (node (lf 352267) (lf 126456051843126) (lf 352267) (lf 352267)) (node (lf 105015642742935) (lf 8265123224305089069100) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832738461) (lf 1130511267736879112) (lf 14832738461) (lf 14832738461)) (node (lf 3309863) (lf 7969759128750899150860) (lf 3309863) (lf 3309863))) (node (node (lf 12215050386) (lf 1008892084880736284) (lf 12215050386) (lf 12215050386)) (node (lf 9445602263833815416992) (lf 126452293746740) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1908841) (lf 1130525562998865952) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 936856484565254164) (lf 3318163) (lf 3318163))) (node (node (lf 11208532131) (lf 8043735265026314502172) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 954875276826345530) (lf 58829979623499) (lf 58829979623499)) (node (lf 811091) (lf 1130522266879852612) (lf 811091) (lf 811091)) (node (lf 15033171979) (lf 855785095410728998) (lf 15033171979) (lf 15033171979))) (node (node (lf 97318390292621) (lf 109958276907048) (lf 97318390292621) (lf 97318390292621)) (node (lf 117112149942421) (lf 109959619362888) (lf 117112149942421) (lf 117112149942421)) (node (lf 1810621) (lf 7969786148149640167432) (lf 1810621) (lf 1810621)) (node (lf 123152416636939) (lf 127557308317766) (lf 123152416636939) (lf 123152416636939))))) (node (node (node (node (lf 548883) (lf 11543085096) (lf 548883) (lf 548883)) (node (lf 7449468971) (lf 136347495776296) (lf 7449468971) (lf 7449468971)) (node (lf 135254830153878) (lf 981901275455766612) (lf 135254830153878) (lf 135254830153878)) (node (lf 3318163) (lf 1044909887320539144) (lf 3318163) (lf 3318163))) (node (node (lf 1319053) (lf 12885770304) (lf 1319053) (lf 1319053)) (node (lf 11585104749883086422042) (lf 1116992771199516724) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123710025179345) (lf 137998105100300) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424567) (lf 8559982885914686996500) (lf 3424567) (lf 3424567))) (node (node (lf 1279039888305635348) (lf 1116978477548339228) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13758931139) (lf 864791192469504054) (lf 13758931139) (lf 13758931139)) (node (lf 59930564976683) (lf 1130522264866586662) (lf 59930564976683) (lf 59930564976683)) (node (lf 3375473) (lf 8560009910810986151962) (lf 3375473) (lf 3375473))) (node (node (lf 88859811084653856798556166) (lf 918828887084204072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713566560397) (lf 1117015860944044090) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 127551604113512) (lf 8121147495) (lf 8121147495)) (node (lf 100059182333959) (lf 1044936280029069354) (lf 100059182333959) (lf 100059182333959)))) (node (node (node (lf 2483134469) (lf 109962706092076) (lf 2483134469) (lf 2483134469)) (node (lf 3959857203) (lf 864785690750566444) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930377) (lf 1035951066711900256) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211535) (lf 7453151215494289850380) (lf 3211535) (lf 3211535))) (node (node (lf 10403094675) (lf 13691240524) (lf 10403094675) (lf 10403094675)) (node (lf 12886466742) (lf 1035933474257109044) (lf 12886466742) (lf 12886466742)) (node (lf 1859747) (lf 1130507970141470742) (lf 1859747) (lf 1859747)) (node (lf 3547567) (lf 7453223277486374420500) (lf 3547567) (lf 3547567))) (node (node (lf 6375612447) (lf 954848888547131420) (lf 6375612447) (lf 6375612447)) (node (lf 12027736546106338197510) (lf 954863185017077814) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941709) (lf 1130511270421233712) (lf 1941709) (lf 1941709)) (node (lf 3506553) (lf 882793492593016864) (lf 3506553) (lf 3506553))) (node (node (lf 57727649128485) (lf 864791188308672552) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449862223) (lf 8043735284817523802176) (lf 7449862223) (lf 7449862223)) (node (lf 141303956300009) (lf 5903633718300100444168) (lf 141303956300009) (lf 141303956300009)) (node (lf 116553870114827) (lf 114361961480254) (lf 116553870114827) (lf 116553870114827)))) (node (node (node (lf 188423) (lf 15033172020) (lf 188423) (lf 188423)) (node (lf 65425170161703) (lf 900814491930394668) (lf 65425170161703) (lf 65425170161703)) (node (lf 9224371956933029675210) (lf 16845283438) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3473693) (lf 828750301761896460) (lf 3473693) (lf 3473693))) (node (node (lf 117108525670547) (lf 15435907174) (lf 117108525670547) (lf 117108525670547)) (node (lf 141300197744801) (lf 1035944469373550644) (lf 141300197744801) (lf 141300197744801)) (node (lf 61029942616103) (lf 138002669191194) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424597) (lf 8560081965106489327636) (lf 3424597) (lf 3424597))) (node (node (lf 12953329821) (lf 7527172387765978988572) (lf 12953329821) (lf 12953329821)) (node (lf 119310502109321) (lf 1008911876090232890) (lf 119310502109321) (lf 119310502109321)) (node (lf 202317522337840) (lf 16846028984) (lf 202317522337840) (lf 202317522337840)) (node (lf 3506559) (lf 936845490522554404) (lf 3506559) (lf 3506559))) (node (node (lf 1417261) (lf 136347495383080) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 1116998269160849472) (lf 1728707) (lf 1728707)) (node (lf 2056411) (lf 828753600028393480) (lf 2056411) (lf 2056411)) (node (lf 1008911876090232839) (lf 127557308973160) (lf 1008911876090232839) (lf 1008911876090232839)))) (node (node (node (lf 42334217805837) (lf 12885426234) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076626847213796245654) (lf 1008900881645305900) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034719) (lf 138002669043720) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260715) (lf 101164465569804) (lf 3260715) (lf 3260715))) (node (node (lf 50031738740763) (lf 85770363011100) (lf 50031738740763) (lf 50031738740763)) (node (lf 6644342851) (lf 864791188308705334) (lf 6644342851) (lf 6644342851)) (node (lf 66527500755017) (lf 1130500274499485732) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440993) (lf 8560199058696801173524) (lf 3440993) (lf 3440993))) (node (node (lf 11476983971) (lf 954848891365916700) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 112157300195386) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056439) (lf 16846028870) (lf 2056439) (lf 2056439)) (node (lf 1032203) (lf 114361558679590) (lf 1032203) (lf 1032203))) (node (node (lf 97318390243469) (lf 112157300195368) (lf 97318390243469) (lf 97318390243469)) (node (lf 990910679573217476) (lf 954875279644983372) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69826438225983) (lf 882806691161735176) (lf 69826438225983) (lf 69826438225983)) (node (lf 136347898544139) (lf 1044953874765250648) (lf 136347898544139) (lf 136347898544139))))) (node (node (node (node (lf 1335429) (lf 12885426216) (lf 1335429) (lf 1335429)) (node (lf 1450033) (lf 900814488306352172) (lf 1450033) (lf 1450033)) (node (lf 66526963769429) (lf 1008922873220038740) (lf 66526963769429) (lf 66526963769429)) (node (lf 3514795) (lf 1044909887723470856) (lf 3514795) (lf 3514795))) (node (node (lf 1450121) (lf 116561655005256) (lf 1450121) (lf 1450121)) (node (lf 1564735) (lf 112155286782004) (lf 1564735) (lf 1564735)) (node (lf 9445746397716005191888) (lf 1130488178797658132) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3440955) (lf 6493974571253223391252) (lf 3440955) (lf 3440955))) (node (node (lf 88521223397525) (lf 7379517370382741323804) (lf 88521223397525) (lf 88521223397525)) (node (lf 14295834821) (lf 9150485880549023481910) (lf 14295834821) (lf 14295834821)) (node (lf 109412288176133265261609034) (lf 138001058709546) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3482023) (lf 1044936278955327514) (lf 3482023) (lf 3482023))) (node (node (lf 12215181474) (lf 94566456066088) (lf 12215181474) (lf 12215181474)) (node (lf 121509793800333) (lf 136347495776314) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986798647) (lf 5903588682303826657288) (lf 7986798647) (lf 7986798647)) (node (lf 126450682626059) (lf 101166881488944) (lf 126450682626059) (lf 126450682626059)))) (node (node (node (lf 9463472261) (lf 123156845821996) (lf 9463472261) (lf 9463472261)) (node (lf 3959840803) (lf 94566456180780) (lf 3959840803) (lf 3959840803)) (node (lf 52232909840411) (lf 1117015861346893920) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 8559955859918876213260) (lf 3162391) (lf 3162391))) (node (node (lf 12013723795) (lf 14227947604) (lf 12013723795) (lf 12013723795)) (node (lf 1564854) (lf 918844280247222324) (lf 1564854) (lf 1564854)) (node (lf 15638225093) (lf 1130525562327777302) (lf 15638225093) (lf 15638225093)) (node (lf 3227975) (lf 747678906701889556) (lf 3227975) (lf 3227975))) (node (node (lf 4228112407) (lf 85769020981276) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 981884782781349942) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523735147) (lf 138002669371440) (lf 8523735147) (lf 8523735147)) (node (lf 3375485) (lf 8560262115688654241824) (lf 3375485) (lf 3375485))) (node (node (lf 10920940892388331913224) (lf 1008906378532012072) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 15101206729) (lf 9150539929242110165056) (lf 15101206729) (lf 15101206729)) (node (lf 141303956054201) (lf 828750301493461000) (lf 141303956054201) (lf 141303956054201)) (node (lf 100059450884103) (lf 107764488126532) (lf 100059450884103) (lf 100059450884103)))) (node (node (node (lf 40134925950981) (lf 1032244) (lf 40134925950981) (lf 40134925950981)) (node (lf 11437512780695877238806) (lf 8486421102795223040044) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832853205) (lf 1130488177992351752) (lf 14832853205) (lf 14832853205)) (node (lf 3211553) (lf 936836692818788364) (lf 3211553) (lf 3211553))) (node (node (lf 116558232961156) (lf 1032298) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115288670369) (lf 1035947767908483124) (lf 106115288670369) (lf 106115288670369)) (node (lf 108203214782563847118798886) (lf 137999044952090) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359067) (lf 101165002440724) (lf 3359067) (lf 3359067))) (node (node (lf 1335331) (lf 8486403079600620503068) (lf 1335331) (lf 1335331)) (node (lf 128107668906121) (lf 105561572507706) (lf 128107668906121) (lf 128107668906121)) (node (lf 958547) (lf 138001460543550) (lf 958547) (lf 958547)) (node (lf 327691) (lf 114361558663204) (lf 327691) (lf 327691))) (node (node (lf 59926403964965) (lf 1008911876090232872) (lf 59926403964965) (lf 59926403964965)) (node (lf 1744981) (lf 954873079279550536) (lf 1744981) (lf 1744981)) (node (lf 2056429) (lf 7969741112153366380552) (lf 2056429) (lf 2056429)) (node (lf 1117004865827602443) (lf 7969876249829001691198) (lf 1117004865827602443) (lf 1117004865827602443)))) (node (node (node (lf 11611119757) (lf 14630469690) (lf 11611119757) (lf 11611119757)) (node (lf 12886417590) (lf 9150620983040286703660) (lf 12886417590) (lf 12886417590)) (node (lf 12913153249393756454942) (lf 137997836992520) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3457325) (lf 101164465897484) (lf 3457325) (lf 3457325))) (node (node (lf 85232590957989897410068490) (lf 7084324429206577840156) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 6644392003) (lf 981884780365168694) (lf 6644392003) (lf 6644392003)) (node (lf 8121032745) (lf 1130514568150859812) (lf 8121032745) (lf 8121032745)) (node (lf 3359079) (lf 7969687076654419230742) (lf 3359079) (lf 3359079))) (node (node (lf 15235113123) (lf 981870489130188828) (lf 15235113123) (lf 15235113123)) (node (lf 14631403723) (lf 1008922871206674490) (lf 14631403723) (lf 14631403723)) (node (lf 2056419) (lf 138002669584458) (lf 2056419) (lf 2056419)) (node (lf 85765799510027) (lf 101166210727974) (lf 85765799510027) (lf 85765799510027))) (node (node (lf 6936768500368374268044) (lf 1035944469373550632) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 990910679573102740) (lf 981896877409255500) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 14093884496544365527102) (lf 1044936277747367944) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 100066027552796))))) (node (node (node (node (node (lf 155653) (lf 116558702215196) (lf 155653) (lf 155653)) (node (lf 8707709976289488437388) (lf 1035947767908483112) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16577667223) (lf 1035940072937799756) (lf 16577667223) (lf 16577667223)) (node (lf 3162371) (lf 855758703373565960) (lf 3162371) (lf 3162371))) (node (node (lf 112711552966797) (lf 1032250) (lf 112711552966797) (lf 112711552966797)) (node (lf 16644571321) (lf 864791188308672564) (lf 16644571321) (lf 16644571321)) (node (lf 1843297) (lf 1130488178260787212) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 6493947549655459119124) (lf 3391797) (lf 3391797))) (node (node (lf 119857237680274) (lf 819740897712701468) (lf 119857237680274) (lf 119857237680274)) (node (lf 1017928978064244931) (lf 100064014319670) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 136904835915977) (lf 101166210834470) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359083) (lf 6125039693076896153626) (lf 3359083) (lf 3359083))) (node (node (lf 10773096719422698307588) (lf 1035913683316555804) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 59928551710733) (lf 1008926169741606970) (lf 59928551710733) (lf 59928551710733)) (node (lf 1728691) (lf 118761215451224) (lf 1728691) (lf 1728691)) (node (lf 1008892084880637959) (lf 972891879862108198) (lf 1008892084880637959) (lf 1008892084880637959)))) (node (node (node (lf 106663500726404) (lf 15033172008) (lf 106663500726404) (lf 106663500726404)) (node (lf 4362477613) (lf 819749694074175532) (lf 4362477613) (lf 4362477613)) (node (lf 16711885013) (lf 8486511200076538052698) (lf 16711885013) (lf 16711885013)) (node (lf 3227913) (lf 6124985642184786214924) (lf 3227913) (lf 3227913))) (node (node (lf 1204243) (lf 13422805064) (lf 1204243) (lf 1204243)) (node (lf 34638576148527) (lf 136347495383092) (lf 34638576148527) (lf 34638576148527)) (node (lf 9445746396616225063072) (lf 1044916485665652756) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3309887) (lf 936836693355659284) (lf 3309887) (lf 3309887))) (node (node (lf 8117414157133615939732) (lf 8486322014807327686684) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14295801989) (lf 9150503894947532996662) (lf 14295801989) (lf 14295801989)) (node (lf 1941613) (lf 138002669322282) (lf 1941613) (lf 1941613)) (node (lf 3506547) (lf 828755800662294560) (lf 3506547) (lf 3506547))) (node (node (lf 26940786663461) (lf 116553870114856) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854107422429315212) (lf 9150485886046581620800) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577781943) (lf 6124985639985762959368) (lf 16577781943) (lf 16577781943)) (node (lf 864785690750451719) (lf 8560145030894435418160) (lf 864785690750451719) (lf 864785690750451719)))) (node (node (node (lf 11074117765) (lf 12214255668) (lf 11074117765) (lf 11074117765)) (node (lf 1387172460461703204) (lf 7527172396562072010796) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12765696388194831515674) (lf 137998105485324) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326231) (lf 7010456379322219577356) (lf 3326231) (lf 3326231))) (node (node (lf 1220629) (lf 14630600794) (lf 1220629) (lf 1220629)) (node (lf 175926222913568) (lf 981896874993221684) (lf 175926222913568) (lf 175926222913568)) (node (lf 129757943185604) (lf 1130496975293464602) (lf 129757943185604) (lf 129757943185604)) (node (lf 3195211) (lf 7453250299084138692628) (lf 3195211) (lf 3195211))) (node (node (lf 53328528793629) (lf 7822284264148849655836) (lf 53328528793629) (lf 53328528793629)) (node (lf 48933166948361) (lf 1035927978309894198) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449976937) (lf 104465953628222) (lf 7449976937) (lf 7449976937)) (node (lf 3506557) (lf 747687705479266340) (lf 3506557) (lf 3506557))) (node (node (lf 90067113590792198824411146) (lf 105557411708968) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107586627) (lf 8486511185782886891584) (lf 6107586627) (lf 6107586627)) (node (lf 1121531562716496056) (lf 6125057697579801018376) (lf 1121531562716496056) (lf 1121531562716496056)) (node (lf 119852807700491) (lf 118759604551750) (lf 119852807700491) (lf 119852807700491)))) (node (node (node (lf 13422895236) (lf 116560447045686) (lf 13422895236) (lf 13422895236)) (node (lf 101717107859607) (lf 954857686116761644) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304989) (lf 1130500272620437512) (lf 15101304989) (lf 15101304989)) (node (lf 3211559) (lf 7969732107153134878732) (lf 3211559) (lf 3211559))) (node (node (lf 1252017190627065862) (lf 900805692213231644) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 9445602264933595545760) (lf 123152416636980) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1108013067185963174) (lf 137999447277600) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3539291) (lf 101165002768404) (lf 3539291) (lf 3539291))) (node (node (lf 2886000675) (lf 918820093004709916) (lf 2886000675) (lf 2886000675)) (node (lf 8560262142083443753096) (lf 1035937872303685690) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 974899) (lf 138001460871230) (lf 974899) (lf 974899)) (node (lf 12885426187) (lf 828759099599880230) (lf 12885426187) (lf 12885426187))) (node (node (lf 11068532857727317475340) (lf 918844280247222312) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12544308434414017740820) (lf 1008916276150272072) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105533) (lf 7010555456314998652936) (lf 2105533) (lf 2105533)) (node (lf 119853881704459) (lf 972891881875374148) (lf 119853881704459) (lf 119853881704459))))) (node (node (node (node (lf 286731) (lf 10469851164) (lf 286731) (lf 286731)) (node (lf 7449485359) (lf 1035951066443415592) (lf 7449485359) (lf 7449485359)) (node (lf 122060287918230) (lf 8486484175180238897236) (lf 122060287918230) (lf 122060287918230)) (node (lf 3227907) (lf 8560172030501967134728) (lf 3227907) (lf 3227907))) (node (node (lf 647199) (lf 119859653066816) (lf 647199) (lf 647199)) (node (lf 11585104751532957909034) (lf 1008906378532012084) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 193520556818464) (lf 1130496974353940492) (lf 193520556818464) (lf 193520556818464)) (node (lf 3522869) (lf 693635711173345300) (lf 3522869) (lf 3522869))) (node (node (lf 18143888236557) (lf 954848888547082268) (lf 18143888236557) (lf 18143888236557)) (node (lf 11953832472922519257092) (lf 8265006136212335362102) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 61030211084363) (lf 137999849930790) (lf 61030211084363) (lf 61030211084363)) (node (lf 3506539) (lf 720660607472500762) (lf 3506539) (lf 3506539))) (node (node (lf 1368103) (lf 1116978477951549468) (lf 1368103) (lf 1368103)) (node (lf 1495254455082844172) (lf 119855223881786) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 958517) (lf 16846028910) (lf 958517) (lf 958517)) (node (lf 85770362912779) (lf 828759099868315690) (lf 85770362912779) (lf 85770362912779)))) (node (node (node (lf 2483101701) (lf 1032232) (lf 2483101701) (lf 2483101701)) (node (lf 12886352044) (lf 8264961094718503436332) (lf 12886352044) (lf 12886352044)) (node (lf 123709622493385) (lf 1117012562409242714) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195149) (lf 7010429357724455305228) (lf 3195149) (lf 3195149))) (node (node (lf 3422773267) (lf 126457528238156) (lf 3422773267) (lf 3422773267)) (node (lf 96111964126363120197550110) (lf 954868679756480564) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913024035) (lf 1130494776001740822) (lf 6913024035) (lf 6913024035)) (node (lf 3440961) (lf 6125057704176870785044) (lf 3440961) (lf 3440961))) (node (node (lf 2214846491) (lf 864776894657544220) (lf 2214846491) (lf 2214846491)) (node (lf 98531217785703672605851654) (lf 8486457137089800208438) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893005) (lf 101166881923120) (lf 893005) (lf 893005)) (node (lf 3424633) (lf 909828290536620064) (lf 3424633) (lf 3424633))) (node (node (lf 57727649128487) (lf 136347495333928) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449731147) (lf 918839884214009920) (lf 7449731147) (lf 7449731147)) (node (lf 1693419988264583272) (lf 936830095480487944) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 3892740107) (lf 1044931877553094704) (lf 3892740107) (lf 3892740107)))) (node (node (node (lf 13221798021) (lf 13690830900) (lf 13221798021) (lf 13221798021)) (node (lf 1499191) (lf 8486403088396713525292) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 138001460928574) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375389) (lf 7969687071156861091852) (lf 3375389) (lf 3375389))) (node (node (lf 46731190509573) (lf 15033253984) (lf 46731190509573) (lf 46731190509573)) (node (lf 106115691389089) (lf 112158642372660) (lf 106115691389089) (lf 106115691389089)) (node (lf 129757942939812) (lf 1130511268944838682) (lf 129757942939812) (lf 129757942939812)) (node (lf 3490125) (lf 7010555462912068419604) (lf 3490125) (lf 3490125))) (node (node (lf 1297089471455674396) (lf 864776897476165660) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 12101532535098123517960) (lf 918839882200645690) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 202317522370664) (lf 138002266783818) (lf 202317522370664) (lf 202317522370664)) (node (lf 3408255) (lf 828759099465662500) (lf 3408255) (lf 3408255))) (node (node (lf 1409195) (lf 123151745237032) (lf 1409195) (lf 1409195)) (node (lf 14295916739) (lf 1035933475868033088) (lf 14295916739) (lf 14295916739)) (node (lf 1007723) (lf 8560027915313891016712) (lf 1007723) (lf 1007723)) (node (lf 8456192011) (lf 1044946176573243466) (lf 8456192011) (lf 8456192011)))) (node (node (node (lf 614411) (lf 12214681654) (lf 614411) (lf 614411)) (node (lf 7010591510958326464662) (lf 8486484153190006341676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 137997836664840) (lf 1826911) (lf 1826911)) (node (lf 3457321) (lf 828759097855049740) (lf 3457321) (lf 3457321))) (node (node (lf 1269787) (lf 1035913683047612444) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 136347495776308) (lf 1597507) (lf 1597507)) (node (lf 8121032807) (lf 137999447605280) (lf 8121032807) (lf 8121032807)) (node (lf 3342687) (lf 114359141974036) (lf 3342687) (lf 3342687))) (node (node (lf 11476967587) (lf 8486457122796149047324) (lf 11476967587) (lf 11476967587)) (node (lf 58829979639883) (lf 981896874993221690) (lf 58829979639883) (lf 58829979639883)) (node (lf 811059) (lf 1130525565414785092) (lf 811059) (lf 811059)) (node (lf 15435874315) (lf 882806693175001126) (lf 15435874315) (lf 15435874315))) (node (node (lf 103915460059301) (lf 109959619084328) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510599237829) (lf 1117002667207360584) (lf 121510599237829) (lf 121510599237829)) (node (lf 1153058959399813308) (lf 8560081958509419560968) (lf 1153058959399813308) (lf 1153058959399813308)) (node (lf 123153758814219) (lf 13959544902) (lf 123153758814219) (lf 123153758814219))))) (node (node (node (node (lf 548899) (lf 426024) (lf 548899) (lf 548899)) (node (lf 4228243495) (lf 8456585256) (lf 4228243495) (lf 4228243495)) (node (lf 135254830104726) (lf 8486511196778003169364) (lf 135254830104726) (lf 135254830104726)) (node (lf 3416479) (lf 972891877848842248) (lf 3416479) (lf 3416479))) (node (node (lf 1450125) (lf 136352327729216) (lf 1450125) (lf 1450125)) (node (lf 12953559213) (lf 100064014286900) (lf 12953559213) (lf 12953559213)) (node (lf 123710025179297) (lf 1130514566540247052) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522871) (lf 693635713857699860) (lf 3522871) (lf 3522871))) (node (node (lf 1279039888305635340) (lf 85770363109404) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14295802051) (lf 7527172402059630149686) (lf 14295802051) (lf 14295802051)) (node (lf 61030076801099) (lf 1130525563401519142) (lf 61030076801099) (lf 61030076801099)) (node (lf 3408241) (lf 828753601236353050) (lf 3408241) (lf 3408241))) (node (node (lf 88859811120685952419553286) (lf 1035922479140667432) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121510062301381) (lf 123153758814266) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121147447) (lf 138004279443560) (lf 8121147447) (lf 8121147447)) (node (lf 100059182333963) (lf 101166479163434) (lf 100059182333963) (lf 100059182333963)))) (node (node (node (lf 4630618117) (lf 112161729380396) (lf 4630618117) (lf 4630618117)) (node (lf 3557187619) (lf 918828887084318764) (lf 3557187619) (lf 3557187619)) (node (lf 1117015867454554312) (lf 1035951068054077536) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244303) (lf 936830095748923404) (lf 3244303) (lf 3244303))) (node (node (lf 12013707411) (lf 119860995244116) (lf 12013707411) (lf 12013707411)) (node (lf 12886466742) (lf 105560230330420) (lf 12886466742) (lf 12886466742)) (node (lf 15504007363) (lf 137998776188950) (lf 15504007363) (lf 15504007363)) (node (lf 3178821) (lf 936838892378947604) (lf 3178821) (lf 3178821))) (node (node (lf 2080595991) (lf 981870486714007580) (lf 2080595991) (lf 2080595991)) (node (lf 1646665) (lf 8265123229802647207990) (lf 1646665) (lf 1646665)) (node (lf 1941677) (lf 138000521019440) (lf 1941677) (lf 1941677)) (node (lf 3539321) (lf 8560172043696106668064) (lf 3539321) (lf 3539321))) (node (node (lf 57727112224777) (lf 900819985864507432) (lf 57727112224777) (lf 57727112224777)) (node (lf 123709085556937) (lf 8265096213702441074752) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905775456473) (lf 828744803935240200) (lf 136905775456473) (lf 136905775456473)) (node (lf 7113965579) (lf 972881985465417790) (lf 7113965579) (lf 7113965579)))) (node (node (node (lf 319495) (lf 15435874356) (lf 319495) (lf 319495)) (node (lf 65425170161687) (lf 7822338316140471222316) (lf 65425170161687) (lf 65425170161687)) (node (lf 9224371956933029675162) (lf 1130480481410842632) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490077) (lf 7010483400919983849484) (lf 3490077) (lf 3490077))) (node (node (lf 117108525670533) (lf 136354877866086) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115557171377) (lf 116555346772020) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731273252903) (lf 972862189759823898) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473749) (lf 792714905660030996) (lf 3473749) (lf 3473749))) (node (node (lf 15100813469) (lf 7822320292945868685340) (lf 15100813469) (lf 15100813469)) (node (lf 128106595131529) (lf 1035933474257109050) (lf 128106595131529) (lf 128106595131529)) (node (lf 202317388120112) (lf 138003608961118) (lf 202317388120112) (lf 202317388120112)) (node (lf 3539327) (lf 7969786163542802956324) (lf 3539327) (lf 3539327))) (node (node (lf 26941055131685) (lf 8456192040) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728659) (lf 918844282260521032) (lf 1728659) (lf 1728659)) (node (lf 1007725) (lf 7231871349203642138632) (lf 1007725) (lf 1007725)) (node (lf 105560230330379) (lf 13960151150) (lf 105560230330379) (lf 105560230330379)))) (node (node (node (lf 9887652997285959254020) (lf 13422362682) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9076653869361651826838) (lf 9150593961442522431532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701903) (lf 1130522262853320712) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309867) (lf 114361558466572) (lf 3309867) (lf 3309867))) (node (node (lf 50031738707987) (lf 774704901304713244) (lf 50031738707987) (lf 50031738707987)) (node (lf 5033746499) (lf 900819985864540214) (lf 5033746499) (lf 5033746499)) (node (lf 66527500754985) (lf 138001058660388) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490145) (lf 972891878654148628) (lf 3490145) (lf 3490145))) (node (node (lf 12013854883) (lf 8265123215508996046876) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 1117004865827602490) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023651) (lf 138003205521478) (lf 2023651) (lf 2023651)) (node (lf 774704900767711243) (lf 972878685722574886) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 103915728511117) (lf 1117004865827602472) (lf 103915728511117) (lf 103915728511117)) (node (lf 990910679573217428) (lf 8486484170782192386124) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 14093884496544902529118) (lf 101164197134344) (lf 14093884496544902529118) (lf 14093884496544902529118)) (node (lf 10469310492) (lf 118761215344728) (lf 10469310492) (lf 10469310492))))) (node (node (node (node (lf 1597573) (lf 13422362664) (lf 1597573) (lf 1597573)) (node (lf 35737416622121) (lf 918828887084269612) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526426865737) (lf 1035944469642133588) (lf 66526426865737) (lf 66526426865737)) (node (lf 3547567) (lf 5534689831825006821388) (lf 3547567) (lf 3547567))) (node (node (lf 1712265) (lf 123158724870216) (lf 1712265) (lf 1712265)) (node (lf 35738356244535) (lf 116553870164020) (lf 35738356244535) (lf 35738356244535)) (node (lf 8302034753247350751392) (lf 1130491477332590612) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3473723) (lf 828750302298767380) (lf 3473723) (lf 3473723))) (node (node (lf 88521223397517) (lf 7527091322972686172188) (lf 88521223397517) (lf 88521223397517)) (node (lf 13490495621) (lf 7822338321638029361206) (lf 13490495621) (lf 13490495621)) (node (lf 109412288176133265261609002) (lf 1130507971483648042) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539313) (lf 7969849208440028119066) (lf 3539313) (lf 3539313))) (node (node (lf 15436406946) (lf 100059182432296) (lf 15436406946) (lf 15436406946)) (node (lf 8707854109071898132676) (lf 8456585274) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16712130791) (lf 828739306377019400) (lf 16712130791) (lf 16712130791)) (node (lf 136347495235595) (lf 114361558761520) (lf 136347495235595) (lf 136347495235595)))) (node (node (node (lf 10000343173) (lf 126455380754476) (lf 10000343173) (lf 10000343173)) (node (lf 12282388643) (lf 8486367059599694495788) (lf 12282388643) (lf 12282388643)) (node (lf 50033349713947) (lf 1117019159479009382) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211543) (lf 666609718046916620) (lf 3211543) (lf 3211543))) (node (node (lf 14161207443) (lf 136353669906516) (lf 14161207443) (lf 14161207443)) (node (lf 1581121) (lf 1008916274136809524) (lf 1581121) (lf 1581121)) (node (lf 15638225061) (lf 137998776516630) (lf 15638225061) (lf 15638225061)) (node (lf 3293511) (lf 936839991890591764) (lf 3293511) (lf 3293511))) (node (node (lf 6375596055) (lf 1116978477548388380) (lf 6375596055) (lf 6375596055)) (node (lf 57730333745223) (lf 8486511180285328752694) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449960527) (lf 1130522265537675312) (lf 7449960527) (lf 7449960527)) (node (lf 3391869) (lf 6494001601647080685604) (lf 3391869) (lf 3391869))) (node (node (lf 1400875) (lf 1035927976698888232) (lf 1400875) (lf 1400875)) (node (lf 123159329734856) (lf 954868682575216704) (lf 123159329734856) (lf 123159329734856)) (node (lf 136904835801273) (lf 7231844327605877866504) (lf 136904835801273) (lf 136904835801273)) (node (lf 100064014286859) (lf 114362364133444) (lf 100064014286859) (lf 100064014286859)))) (node (node (node (lf 1188972292462395396) (lf 12214288438) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 105015777091763) (lf 918828889097732140) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832853197) (lf 1130491476527284232) (lf 14832853197) (lf 14832853197)) (node (lf 3244321) (lf 7969714092754625363980) (lf 3244321) (lf 3244321))) (node (node (lf 954848892909928580) (lf 16644030584) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 141300197695665) (lf 119853881704500) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805324288167) (lf 1130494776672829472) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391835) (lf 114361558532116) (lf 3391835) (lf 3391835))) (node (node (lf 2617548835) (lf 900805694495195164) (lf 2617548835) (lf 2617548835)) (node (lf 1044953874766045380) (lf 918844280247222330) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 958515) (lf 1130514569895690302) (lf 958515) (lf 958515)) (node (lf 11543085067) (lf 972878685588357156) (lf 11543085067) (lf 11543085067))) (node (node (lf 26941055082509) (lf 1035933474257109032) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972369477) (lf 954873080621727816) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056413) (lf 8560036922513145774088) (lf 2056413) (lf 2056413)) (node (lf 112158642372619) (lf 972881979022819390) (lf 112158642372619) (lf 112158642372619)))) (node (node (node (lf 13758603405) (lf 15033172026) (lf 13758603405) (lf 13758603405)) (node (lf 136352328261814) (lf 1035922480751755308) (lf 136352328261814) (lf 136352328261814)) (node (lf 12913288357932668928030) (lf 666609718516678668) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3178801) (lf 7969849200743446724620) (lf 3178801) (lf 3178801))) (node (node (lf 120407060603027) (lf 7527046286976412385308) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624713411) (lf 1008906378532044854) (lf 13624713411) (lf 13624713411)) (node (lf 7047028777) (lf 1130525563267301412) (lf 7047028777) (lf 7047028777)) (node (lf 3408231) (lf 828753600967917590) (lf 3408231) (lf 3408231))) (node (node (lf 8338730055520019054755) (lf 8486511165991677591580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119860459299010) (lf 1035944469373550650) (lf 119860459299010) (lf 119860459299010)) (node (lf 2056403) (lf 1130522267282505802) (lf 2056403) (lf 2056403)) (node (lf 864776894657298443) (lf 882796791127900198) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 8707709976289488486564) (lf 116555346772008) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14967054547) (lf 1008918473831350348) (lf 14967054547) (lf 14967054547)) (node (lf 17249018081) (lf 101164197462024) (lf 17249018081) (lf 17249018081)) (lf 10469457948))))) (node (node (node (node (node (lf 286725) (lf 119857237147676) (lf 286725) (lf 286725)) (node (lf 3288719403) (lf 119853881704488) (lf 3288719403) (lf 3288719403)) (node (lf 14967005335) (lf 1117004865827848268) (lf 14967005335) (lf 14967005335)) (node (lf 3187075) (lf 882780298453483528) (lf 3187075) (lf 3187075))) (node (node (lf 918828892453707908) (lf 109964048269376) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 34638576115739) (lf 900819985864507444) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332690018337) (lf 1130491476795719692) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424565) (lf 828747003763834900) (lf 3424565) (lf 3424565))) (node (node (lf 14631002258) (lf 85765799706652) (lf 14631002258) (lf 14631002258)) (node (lf 1613893) (lf 7527136373262611120182) (lf 1613893) (lf 1613893)) (node (lf 16712016073) (lf 138001058676774) (lf 16712016073) (lf 16712016073)) (node (lf 3391851) (lf 828750302701420570) (lf 3391851) (lf 3391851))) (node (node (lf 11611185315) (lf 1035913684658733084) (lf 11611185315) (lf 11611185315)) (node (lf 1495254455082893380) (lf 1035947767908483130) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1126035161941164210) (lf 138003609157726) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 1035913683047514119) (lf 1044949473900167206) (lf 1035913683047514119) (lf 1035913683047514119)))) (node (node (node (lf 1089541) (lf 15435874344) (lf 1089541) (lf 1089541)) (node (lf 4362477609) (lf 7084369473998944649260) (lf 4362477609) (lf 4362477609)) (node (lf 15101272265) (lf 1008926170412744794) (lf 15101272265) (lf 15101272265)) (node (lf 3260681) (lf 6272559594774731063308) (lf 3260681) (lf 3260681))) (node (node (lf 1543675923) (lf 116561923440716) (lf 1543675923) (lf 1543675923)) (node (lf 69823216705591) (lf 8456192052) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859683) (lf 1130488178931875862) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 7969714097152671875092) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615939724) (lf 819740901202378780) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7822338331541218279556) (lf 918834387998048310) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 893035) (lf 1130522265135022122) (lf 893035) (lf 893035)) (node (lf 3252619) (lf 855785095008075808) (lf 3252619) (lf 3252619))) (node (node (lf 22542605918217) (lf 119852807651368) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898083468) (lf 900825487046672448) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023607) (lf 6493920521460625080328) (lf 2023607) (lf 2023607)) (node (lf 864785690750451723) (lf 882802288686039088) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 13221601413) (lf 475188) (lf 13221601413) (lf 13221601413)) (node (lf 1387172460461703188) (lf 7822320301741961707564) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 104576584825607806998102042) (lf 137999045009434) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195163) (lf 7231817308207136849932) (lf 3195163) (lf 3195163))) (node (node (lf 46731190509587) (lf 136354072559706) (lf 46731190509587) (lf 46731190509587)) (node (lf 106115691421881) (lf 1008918473160097844) (lf 106115691421881) (lf 106115691421881)) (node (lf 129757943185572) (lf 1130500273828397082) (lf 129757943185572) (lf 129757943185572)) (node (lf 3375437) (lf 936842190913880084) (lf 3375437) (lf 3375437))) (node (node (lf 53330676293663) (lf 8043645193033766928412) (lf 53330676293663) (lf 53330676293663)) (node (lf 57729259970569) (lf 100064014712886) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976881) (lf 104465953677374) (lf 7449976881) (lf 7449976881)) (node (lf 3539325) (lf 828755800930730020) (lf 3539325) (lf 3539325))) (node (node (lf 90068884478223274941366282) (lf 109955995090984) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107586579) (lf 9150593972437638709312) (lf 6107586579) (lf 6107586579)) (node (lf 1153058409375531192) (lf 6272631650169745866760) (lf 1153058409375531192) (lf 1153058409375531192)) (node (lf 7114014727) (lf 127555697705030) (lf 7114014727) (lf 7114014727)))) (node (node (node (lf 106507) (lf 119858981978166) (lf 106507) (lf 106507)) (node (lf 105015642841239) (lf 9150539918246993887276) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832804045) (lf 138001058430984) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 828753600296828940) (lf 3227943) (lf 3227943))) (node (node (lf 10256632915856606773254) (lf 918820090991149084) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9445602264933595480224) (lf 1117015860944044084) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 135255501365414) (lf 1130514567882424352) (lf 135255501365414) (lf 135255501365414)) (node (lf 3162463) (lf 7969849205141493235732) (lf 3162463) (lf 3162463))) (node (node (lf 3422904355) (lf 9150503880653881835548) (lf 3422904355) (lf 3422904355)) (node (lf 1663051) (lf 1117002666804314170) (lf 1663051) (lf 1663051)) (node (lf 1007699) (lf 138001863196740) (lf 1007699) (lf 1007699)) (node (lf 14227767307) (lf 936845490656772134) (lf 14227767307) (lf 14227767307))) (node (node (lf 11068532859376786243596) (lf 954873077803057192) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12544308436063486509076) (lf 1035937872572366920) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1941725) (lf 7231916385199915925512) (lf 1941725) (lf 1941725)) (node (lf 1117012562409111563) (lf 8560262135479863541828) (lf 1117012562409111563) (lf 1117012562409111563))))) (node (node (node (node (lf 548875) (lf 136349911810076) (lf 548875) (lf 548875)) (node (lf 3154468903) (lf 123152416636968) (lf 3154468903) (lf 3154468903)) (node (lf 1108007568621060246) (lf 981901274113589332) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3252619) (lf 114358336667656) (lf 3252619) (lf 3252619))) (node (node (lf 9961593105864873558022) (lf 123158187999296) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 11585104751532957909018) (lf 1035927976698888244) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 193520556769312) (lf 1130500272888872972) (lf 193520556769312) (lf 193520556769312)) (node (lf 3359031) (lf 936833394820726804) (lf 3359031) (lf 3359031))) (node (node (lf 15944730714125) (lf 981870486713958428) (lf 15944730714125) (lf 15944730714125)) (node (lf 13490495683) (lf 864791191127326774) (lf 13490495683) (lf 13490495683)) (node (lf 61030211084331) (lf 1130514568285077542) (lf 61030211084331) (lf 61030211084331)) (node (lf 3539307) (lf 936836693758312474) (lf 3539307) (lf 3539307))) (node (node (lf 56628540153895) (lf 94561490010152) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912724082885) (lf 1035951066443415610) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023543) (lf 138003205701720) (lf 2023543) (lf 2023543)) (node (lf 3489988615) (lf 7969786166841337839658) (lf 3489988615) (lf 3489988615)))) (node (node (node (lf 4630585349) (lf 11543150636) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 819749697295401004) (lf 1466419) (lf 1466419)) (node (lf 136904298930389) (lf 119855224012890) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293453) (lf 7231790286609372577804) (lf 3293453) (lf 3293453))) (node (node (lf 5570256915) (lf 13691076684) (lf 5570256915) (lf 5570256915)) (node (lf 96114251527134608856825886) (lf 981890277923356724) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1892579) (lf 1130496975025029142) (lf 1892579) (lf 1892579)) (node (lf 3506497) (lf 6272631656766815633428) (lf 3506497) (lf 3506497))) (node (node (lf 2214846487) (lf 900805692213379100) (lf 2214846487) (lf 2214846487)) (node (lf 12027736542807803314182) (lf 954863183674900534) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 892973) (lf 138001058758704) (lf 892973) (lf 892973)) (node (lf 3449251) (lf 972878685319921696) (lf 3449251) (lf 3449251))) (node (node (lf 57727112241161) (lf 8456142888) (lf 57727112241161) (lf 57727112241161)) (node (lf 6375989319) (lf 9150503900445091135552) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264583256) (lf 8559955857719852957704) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 105557411659787) (lf 972891880533196848) (lf 105557411659787) (lf 105557411659787)))) (node (node (node (lf 7231862348606289805445) (lf 14227767348) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 34638307680295) (lf 900814490588217388) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610245001371) (lf 138002266234954) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391773) (lf 6051252709085342334988) (lf 3391773) (lf 3391773))) (node (node (lf 46732801187861) (lf 136354475212896) (lf 46732801187861) (lf 46732801187861)) (node (lf 141300197744825) (lf 981901273039798324) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892455) (lf 137999044624410) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 7453277320681902964756) (lf 3375445) (lf 3375445))) (node (node (lf 10625756967207516225564) (lf 9150449837458353291292) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 119311039013061) (lf 954868679756480570) (lf 119311039013061) (lf 119311039013061)) (node (lf 1657385143260479536) (lf 13960151157) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 3441023) (lf 7231916400593078714404) (lf 3441023) (lf 3441023))) (node (node (lf 11544125602) (lf 126450682773544) (lf 11544125602) (lf 11544125602)) (node (lf 14295916691) (lf 1116998268758081600) (lf 14295916691) (lf 14295916691)) (node (lf 1007707) (lf 738665113061720072) (lf 1007707) (lf 1007707)) (node (lf 918839882200645643) (lf 118761215950936) (lf 918839882200645643) (lf 918839882200645643)))) (node (node (node (lf 1155085) (lf 136351656640566) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925158) (lf 981879283881033772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034767) (lf 1130514566271811592) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195179) (lf 7969786150348663422988) (lf 3195179) (lf 3195179))) (node (node (lf 50029725442067) (lf 85769020833820) (lf 50029725442067) (lf 50029725442067)) (node (lf 4765294659) (lf 8456585268) (lf 4765294659) (lf 4765294659)) (node (lf 7047274569) (lf 1130494776941264932) (lf 7047274569) (lf 7047274569)) (node (lf 3375457) (lf 1044916484390305812) (lf 3375457) (lf 3375457))) (node (node (lf 12013838499) (lf 954848890023739420) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 1008918473160097850) (lf 58829979607107) (lf 58829979607107)) (node (lf 679987) (lf 138001863524420) (lf 679987) (lf 679987)) (node (lf 868363) (lf 101166210400294) (lf 868363) (lf 868363))) (node (node (lf 95119232770189) (lf 981896874993221672) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237781) (lf 954875278302806092) (lf 121510599237781) (lf 121510599237781)) (node (lf 69826975227967) (lf 792708308590264328) (lf 69826975227967) (lf 69826975227967)) (node (lf 136347495776267) (lf 1044953867785797702) (lf 136347495776267) (lf 136347495776267))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214255656) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449468967) (lf 819749693805723692) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 1008922871877861460) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 1044949471886901256) (lf 3449251) (lf 3449251))) (node (node (lf 1712269) (lf 12885934144) (lf 1712269) (lf 1712269)) (node (lf 12953559197) (lf 105557411708980) (lf 12953559197) (lf 12953559197)) (node (lf 123710025113761) (lf 1130525561656688652) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359035) (lf 6051252713483388846100) (lf 3359035) (lf 3359035))) (node (node (lf 1279038238836817932) (lf 819740897981153308) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111747322053) (lf 7822320307239519846454) (lf 117111747322053) (lf 117111747322053)) (node (lf 61030076801067) (lf 137999850258470) (lf 61030076801067) (lf 61030076801067)) (node (lf 3441009) (lf 114361558581274) (lf 3441009) (lf 3441009))) (node (node (lf 88859811120685952352403462) (lf 94565113888808) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323589) (lf 126450951569466) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523800679) (lf 5460866824533992112136) (lf 8523800679) (lf 8523800679)) (node (lf 105557411561483) (lf 855785096081817648) (lf 105557411561483) (lf 105557411561483)))) (node (node (node (lf 4630683653) (lf 116559775957036) (lf 4630683653) (lf 4630683653)) (node (lf 3557187603) (lf 981879282807029804) (lf 3557187603) (lf 3557187603)) (node (lf 1794139) (lf 1117015860944126048) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 7969660049559096819724) (lf 3260687) (lf 3260687))) (node (node (lf 14161191059) (lf 123159530176596) (lf 14161191059) (lf 14161191059)) (node (lf 1573055) (lf 1116998268757737524) (lf 1573055) (lf 1573055)) (node (lf 15504007331) (lf 1130514567211335702) (lf 15504007331) (lf 15504007331)) (node (lf 3162439) (lf 8560027921910960783380) (lf 3162439) (lf 3162439))) (node (node (lf 4228112411) (lf 1008892084880883740) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964805) (lf 981884781439172662) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906480301) (lf 1130514568956166192) (lf 15906480301) (lf 15906480301)) (node (lf 3187075) (lf 972865486348402720) (lf 3187075) (lf 3187075))) (node (node (lf 57727649128457) (lf 918834384642424872) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027432137) (lf 8486457142587358347328) (lf 14027432137) (lf 14027432137)) (node (lf 141303956185305) (lf 5903651732698609958920) (lf 141303956185305) (lf 141303956185305)) (node (lf 136347495333899) (lf 1044939579503476798) (lf 136347495333899) (lf 136347495333899)))) (node (node (node (lf 581639) (lf 868404) (lf 581639) (lf 581639)) (node (lf 11437512784544503578662) (lf 8043699245025388494892) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224362949183415074970) (lf 1130484879457419272) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522845) (lf 7231844329804901122060) (lf 3522845) (lf 3522845))) (node (node (lf 85771907383428) (lf 15436071014) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115557171361) (lf 1117009263874179124) (lf 106115557171361) (lf 106115557171361)) (node (lf 56631493189671) (lf 1130525562596212762) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490133) (lf 855785094202769428) (lf 3490133) (lf 3490133))) (node (node (lf 123708011454621) (lf 8043681221830785957916) (lf 123708011454621) (lf 123708011454621)) (node (lf 128107668971721) (lf 105560230330426) (lf 128107668971721) (lf 128107668971721)) (node (lf 974965) (lf 127555697860712) (lf 974965) (lf 974965)) (node (lf 10469212167) (lf 8560081973902582349860) (lf 10469212167) (lf 10469212167))) (node (node (lf 26941055131661) (lf 954868679756480552) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 918844283602698312) (lf 14698569923) (lf 14698569923)) (node (lf 208915397509228) (lf 747672309632122888) (lf 208915397509228) (lf 208915397509228)) (node (lf 105561572507659) (lf 127555697754216) (lf 105561572507659) (lf 105561572507659)))) (node (node (node (lf 9887797112474035109892) (lf 13690830906) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 9076653868811560468630) (lf 1008900882987483180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451407) (lf 1130525561388253192) (lf 69825364451407) (lf 69825364451407)) (node (lf 3375405) (lf 972878683977744396) (lf 3375405) (lf 3375405))) (node (node (lf 85231410240267290920763402) (lf 6715389547731715719196) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5570617411) (lf 918834384642457654) (lf 5570617411) (lf 5570617411)) (node (lf 57731273269289) (lf 1130511269615927332) (lf 57731273269289) (lf 57731273269289)) (node (lf 3514795) (lf 972858890755178516) (lf 3514795) (lf 3514795))) (node (node (lf 15235080355) (lf 981870487788011548) (lf 15235080355) (lf 15235080355)) (node (lf 119860459299010) (lf 112158642372666) (lf 119860459299010) (lf 119860459299010)) (node (lf 2023635) (lf 138003608223814) (lf 2023635) (lf 2023635)) (node (lf 819740897712504839) (lf 999900283486847014) (lf 819740897712504839) (lf 819740897712504839))) (node (node (lf 103915460010125) (lf 981901273039798312) (lf 103915460010125) (lf 103915460010125)) (node (lf 972894631594852500) (lf 981896876067078220) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 14093884496544902529086) (lf 114361558433800) (lf 14093884496544902529086) (lf 14093884496544902529086)) (node (lf 94568469331996) (lf 127557308366952) (lf 94568469331996) (lf 94568469331996))))) (node (node (node (node (lf 1335443) (lf 13690830888) (lf 1335443) (lf 1335443)) (node (lf 3288719401) (lf 1008900880973856812) (lf 3288719401) (lf 3288719401)) (node (lf 66526963769417) (lf 1035944470984310868) (lf 66526963769417) (lf 66526963769417)) (node (lf 3383707) (lf 5682263784414951669772) (lf 3383707) (lf 3383707))) (node (node (lf 1450145) (lf 126457259802696) (lf 1450145) (lf 1450145)) (node (lf 69823350956091) (lf 119852807700532) (lf 69823350956091) (lf 69823350956091)) (node (lf 9445746397716005191840) (lf 1130494775867523092) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3506491) (lf 7010483405318030360596) (lf 3506491) (lf 3506491))) (node (node (lf 86322065875085) (lf 7822239228152575868956) (lf 86322065875085) (lf 86322065875085)) (node (lf 14295867589) (lf 8043699250522946633782) (lf 14295867589) (lf 14295867589)) (node (lf 109412288176133265261412394) (lf 1130511270018580522) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359091) (lf 7969903251635556663322) (lf 3359091) (lf 3359091))) (node (node (lf 126456052375714) (lf 3892740136) (lf 126456052375714) (lf 126456052375714)) (node (lf 8117504253868195217548) (lf 136347898544186) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2040055) (lf 5682263782215928414216) (lf 2040055) (lf 2040055)) (node (lf 8456044555) (lf 972878686393663536) (lf 8456044555) (lf 8456044555)))) (node (node (node (lf 11074084997) (lf 11543593004) (lf 11074084997) (lf 11074084997)) (node (lf 12282388627) (lf 864785693569187884) (lf 12282388627) (lf 12282388627)) (node (lf 12765696389844703002698) (lf 126452293779558) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227927) (lf 6051225687487578062860) (lf 3227927) (lf 3227927))) (node (node (lf 12013756563) (lf 14228111444) (lf 12013756563) (lf 12013756563)) (node (lf 35738356162593) (lf 1035937872303685684) (lf 35738356162593) (lf 35738356162593)) (node (lf 15235326117) (lf 1130491477735243802) (lf 15235326117) (lf 15235326117)) (node (lf 3408201) (lf 7969741118750436147220) (lf 3408201) (lf 3408201))) (node (node (lf 6375858207) (lf 85770363158556) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964745) (lf 1008906379203444790) (lf 48933166964745) (lf 48933166964745)) (node (lf 8523735143) (lf 1130525564072607792) (lf 8523735143) (lf 8523735143)) (node (lf 3416479) (lf 828753601907441700) (lf 3416479) (lf 3416479))) (node (node (lf 58827831877675) (lf 100062672109608) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107603027) (lf 8265123235300205346880) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410315186392) (lf 720650711867850760) (lf 1153058410315186392) (lf 1153058410315186392)) (node (lf 105557411708939) (lf 972885284000301124) (lf 105557411708939) (lf 105557411708939)))) (node (node (node (lf 1188989884648439812) (lf 105565330604086) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 101717107957911) (lf 9150503889449974857772) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853149) (lf 1130493675550572552) (lf 14832853149) (lf 14832853149)) (node (lf 3277089) (lf 6493992581253686394892) (lf 3277089) (lf 3277089))) (node (node (lf 116558702747780) (lf 85765396955164) (lf 116558702747780) (lf 116558702747780)) (node (lf 141300197630113) (lf 1117012562409111604) (lf 141300197630113) (lf 141300197630113)) (node (lf 135255501365474) (lf 1130496975696117792) (lf 135255501365474) (lf 135255501365474)) (node (lf 3440987) (lf 972878684514615316) (lf 3440987) (lf 3440987))) (node (node (lf 2885984291) (lf 900805695837372444) (lf 2885984291) (lf 2885984291)) (node (lf 972891882211803272) (lf 954873077803057210) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1007735) (lf 138002669486142) (lf 1007735) (lf 1007735)) (node (lf 425991) (lf 1044936279626416164) (lf 425991) (lf 425991))) (node (node (lf 11068262641749675245580) (lf 105560230330408) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 48933972369429) (lf 8265123239698251857992) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056381) (lf 747672312316477448) (lf 2056381) (lf 2056381)) (node (lf 116555346771979) (lf 114362363199556) (lf 116555346771979) (lf 116555346771979)))) (node (node (node (lf 13758734477) (lf 15435874362) (lf 13758734477) (lf 13758734477)) (node (lf 136352328261814) (lf 1116987273641803820) (lf 136352328261814) (lf 136352328261814)) (node (lf 12913288357382577569822) (lf 666609718919331852) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244337) (lf 828744804740546580) (lf 3244337) (lf 3244337))) (node (node (lf 10470252690) (lf 8486276978811053899804) (lf 10470252690) (lf 10470252690)) (node (lf 14161584323) (lf 1035927976698921014) (lf 14161584323) (lf 14161584323)) (node (lf 66527500509225) (lf 137999716040740) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424615) (lf 855785094336987158) (lf 3424615) (lf 3424615))) (node (node (lf 1351717) (lf 1008892085552283676) (lf 1351717) (lf 1351717)) (node (lf 14631395522) (lf 116555346772026) (lf 14631395522) (lf 14631395522)) (node (lf 2056371) (lf 1130525565817438282) (lf 2056371) (lf 2056371)) (node (lf 918820090991050763) (lf 7969876236634862157862) (lf 918820090991050763) (lf 918820090991050763))) (node (node (lf 8707655931444491223180) (lf 1117009263874179112) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564352151) (lf 9150593979034708475980) (lf 14564352151) (lf 14564352151)) (node (lf 17249018049) (lf 7231979435594699227144) (lf 17249018049) (lf 17249018049)) (lf 105563585773596))))) (node (node (node (node (node (lf 548869) (lf 123155772080156) (lf 548869) (lf 548869)) (node (lf 3288719399) (lf 1117012562409111592) (lf 3288719399) (lf 3288719399)) (node (lf 16577716375) (lf 112158642618444) (lf 16577716375) (lf 16577716375)) (node (lf 3195139) (lf 936856483759947784) (lf 3195139) (lf 3195139))) (node (node (lf 253963) (lf 112163071557696) (lf 253963) (lf 253963)) (node (lf 34638576050203) (lf 918834384642424884) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556818520) (lf 1130493675819008012) (lf 193520556818520) (lf 193520556818520)) (node (lf 3473717) (lf 7010456383720266088468) (lf 3473717) (lf 3473717))) (node (node (lf 1286173) (lf 900805692213329948) (lf 1286173) (lf 1286173)) (node (lf 46734143692867) (lf 7822284278442500816950) (lf 46734143692867) (lf 46734143692867)) (node (lf 136355080093896) (lf 1130507971215212582) (lf 136355080093896) (lf 136355080093896)) (node (lf 3441003) (lf 7010483408616565243930) (lf 3441003) (lf 3441003))) (node (node (lf 11611185285) (lf 1116978477548781596) (lf 11611185285) (lf 11611185285)) (node (lf 1495254455082893324) (lf 119853881704506) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 991349) (lf 127557308473448) (lf 991349) (lf 991349)) (node (lf 85769020735499) (lf 114360350261286) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 872488965) (lf 868392) (lf 872488965) (lf 872488965)) (node (lf 11215908654132681343016) (lf 7379517379178834346028) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16711950553) (lf 1035947768177016922) (lf 16711950553) (lf 16711950553)) (node (lf 3293449) (lf 6493920523659648335884) (lf 3293449) (lf 3293449))) (node (node (lf 1812111379) (lf 119860458373196) (lf 1812111379) (lf 1812111379)) (node (lf 69823216705583) (lf 900825483422728244) (lf 69823216705583) (lf 69823216705583)) (node (lf 7181492323) (lf 1130491477466808342) (lf 7181492323) (lf 7181492323)) (node (lf 3375425) (lf 8560009907512451268628) (lf 3375425) (lf 3375425))) (node (node (lf 8117414155484147122316) (lf 9150404801462079504412) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 56630151028807) (lf 8043735279319965663286) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315742797) (lf 1130525563669954602) (lf 7315742797) (lf 7315742797)) (node (lf 3375481) (lf 882806692772347936) (lf 3375481) (lf 3375481))) (node (node (lf 57727112241189) (lf 123151745187880) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302214727) (lf 7822338327135587500096) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 828743704423596040) (lf 2039929) (lf 2039929)) (node (lf 1116987273641295883) (lf 7969876242132420296752) (lf 1116987273641295883) (lf 1116987273641295883)))) (node (node (node (lf 11074183301) (lf 12885426228) (lf 11074183301) (lf 11074183301)) (node (lf 11363716796102272647188) (lf 8043681230626878980140) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610379350219) (lf 137999716098084) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244315) (lf 693631313126834188) (lf 3244315) (lf 3244315))) (node (node (lf 46732801122323) (lf 14630764634) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115691421857) (lf 112157300195380) (lf 106115691421857) (lf 106115691421857)) (node (lf 127558517031076) (lf 138001058578458) (lf 127558517031076) (lf 127558517031076)) (node (lf 3391821) (lf 8560054943508725055508) (lf 3391821) (lf 3391821))) (node (node (lf 53330676293661) (lf 8265006121918684200988) (lf 53330676293661) (lf 53330676293661)) (node (lf 57730333745161) (lf 1116992771602710582) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449944113) (lf 138001461477438) (lf 7449944113) (lf 7449944113)) (node (lf 3359103) (lf 765702101304426532) (lf 3359103) (lf 3359103))) (node (node (lf 90068884532267570048622602) (lf 116553870164008) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1745107) (lf 1035933474525855808) (lf 1745107) (lf 1745107)) (node (lf 2056315) (lf 6493992579054663139336) (lf 2056315) (lf 2056315)) (node (lf 7114014731) (lf 12348932166) (lf 7114014731) (lf 7114014731)))) (node (node (node (lf 221195) (lf 123157516910646) (lf 221195) (lf 221195)) (node (lf 100617327796375) (lf 954857687458938924) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832803997) (lf 1130507969201946632) (lf 14832803997) (lf 14832803997)) (node (lf 3260711) (lf 828755799320117260) (lf 3260711) (lf 3260711))) (node (node (lf 12282159251) (lf 954848888546983964) (lf 12282159251) (lf 12282159251)) (node (lf 9445602264933327044768) (lf 123153758814260) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 135255434215590) (lf 138002669240352) (lf 135255434215590) (lf 135255434215590)) (node (lf 3277151) (lf 8560145015501272629268) (lf 3277151) (lf 3277151))) (node (node (lf 6644129827) (lf 918820094346887196) (lf 6644129827) (lf 6644129827)) (node (lf 50032947060803) (lf 109959619084346) (lf 50032947060803) (lf 50032947060803)) (node (lf 1007667) (lf 138002669535300) (lf 1007667) (lf 1007667)) (node (lf 14630469643) (lf 8560081975002093977638) (lf 14630469643) (lf 14630469643))) (node (node (lf 97318390292645) (lf 1035937872303685672) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530389) (lf 1035937873914544200) (lf 119311307530389) (lf 119311307530389)) (node (lf 1941693) (lf 792708305905909768) (lf 1941693) (lf 1941693)) (node (lf 119855223881739) (lf 118761215164486) (lf 119855223881739) (lf 119855223881739))))) (node (node (node (node (lf 286739) (lf 10470015004) (lf 286739) (lf 286739)) (node (lf 4228243499) (lf 123153758814248) (lf 4228243499) (lf 4228243499)) (node (lf 135254427451542) (lf 9150566961834990714964) (lf 135254427451542) (lf 135254427451542)) (node (lf 3260675) (lf 972852292208869384) (lf 3260675) (lf 3260675))) (node (node (lf 1155209) (lf 126456722931776) (lf 1155209) (lf 1155209)) (node (lf 11585104751532957843482) (lf 100062672109620) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123710025212113) (lf 1130507969470382092) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408183) (lf 7969687075554907602964) (lf 3408183) (lf 3408183))) (node (node (lf 18143888187405) (lf 1035913683047710748) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289283) (lf 9150449851752004452406) (lf 117111747289283) (lf 117111747289283)) (node (lf 59930565173291) (lf 138002669289510) (lf 59930565173291) (lf 59930565173291)) (node (lf 3285391) (lf 7969714100451206758426) (lf 3285391) (lf 3285391))) (node (node (lf 88858040197222780681601030) (lf 819749693805658152) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724082829) (lf 123152416636986) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523817079) (lf 138003608354910) (lf 8523817079) (lf 8523817079)) (node (lf 3489988619) (lf 855785095679164458) (lf 3489988619) (lf 3489988619)))) (node (node (node (lf 1409392645) (lf 105564659515436) (lf 1409392645) (lf 1409392645)) (node (lf 3691421747) (lf 819749698637578284) (lf 3691421747) (lf 3691421747)) (node (lf 136903762026697) (lf 1117012562812010586) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162383) (lf 666609715362562060) (lf 3162383) (lf 3162383))) (node (node (lf 10134659219) (lf 136353133035596) (lf 10134659219) (lf 10134659219)) (node (lf 96114251522628260181950494) (lf 1008911876090232884) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1859779) (lf 1130500273559961622) (lf 1859779) (lf 1859779)) (node (lf 3522881) (lf 6493992585651732906004) (lf 3522881) (lf 3522881))) (node (node (lf 4228128799) (lf 918820090991296540) (lf 4228128799) (lf 4228128799)) (node (lf 12027736546106405347334) (lf 9150539923744552026166) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7315497005) (lf 1130507971886301232) (lf 7315497005) (lf 7315497005)) (node (lf 3473785) (lf 1044936279357980704) (lf 3473785) (lf 3473785))) (node (node (lf 26940786647049) (lf 100059450884136) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731143) (lf 918839885556187200) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988130267224) (lf 5682272789415183171592) (lf 1693419988130267224) (lf 1693419988130267224)) (node (lf 112155286732811) (lf 1044931877956026416) (lf 112155286732811) (lf 112155286732811)))) (node (node (node (lf 73735) (lf 14630469684) (lf 73735) (lf 73735)) (node (lf 34638307581975) (lf 9150485875051465343020) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410684874907) (lf 138003608412254) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440925) (lf 6125039685380314759180) (lf 3440925) (lf 3440925))) (node (node (lf 46732801122309) (lf 15033417824) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115691323553) (lf 1008922871206674484) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029942616135) (lf 1130514567479771162) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391829) (lf 936845489448812564) (lf 3391829) (lf 3391829))) (node (node (lf 1297089473536073758) (lf 864776898818342940) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 114912455598217) (lf 981890277923356730) (lf 114912455598217) (lf 114912455598217)) (node (lf 202317522370608) (lf 13960151163) (lf 202317522370608) (lf 202317522370608)) (node (lf 3473791) (lf 792723699068698660) (lf 3473791) (lf 3473791))) (node (node (lf 1400994) (lf 7114014760) (lf 1400994) (lf 1400994)) (node (lf 1794259) (lf 105561572851776) (lf 1794259) (lf 1794259)) (node (lf 1007675) (lf 6494001586253917896712) (lf 1007675) (lf 1007675)) (node (lf 981890277923356683) (lf 122059750834270) (lf 981890277923356683) (lf 981890277923356683)))) (node (node (node (lf 42333143932933) (lf 12214845494) (lf 42333143932933) (lf 42333143932933)) (node (lf 9076653869361651925142) (lf 9150566939844758159404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701915) (lf 114358337101832) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244331) (lf 855785093665898508) (lf 3244331) (lf 3244331))) (node (node (lf 50031738724379) (lf 1116978477548240924) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 136347898544180) (lf 5033730115) (lf 5033730115)) (node (lf 7047274537) (lf 1130496975964553252) (lf 7047274537) (lf 7047274537)) (node (lf 3408225) (lf 936859783100186644) (lf 3408225) (lf 3408225))) (node (node (lf 15235063971) (lf 9150539909450900865052) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 1035940071326974010) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 111830139851395718072385586) (lf 138002265882694) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 16643981319) (lf 909828290939273254) (lf 16643981319) (lf 16643981319))) (node (node (lf 103915728511141) (lf 1008918473160097832) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311307415701) (lf 9150539935839179931724) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826975096895) (lf 855785093397463048) (lf 69826975096895) (lf 69826975096895)) (node (lf 8456585227) (lf 127550731649094) (lf 8456585227) (lf 8456585227))))) (node (node (node (node (lf 1204357) (lf 475176) (lf 1204357) (lf 1204357)) (node (lf 7449600047) (lf 864785690750517292) (lf 7449600047) (lf 7449600047)) (node (lf 53332287332425) (lf 9150593983432754987092) (lf 53332287332425) (lf 53332287332425)) (node (lf 3482023) (lf 8560262102494514708488) (lf 3482023) (lf 3482023))) (node (node (lf 1319049) (lf 112163608428616) (lf 1319049) (lf 1319049)) (node (lf 12684992669) (lf 109955995090996) (lf 12684992669) (lf 12684992669)) (node (lf 141302345441441) (lf 137998105427980) (lf 141302345441441) (lf 141302345441441)) (node (lf 3391803) (lf 6125039689778361270292) (lf 3391803) (lf 3391803))) (node (node (lf 1279039888305586188) (lf 7084369465202851627036) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13758963909) (lf 8265042165009354391606) (lf 13758963909) (lf 13758963909)) (node (lf 61030076604459) (lf 1130500274902138922) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457393) (lf 972878684917268506) (lf 3457393) (lf 3457393))) (node (node (lf 127005875298467) (lf 1116987273641295912) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724033677) (lf 126452293746746) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523800631) (lf 5682227753418909384712) (lf 8523800631) (lf 8523800631)) (node (lf 112155286634507) (lf 882806693846089776) (lf 112155286634507) (lf 112155286634507)))) (node (node (node (lf 4630814725) (lf 119858310889516) (lf 4630814725) (lf 4630814725)) (node (lf 3959873587) (lf 94565114003500) (lf 3959873587) (lf 3959873587)) (node (lf 52232909905947) (lf 123153758896224) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293455) (lf 8191020978444014092300) (lf 3293455) (lf 3293455))) (node (node (lf 10403111059) (lf 126458065109076) (lf 10403111059) (lf 10403111059)) (node (lf 12886466742) (lf 105561572507700) (lf 12886466742) (lf 12886466742)) (node (lf 15906709731) (lf 138002669158422) (lf 15906709731) (lf 15906709731)) (node (lf 3211591) (lf 6494001592850987663380) (lf 3211591) (lf 3211591))) (node (node (lf 6375596059) (lf 1035913683047759900) (lf 6375596059) (lf 6375596059)) (node (lf 57729259987013) (lf 9150566945342316298294) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960551) (lf 114361021456432) (lf 7449960551) (lf 7449960551)) (node (lf 3219847) (lf 1044923081460072480) (lf 3219847) (lf 3219847))) (node (node (lf 10920940892388331929636) (lf 954863182198259752) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 15101206733) (lf 954868681233039424) (lf 15101206733) (lf 15101206733)) (node (lf 141303956185273) (lf 7969687068957837836296) (lf 141303956185273) (lf 141303956185273)) (node (lf 8456142859) (lf 104465953570878) (lf 8456142859) (lf 8456142859)))) (node (node (node (lf 1122313) (lf 16643981364) (lf 1122313) (lf 1122313)) (node (lf 11437512784544503578646) (lf 8265060173910305767468) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305051) (lf 1130485978969063432) (lf 15101305051) (lf 15101305051)) (node (lf 3178785) (lf 720652910891106316) (lf 3178785) (lf 3178785))) (node (node (lf 116558702747794) (lf 16643981418) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115557105825) (lf 116556688949300) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029808136231) (lf 1130531060154433562) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539285) (lf 882806691967041556) (lf 3539285) (lf 3539285))) (node (node (lf 123158188531868) (lf 8265042150715703230492) (lf 123158188531868) (lf 123158188531868)) (node (lf 128107132035209) (lf 1116998268757737530) (lf 128107132035209) (lf 128107132035209)) (node (lf 958563) (lf 16845832302) (lf 958563) (lf 958563)) (node (lf 10469212171) (lf 792723701753053220) (lf 10469212171) (lf 10469212171))) (node (node (lf 24741897609229) (lf 981890277923356712) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 8486457146985404858440) (lf 14698569875) (lf 14698569875)) (node (lf 2105595) (lf 936839991085285384) (lf 2105595) (lf 2105595)) (node (lf 112157300195339) (lf 882809985267433534) (lf 112157300195339) (lf 112157300195339)))) (node (node (node (lf 9887797121270128132100) (lf 14227767354) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 136902151184567) (lf 1035922479409578028) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825364451359) (lf 1130531058946473992) (lf 69825364451359) (lf 69825364451359)) (node (lf 3440941) (lf 1044936278015803404) (lf 3440941) (lf 3440941))) (node (node (lf 85232590831888008332066826) (lf 774704901707366428) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6644359235) (lf 954863182198292534) (lf 6644359235) (lf 6644359235)) (node (lf 8121032777) (lf 137999715713060) (lf 8121032777) (lf 8121032777)) (node (lf 3539297) (lf 1044916484793237524) (lf 3539297) (lf 3539297))) (node (node (lf 12013887651) (lf 9150566931048665137180) (lf 12013887651) (lf 12013887651)) (node (lf 13691871426) (lf 981901273039798330) (lf 13691871426) (lf 13691871426)) (node (lf 2023603) (lf 16845226054) (lf 2023603) (lf 2023603)) (node (lf 819740897712504843) (lf 1044936279760633894) (lf 819740897712504843) (lf 819740897712504843))) (node (node (lf 130303739076749) (lf 1008922871206674472) (lf 130303739076749) (lf 130303739076749)) (node (lf 990909030104334484) (lf 9150566957436944203852) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 14093884496544902398014) (lf 972878683709308936) (lf 14093884496544902398014) (lf 14093884496544902398014)) (node (lf 10469408796) (lf 1044953868188581976) (lf 10469408796) (lf 10469408796))))) (node (node (node (node (lf 1597587) (lf 14227767336) (lf 1597587) (lf 1597587)) (node (lf 35737416605737) (lf 94565113954348) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101272277) (lf 116556689129556) (lf 15101272277) (lf 15101272277)) (node (lf 3178761) (lf 5903624713299868942348) (lf 3178761) (lf 3178761))) (node (node (lf 1712289) (lf 13422641224) (lf 1712289) (lf 1712289)) (node (lf 69823350956087) (lf 123151745237044) (lf 69823350956087) (lf 69823350956087)) (node (lf 9445746397716005126304) (lf 101165002874900) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522875) (lf 7231844334202947633172) (lf 3522875) (lf 3522875))) (node (node (lf 6936696433977169445004) (lf 8043600157037493141532) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 117111747289221) (lf 8265060179407863906358) (lf 117111747289221) (lf 117111747289221)) (node (lf 109412288167125515646877738) (lf 138000118366250) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3391859) (lf 972891879056801818) (lf 3391859) (lf 3391859))) (node (node (lf 15436529831) (lf 109955995041832) (lf 15436529831) (lf 15436529831)) (node (lf 8707800064226900869260) (lf 7822320312737077985344) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16712130743) (lf 5903624711100845686792) (lf 16712130743) (lf 16712130743)) (node (lf 94561490010123) (lf 1044936280431722544) (lf 94561490010123) (lf 94561490010123)))) (node (node (node (lf 13221568645) (lf 136350985551916) (lf 13221568645) (lf 13221568645)) (node (lf 100067571941522) (lf 9150449846254446313516) (lf 100067571941522) (lf 100067571941522)) (node (lf 12765696389844703002650) (lf 1117019159881777254) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3277079) (lf 6125012663782550487052) (lf 3277079) (lf 3277079))) (node (node (lf 14161240211) (lf 123159932829786) (lf 14161240211) (lf 14161240211)) (node (lf 175926223028272) (lf 109959619084340) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906709701) (lf 1130493676758532122) (lf 15906709701) (lf 15906709701)) (node (lf 3457353) (lf 8560036929110215540756) (lf 3457353) (lf 3457353))) (node (node (lf 1318945) (lf 7379562406379015110684) (lf 1318945) (lf 1318945)) (node (lf 57729259986953) (lf 9150593966940080570422) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438324327) (lf 1044931878425788464) (lf 69826438324327) (lf 69826438324327)) (node (lf 3441021) (lf 936839992964333604) (lf 3441021) (lf 3441021))) (node (node (lf 58827831894059) (lf 1116992771199516712) (lf 58827831894059) (lf 58827831894059)) (node (lf 5704933443) (lf 9150566950839874437184) (lf 5704933443) (lf 5704933443)) (node (lf 1153058410315186360) (lf 7969714090555602108424) (lf 1153058410315186360) (lf 1153058410315186360)) (node (lf 112155286781963) (lf 1044942878038360132) (lf 112155286781963) (lf 112155286781963)))) (node (node (node (lf 9740205152082650513412) (lf 109963377180726) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 105015777091751) (lf 918828890439909420) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305045) (lf 1130494775062216712) (lf 15101305045) (lf 15101305045)) (node (lf 3178789) (lf 828752500785184780) (lf 3178789) (lf 3178789))) (node (node (lf 1237015) (lf 819740897712603164) (lf 1237015) (lf 1237015)) (node (lf 7121298999747529801888) (lf 119855223881780) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1108013067185963174) (lf 1130500274231050272) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3473755) (lf 999900282278887444) (lf 3473755) (lf 3473755))) (node (node (lf 3422855203) (lf 7822338307344378200092) (lf 3422855203) (lf 3422855203)) (node (lf 1044953874296242312) (lf 981894675969933370) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 974947) (lf 1130522266477199422) (lf 974947) (lf 974947)) (node (lf 475147) (lf 936856485638996004) (lf 475147) (lf 475147))) (node (node (lf 11068532859376786292772) (lf 1116998268757737512) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12544308436063486623812) (lf 981894678385999944) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2105581) (lf 828755799051681800) (lf 2105581) (lf 2105581)) (node (lf 1117009263874179083) (lf 972885277557702724) (lf 1117009263874179083) (lf 1117009263874179083)))) (node (node (node (lf 95118293049477) (lf 868410) (lf 95118293049477) (lf 95118293049477)) (node (lf 16644513974) (lf 94566456573996) (lf 16644513974) (lf 16644513974)) (node (lf 15101321435) (lf 1130484879725854732) (lf 15101321435) (lf 15101321435)) (node (lf 3309873) (lf 6051225691885624573972) (lf 3309873) (lf 3309873))) (node (node (lf 119857237680274) (lf 774704904928591900) (lf 119857237680274) (lf 119857237680274)) (node (lf 15235326147) (lf 100062672142390) (lf 15235326147) (lf 15235326147)) (node (lf 16712016103) (lf 1130496976098770982) (lf 16712016103) (lf 16712016103)) (node (lf 3457383) (lf 1044936278686892054) (lf 3457383) (lf 3457383))) (node (node (lf 29139809902627) (lf 9150593952646429409308) (lf 29139809902627) (lf 29139809902627)) (node (lf 1679437) (lf 1117009263874179130) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 138002266177610) (lf 1859795) (lf 1859795)) (node (lf 981870486713761799) (lf 114360349933606) (lf 981870486713761799) (lf 981870486713761799))) (node (node (lf 8707709976289488486540) (lf 116556688949288) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16577716441) (lf 1008918475173527628) (lf 16577716441) (lf 16577716441)) (node (lf 17248821441) (lf 855758700689211400) (lf 17248821441) (lf 17248821441)) (lf 109961632350236))))))
set_option maxRecDepth 524288 in
private def p31479 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44de0b184d7032944d6029908f0326135c68f51338e4a1992898c0a9224944be4cc8539132944b60d181a918b9447e0ed81d519dd188e3928622a22b014c0d49114995732ac874c261057132ae83e90e90ba232ac88f812d0276336c689901b1a1d43a60338069198243a467f511fa0fa32ac0288061224e082c04686330c1a18f488f912b80a2038a894c5171a19449e1d78d0aa24b014486d511f814602a488f51238486416c14651218e921a526c4c5471b11447e8408cc0a23b17441bc8c91071e35c288dc58b048641c42d55119825a04cc65e511783a6321a88ac02900b5444e2be8571149609c415c51119a1a135c6b7510f8e6e18aa886c24b211d442e66084d7199940462b785d520221c72884d0870bed441e2c3908720e5187630e874720bd441629b8c2ca2071cdc33650dda1ba1992880c15505d143fe02990ec94f729ec53b50fd8c5e1cd431450fb8a72261287ccb970a722e5287bc5dd0bb600e401d812694f714e453d50d787560ebc6b746118cc219a430286110c3e1aec86b50f58c1a43ce319808ca1e3023431786330c0a183430f86b921af435c02f50ef8e4a1ae284acce9212a354a876c163032143ae26b90eaa143174485050eb85e60cc2874d081003a073a872c3af1a65438e05180a92102330a83ed0e30bba175c83e90e321c9439e02d800301c1439604f8d50a1c7097c15c50e18e4a18f286fc539105543763928632a1b70234319860d0c7a039233fc6110cfd436609981371971435e003832aa1ab019c0348cc2a1a71cd431c4d9380b602346c9861ea1a31c3c3244d2d9a5a06bc63250cf8bba175c048907ca19b14f450950cb837a274c29f89cca19326544cc853f1325431e0b881cea18b0b2412f82b2a063092c15d9030a187081c029808d20f618cc15d860d05661994125818ea147428c33050c18266038285fc11b214d40c61139031031d42f639a8660a17717742ec90b880c301842ee85d9056a08a485990b983fe42de10190b582d6073a859c0951b1542c61c78d8aa15f1cd435a4d578e6e18c2167c2cf056901860308d56a0ff17742eb907ea15b05240468d930cad429e2e8810080c3292c0308d4121230b2415a4a4b85960ad2030c1cb1a52292c0ea8c97040a17446759091011e31e4030810705720404125826104be336465d8d150152058c85350ab811a18cc854c60d0c7a038a030c20500d20ae415a825f057634540b18060864f02bc07440618352424402981490cae196c302860d0c5e1984311808d032201841938d76a14f014c0d480e1031e199e31f870f0ccd4296070805b0c72428e39a861ea1430e3c1bc509f8c2219a284ec74b0e0b1cf4382509b84c203a284cc669011a184431b50978ba2423284ac26105960aca849c35100c542462e8812b025a33648468cbaa11f058c0c7508d816e041283dc227011a19ec6c9c7350c5d29e61d68d769497292c15c4a5982d20662525c5d90af241ec5258c7914f2018c1ac83510985292e52585d70ae229646c985bf04be34540d68810a10b0fbc06c4a59949641ec2dd8d568e2f153430bc6170e2d292e525883f09d241ec20a85c705322964420507f813241f617482b494f317642bc803d007e132252cc58f0bea401c2d44a4b94f241fc6c985d90af2130c2b884eb09ba17445258a7714d60c5c186907d14b141fe27b8d9294f315e42ec84c31b2615c48428a4f132e13d453c907f09bd42162e88a6f14fa0c5c1869084a117006c0108188a11317d4843c7470c3a1ce639c85d4a10b297483ec37b06d235fa83dd07d20f5420e2ed857b06320fc2840c5d1020940262c79008a0ff097c6ab507d84c2355a83dc57b0ae2103a822c42709391a4e20e84f720890c5618a846507e1186e30d8692a0b7416c34a4175884617020b9c17302ea161230cc6190e6141e603d83a4a0ef164427885a8a0eb03bc08850738b1e417a838c72920df1cf434146158e56185435582bea0c3175424590610e7541b62cf85fd04ee1702835d027004541a630e86a6a0cf165c2fb50658582095c353868d8e921a32831c4870d9e418639e86eea0bf17242fb46858d0a0b0430a86aaa0bb1d1c82dc7490d0140f612290298baa40a434246138c261cec81e50598b0e16b282bc22f031a0952390c7210add1b4639686d0a0ab1b8437a869ca0a71b3436cc7490db141460aa84a2a09f18543488256a09b193c825c72d0d09412614a85eaa08f17242f9854b0e8e1d2438850458b521bc6243872b0e5a1bc2821c4c3208317941f8503f8b2e0a7c12a503d8a56175281dc017003e0c9281cc35900c540de05980d4a06b02bc06a50339c26385419d8e0ca063198439a867aa05f16742e1502d852617aa815c70f0c7d40a6396873ea04f05b40b78584a04b16742de502388c20e82810c59b0b851b9639a86e4a03f11841d24411882215d4205501d98da10e463a501985f6406280dc495090140661c68374a02f175415f873b0e7a1aa280ac469052e17aa809c43d0baa1b64808c7490e71403e2ea86790e321d02806c4610bd511162e68475088a0eac2f9500b8b9a0da422150098b5617d4803c727200b1d243a35003817e03fa800c58709fa10742d74fff8b0e164c2d643cd87960f340114ffd8a5a088c2a94ffb8b9e08dc14d828a834305c40d04ff98a560e122d4c5870b51) (ReplayFast.packedGroup 6 0xa4118858b009e18e431f87350e1e187c338805d09fa312c394873d0e761a0c34b85d504860a3414881d902fe0a9c0e24cbf809e04b40a480e121c2196a622c5ad0c120aa442a876d10fe236484b88270bba171c2eb8c45195e0b940d78299031531161549097194e17440808107151e0aec413857d0ae20b248ac8275196232a409782a702fe06048638149195a45b432e46958e1e19c2304c5ad055217742eb82e922b215f42b882a9212e2a3c1378271104e420400e819b0532171c2eb88d910fe2154118828d0d2a1d24393860911ae19ce27f85be8c13162c62581b319e516b64139165112216b415f81af22d221522d6c5d1118621fc46c82a9212e176c2e385d70d521aac357873d0e5a1ac434b872b0ea60a342ad85630bee11ac8a9846f11ae232c2d6841509390aa654788270bba175c3048cc5055219cc62c81a9198e330412f8cc905ca4592339c09b19a10aa6154809718b10aa63048cc5151e209c2b8857b0352331c6608263081e209c3048cc5198e0aa40da8cd7188a16ec65f867311b132fe4138a8f198e458c89f8cc88ce7235c62587290e7a1a0c8a088548c13026462c8673225e19cc1548c45151e209c2be8571197e09bc13b88d910fe235c42a8231048a1a2c35887330c1132fe33982a9193202bc54788270bba176c2be857122ce09b466082d9034a32fc02380d5012604928b3ca8f04c6331a339c2b522cd18b633986e90c59458e12f82cf22c545b63878671038945ae2c7846f0d2519be8a586aa8553215433782a922d3171c46c887f11220a740c5466f8552209c42a8cc7050619bc62c81af034a331466090c522cf33248b2c8d910fe0a74448466f8186176c2bd866f22be0fcc1fb842f194b00fc031466f8bba176c0478126855321541548c590b8e21fc6528cc122ca062c14c866ea2cb209c0d18099198932961548c59198e2a3c12f866f8bba175c04b809905c90aa65478cc704ee030c622882711b221fc3b6885511ae0aa439e87290c1313e462542a98462013c6228a8f0496209c2e386830d2e090c146829102fe06040d282a705520714660866f04c61c94652863d0c11458e66081a91989458642a915f91720334405515d8672332a8adc5ab22af1754394873d0e7542a60a490a90cb54546343866b8e3219aa891c70f0c692a3e43f8a8f10d60a9446c46198c321b52547c87f151e21aa625c58f0b552a3e54785c7046e45440be91570566312c8918ab2a2af455c15c91511992456c69782d922b3174408281010bba176c00e8017016245640c4515b8bba17442eb85d904320b9408290bf003a005c0c481cf03fd45660f88128995732ac68046db8e7a1b6a8a8c8d90b2e08dc41385c7051a1a6434f872d0d621a443a9825704aa037c0c6915104fe455e15c8d46a2a3171c83385790bb2453c23585d10ae215ec613846f22a230c28a7c4ff09892b8e2e88adb0ae215ec235846f22a22b8a547c8270b8e2a3c11b914ea2ab164c2d5825503560afa8a9c46b0ba215c42bd88d9118611bc4659151884e1032547c8270b8e2a3c118914f851a1a543a486a7229b089415f514b8e5a1caa8a4c637011932c666490971961451e16790baa28b425c66346cf8e7a1b3a8a1c58b228308c4122513f99b217445cd85f119aa44f680d8cd0a277107c1f9512f8592331a834c2bf20d21a5288fc231048544660dd82d9217e430c64681d719e1445e2e880b1023a040a871c237054a0a323a3c7490e8e41ca01ac061006a44ba83fccc30a2e333a01ac21920fa00d468281a918ca025c83f501da03a3162864c0f108ee335281cc205040e33fa072c0511a4e438c09d80e4806b086401a8caa9b1306bc6764c8381624202305c60b1b1231fc0848c829b13043c0858c988c17326c65e810d1909062e2c5818a806b00d404b8025006a182c525d0810162174408085dd0bb6265604781288c1b33940968cb48c17025c8748cf4831708c48914035804a021c1038053039617440c58a6d132a28dc0d481ab225a03c46308c7718b2058c84081c5003e028c058866f06fa315439284c118da182c63482ef006a00520c5c02500c2292c0c58cf52102007400b8189225a183267ad119194a04ac653418b80c20094525818b0af215c484b8d89025633d462d4d89831615e42b88c5919eb06a427390c893333374095812d1986425c656460d8a722662012c2190049182607080a9014a3262302c1c5011a355c336402580c232ac8748053041641f42bc85710c12183481c806b011a18bc302862909ce36240128039007a00fc85d81cb218643240d18c8719ea0e0403b50c3a23e445c6454d898ae2182403090e90af6018c04d8d8906b2103a81cc6090bb617642e8809b1af20df41bc82fb011e0e9253dc03d207118362e8857b0ae20ec41d78d751ae21204248840e8c130184655860d0c120ebc635460980c232ac3068053041641f48618c6100d2023486686310c1219b489d82210af215c463584d709ce29ea89dc16300d2082c0e890bb038a145c63690a118e1430e0e581cf03a242ec0f6801d02b244b484090c300ce3162306c1a90eb218344158541104d18360d480530416023431786330c0a183430f866500b620ac41380050a7e0642866c05304160234319860d0cca058c87690c3099a432c86651398396073c0e881592185)) (q (ReplayFast.packedGroup 6 0xab68c2807306ce03b6076801481cb039428a832b055a1acc1088a79026e019c02785d1011a18bc39a8629055e41f46978ce722e50abe072851506560ab40508d5d218a3542156c13700ce0a1c10781bb0ba229e402785dd0bb2023431a870f0d420abc68e85f1055a352c850901903fe0de451c83b5044634c45b383391a65352e6a58d389a3b29e4107804f011a18bc39a86291a3a35026a5c22513a534762e8916519cf07548bf9184855f29e4027808d0c6a1c3c3508cfd0be20abc156824b057617742ec809314b208041154b9781420b3c673432b81ca2e5c35982110ba2145453c813700ce013c046862f0c661cd439286290cca358c6a58d1d214240641bc837d06fe0bac195809f09ae456466d4cab995634126a5c6b31ab2342c6a58d329ac729e4033813701ca2e5c3598211009e023431987250cca02846b88d1d8422013c6878d5d02c6135c15c824b03292e5e2b885150af2139c072813700ce0a1c68e85f1172d347668a8163041e174453c804f011a18bc31887350e6e187c33681c319fa350468e81d505f6325c1c8837a99fb02846c540e58ae215ec67e80e5218e346c15c82690825039607285150ba2462a359c0611ac5039667e8a79026e019c0278d2919fe346c10a90f50c7a0ae412580e5195a43a468c430b8d660c2a68ec04f1a2a35dc6a08d6d035200b419c805e99fb145453c813700ce013c2e88cfd218e347c87e808d22fa406468e90a506f933f614c91690ba2145453c813700ce013c046862f0e6a18a467e91532317073c010837c972f2e6c29b8b96a30b009c03b51538be229e40338137053245a4027808d0c5e1cd431485710ba214542bc84e71a3e33fc26b8b9701de462c013917f00e933f603385d11a52072c0e781d1004205ac1bd8cfd06fe42c40158077192d14568c984391afe10dc53c813700ce013c8a98d21042246546ad82b90496023431886330c6a1cdc392870f0cda18f433286a1230a14528cac0a12329454e21c8d7f14f204dc03391969a9706a486645158422343428a8d5b05720ad41258d4a8a2b34340b18211189a04dc03385c7050e17c40e181c9055e14a428a9152a32f013c86381cf1a1a05640b5821519f2069488890989a97013c84781a91a960b2469a4d538592354a8c2c2690b5a4612195c04f0d72199419583391a1234c40b181a90321465669a8d21053217742eb85d9013e025467282e51927324c0ff917183aa45c28c6c5dd0bb2072c0e7816b2319464e21c8d78a3230044194518f83a600d2867c093219d463604a8202a2e735846ae8c8f087245ca8c5cd271916348c21c90a11a41462665d8d630152461e14380f8a2ef338c86b810b2239313e14385c70a2e10e421d836d1736071c0e4836f189e17b48bb5185997210e465a51838e4a18f40715181a1fa346c1088d6288fb17c423e517f86fe0de28bed0c71a45038e02780e2a2f7076483fd07f19b10dc628b8370a1fb083c87e50dd88d64372852c6330e4a1ae41758021009e0ce4852832aa2f343146a9492d821624b28bbc16702ca14bc808436d841e0a1c008801301f20db40e450f1809e43c28aec2eb05f645741945131a26232b286bd0d71aee0e9c6bf51758c5e02328b9d0a11ab545c615e8287146145be88b82091a3545b686a8cc302c642628b4d169042a085c68351699a2a084c6b151678056060a8b2cc972142362a8b1c5d11a3634842f88439185145660338d09191200b40858074a2a709441269010a13342640c85147875e338a38fc73d0e3e15ba8a0c29d135d41a62e8906905360a7c5c54b098ba22c245e082a5169d44fe02380d48cfb188c33e50a9820e42a2891c1a9040e190288ccd2903ce33f288bc20f040a34ba014c0270052322488b8c9ca1fb085c69450e7a12e43762b8857b08254296266819a8c83013c32086e90cd2063c00780052149190602786270c82439a53cc3b114f142d686e8192a0d3174459c829d15f1355e87086469a5b00540468d570c0d33c667890b51a2d079e0b581e699e705ac0ff4cef815e426a66bc2e50505326e0f481ca989743f40464c45808607b40b58188951f345c1438d2e8c1319bc16141e783ce07322d6c0a901c1076654782a90b5a18240ec4aeba2460232304d0970bba15f42b885d9217e451c3044ae38b0e312a395d081016204a22d6c72b0b5a33cc2d6872b03b20aa40e58cef10aa20f488c91688e570aa4395818915670074840472b8ba2005c082460984ea431c04e81fe8b5b0aa4413817d0b5a076484090bf003a1a5c576818114fd16b62d681d88bef0a7415f45ad904e06cc2d6858718961cac39686ab035e05f41549097151e015c09f8609210242fc00e8697039617dc0c082c31566446416c8d168bef0aa40be90bf2102007434b883c8b5b209c0d7817d0552425c54780570b8e076409f9081217e007430485f703021a5c53f8a3714fa16b413b8a3c8d2f17742ec8683839e08022fbc2a9212e2a3c2e38aed15d62a84571827715660b0c14e86a90d5e1cf435886970ea60a342b185f68c1315f42b8826f059e34b22d6c29d0462062c14681af20d1076654785ad0c1209dc15d804f0552092c41385d10b8e04048408107014602c446c887f0eda215446b8231188a32fc64d868303b20382341c13b027241cc14686718e9618fe39e869683b3) (ReplayFast.packedGroup 6 0x35dc2488b9501d902ae621813500ce013c8b4808d22d203942e885790ae2139c1b780ab015b135c64340ab8c621cdc3368645026a039403385d10b8e363c6288a13050e058c5c38b8b01f2070c5c285ef015a02ac29484d5202133862e885790ae2135c2738c87985214e46134669a32203e21b7c5d10af215c46ba8d7709ce17c48828c28841f013c046862f0e6a187c02f8005213103b6194832f05d60bcc64d91111afd039610785d101ca12040768d71092215c42bd840f21d23522076c0ed1ab2083e07285d1090203b4033804f06de083c359907d075e34bc6438b9704160cf40958007811a18bc31987350e4a187c35c805d000e0ca2107c36f01da0394033804f0ba215e42b886b309ce0ebc49686690d721c94319808d025603c41078ce12036336c26b81a9139933862b8857909ce343c26b90f8972f17445cb4c879aba12446af4b979aba406c670436f8ba2039424080ed00ce013c2b8857b172e313467686b321ae33dc1088cf9011a0dbc6ad8c871af10dbe28b836e99f303ac0958cf519c209a415c436f85e6013c2ed85d70c6218cc39b87250d861ae41b7832906620dfc1998339099a066c00c80210142128c6b3841f064933de86385d1090215c42bd8d231a36321e24882b904d2103a5cbc0ed01ca019c02786b3075e321c49686b90e4a18cc046812b19da2e5c6704ced8ba2406c1678d5c925b0ebc2e88481009e24b417582f3193644440e4832e993717441be4c87842a310e0508d0e925b0ebc2e88481009e0ca4198833d09ae321a334c20b042a34020e3cd791b16145c0e3420f8ba2337c80d8d3882cb191433686c302c9071e2bc85710cd2343a076c0e50bba17442ec80ed03760a1c0e38481041e24b46268d33223a310c03681d51aee15040ff8a38925b083c0e380ed050e0ebc4964c47867a0ce46b4492d8ba203941be82fb09020de407585dd0bb635b485891651b160ce480d83b319d60494496420f8ba203940e3848106fa0bec175837906fe03b4107813500ce013c046862f0c661cd439286290d72311c6b2802d189a34cc88e81d500ed31362e8837d05f60de42ec80a10126407a623c04f06520cf419c8d690922359a0e3d0d7038d310e14c85dd0ba2175c6b88d332036338c172836d857a2d520e3c0ed041e04d4033804f011a18c439b86450cda1b0c0e3836d02ca35ba1b6cd77038f03b41078067026a013c04686330e4a1ae431887370d8619b4322828701ca11ac2e885c71936059462684810392071c19441c9867a35ec2488d78838f19b4033801305ea0724286901282cb0a1c107813500ce171c21d836d0a2e0dbc0e481c717360dfc297800f02ba059c0b281d10bda03d408380712022310c6238c9d8086021264dcd7f01da083c0338135009e023431987250d7218c439b866d0c8a03941b682ae972b0cf46c642af809e17442408329067a362c2488d8c81db04d407280670ba203b41be8021055e073c68f83af1a510abe2e8837d0042073c2e8837d05d6013c68f82af0d721c9431990fd011903b686b8b95042e04d40728067009e023431987250d7203b48638d211a3e0cae86382f3055f013c2e8848106520cf419540ed972a085c09a8cfb01da0abc09a80671a16085c027808d0396073c0e8815902d618bc39a865f1a6633dc0d49166855f085c0338135009e023431987250cca1ae41578d0d222234d40d4819100260cc2157c067009e023417982ad055e3402643cd110922343a157c6310e6e181c31787350c3e019c02781cf003200740ac816b19da00ac0d7801500be029c19e8339193a34448428d08855b0bcc027808d0c661c9435c82ae81db019c027808d03ce326c0e581cf03a205640768d6f0c621cdc303862f0e6a18a4033804f19ee324401582ac81db019c027808d0c621cdc303862f0e6a18a4643802b19f2343464482f301d933e602784d7034a4262643c6310e6e181c31787350c52019c0278cf9190e0bcc01380ed81da01ca67dc21700ce04d4027808d0c661c9435c8d2119fe347c02790ea972b03946bf90d71a52431c14c9169026a019c027808d0c661c9435c8d770ba20bcc5ca833d1b1a362c627c49109012e560278328942718cc39286651a52431c68a829922d2013c88c81a502b6073c0c7801d0496093c0748cba8cc306a4289c24f0c81084e10482131a010cae69184911a490396072832b1aea144c3508d610a2a436409590948a2b363c3308211075e019c02781630a2a135c5ca90988d43019c09a8d8f042217446ba83af009e023431787350c521a8469e8d852142339c64a451381ca363c1958d75075e019c69390c71a26085426b85131ac204d48638d13142635d435090f1172b06a469e4a138ba235d419c8d6b20323612350c0a11b0919a6273863789ae2e52195c0e51b1e35f41d5832b1ac2144c69385170c6e1986689917920f918de0728d8f0a26349c03380eb0a2a34f40d48a13219a43244e745159aa60ad2289c067009e431c0e58d13039e0ae415a81d1042a05640b5824b057633ec0d2818f0cd2198437487350c6e19ec0468227025634f41678ce8865703946c783ab00ce013c09a8217011a18c439b86450cda1b0c19590c7189e349a195c0e51a26363c027832b1ae90ed6289901086570eac0338135042e023431987250d7243aa157c4d70661))) (q (q (ReplayFast.packedGroup 6 0x13c04686330e4a199431787350c52074400881d9035241ec29b90692132064c1b4800502b6093c03b8ca903da3202157c04f195e0abc68044918d6a35da0e4c01103b20724863866d212e135487e866d0ba20414051909721ae00440ec804f092201ac046847d8c661c9431e80e308fa32ea248c04f1a4232d403490aa855b34d468b85171a8107268b4892d212e1c6c8b4892d0ba215f42b8909704ea435c2bd89550902103c21284910cf607246c582ad1a1d25568b490e7125b435c00885d119b2333c66082ad025e02b489e8cbc855b01ac15645138a2632ca330cd0d0cc232d238dc0110ba2124e2b8857b027204bc0568ca70902124c20746e7a22e45bc68b46c386fa356a322c0f90c891ad62e881050146425c00881d9009e01ac1d5851719fe32b412790da8c6b18d404646a18022333233dc85f11460a9443940f98bba176c2e880f88cdb00448bd4669995a32fc66e46458022028466845ad809e32ec1578d1489ab04e465d8cb508fb145c65642af849e038209bcd2909ae33fa07cd0a7020a02c4049809d02510396857861e815b04e409e8cb9212e3352055c71b0d621abc161401181ca02ac00880f900c241f40769127035202b207cc011015603942ee85d10bae0abc53c80ed026e03e41438b87171615046c7901b05ca33ac1b8c2bd169d03e60088a790d6603e46b042af802202ac0728a7901da04dc0e183af055d070e2ee85d10bae1acc6948d8f218e406c68a82e519d606a415e89d6826f004453c8d8b1b0a03e61d784d481db43946a04011815603942d6801100c241f450980ad8ba2282429c8a04802316b405580e500ce013c09b80ad218e45bc04686310e6e191433680ed002235648b7813700ce17441438b8701f211f400781c303aa44746218668802303b409b8067009e16b405580ad218e45bc04686310e6e1b0c31787350c5203942e880111aba1acc1b88d5b2142339c647401181da04dc033804f0b5a02ac05690c722de023431987250d7218c439b866d0c8a03942e88287170e2e2c07c8011001e070c0ea847d0cd214fc198447d8ba22e2c5c385391b1503b605690c71a32347c05690c71a46346c694813700ce013c2d680ab22de023431a870f0dce18c439b86c301ca17742e885d708fa41a458482e5203603b223ed0c700ce092c131913081db11f435040ad826e16b4033804f22d2023431886330e6e1c94322866d0cca02b40768d5901ca45a409b80670ba20a1c5c380f9001e070c0ea911d0cf644a468a467b826e019c072828701f2028c2e88b8b009e06a484790ed049614f4074918881db02b46ac80ad1a1602b409b8067009e45a42d680e50ba206a433d80ed1aee14f4504467b815a347a076c08d0c5e1cd433d89552132092c0ac9069039a074411340ad826e019c0279169011a18cc39286650c621cdc33686450b5a039405680ed0d6a0a1c68386b30352135c87646b58ae215e427380e500ce17445c38b8b01f22e14007853f03860754334c095192d03b62b8857909ce03942e8866901da341a334c0e5026e019c0279169011a18d438786e70c661c9435c86691a2a24b423e8d128cd3039405580ad0ae215e4273813700ce013c8b4808d0c661c9433285ad035246342e88d29226a135c5c282a5185102b62b8857909ce174468780ad1b1504de09a812b172e04da2d6c0ab01ca34e42d68d3320fa34046a085dd0ba215e42b885d909ae139c6138b851406069467881bb0a2e06f469a8a6b214207fa2d6c0ab1a6602ac697813500ce013c6a08217011a18cc39286b90c621cdc3618d3901ca174435a90c71a2e19a42d6833d0d42313c69d46b59a8224b435a4a13835232aa35ac5710af2139c2e88d2f1a02350469e85f109ae30a2334c067009e02ac88b808d0c661c9435c86310e6e19140dd80e5151e19a22d6cd2f0656350228ad039041a34021b7c05f0c3e1cd435a8328815702ac1b78a79055f13546ba40ab81560abc09a8cf9059e33b409b42af8156431c033804f055e0ae4125826900c21454108808d0c661c9431e80a1009e16b465b42af855e02ac86380e5190e314428a85d1192114560508d228657174414385f117150abe05590c700ce0abc14c82b9049609a4030832b0152437428a8cf704224492195c2af01560ae413480a1196d0abe05590c701ca019c02785d12302023431886330e6e1c9436186b9190e284c5ca86a10902313419581c905e60dc41574a1380ce013c05590c72302023407285d1142632461438b8b0be233f2643c0a11ab9314686380e50ba235d42408d77189a347c1438b871887145c6b74b958c661c9435c86310e6e1b0c32280ab218e0394033804f0ba21a842408c4d06520cac00891868d4303940338d8f1a4e1a846be837185e60dc228ac5151a4d0cae31987250d72431c1958d20942718d438786e701ca11f45094137826a04dc6b040ab81560ad416480a11aa1255685a808c8bdf083484740ab815603946ac86b319c2341a076c0ad0d6502ae07280ab01da0dbc26ac5d10902039407585dd0bb6435c6b883792142406480d8491076604946b291771ae60d0c4aa436f875e33f2076ca791b1e0ebc1b740ab815604d4033804f22d2023431987250d7203b4496862f0e6a195c2e88481090635c480d8ce30296042c0498c9081db1744240804f1b16) (ReplayFast.packedGroup 6 0x294002909718ae014485490a6829b292c63340ad814a0382045c093040102260028c648023022400890c70159022604481d9029902260448097029902260a68011218e00142e88c79011602220a6c005029a319c04d8d5d029b175c2ee816505ca00448638005029a31b4672808f041d053600881650bae17741728213013600440b285d70bba0b9410990c71a460a1c142814d0bb617442eb848109461094031414d9a4607241438d3d19d20af40a642858bb617442ec803b007243dc01f860b074624cc49c8369125d084e8638005055a318a0b2cc8702ca001404c8c6c82cb004404c90c7000a174463c8c610756145c1438b8702ca1cdc35b8c6b07560bcc3e28b9b0a7a0cc2008c01119a2001404d8c5883b3001404b8c66802300440028c6701363572045d01b0051004604580110ba2406c04b802881130014630901d065631d2008c1c701160014008808903b2317a044c285042603b404b8005203a31d42f885d11412311489640118116004404b8088850b001404b8c788427001404b8c62829b17445a78b550872145c6c7408b838e00140458c6d029a076604780ec829b34d467282bd1afe175c2ee82e51a420a1c5aa853916b1022e0e3808b01da084c002814d011e317a0a6d0b3011e04d403380530756023431987250d7200148758c6a81db17742ec90b70395022e2eb85dd038e0b9407682ad011e071c2eb85dd05ca03b42ed85d903fe049414282a903b2175c2ee81c705ca084c2e8808b0902120c0a6408b838e175c2ee82e501da176c092808b050b17742ec81ff0ba2171c6948c4919ba322c15e810b128a23e4495894f129610ec29482850bda0ed2156c00518f2318462d8517050e0db2076c2130ba20ab46808d17151e03b46a087c517362e1c5aa829f02ca1cdc33191371a650aa666d9171191109a62769046841f348469a85dd0bb2324a0a6c0530bba176c2ec81ff024a0534107809b000a316c8b88c52841f001404d8c62829b04d403385d11a2e322c66e810b057a05344a589450cba0dac57541d98bae17740e382e503b2023c2ee85db0bb207fc092820f050e09a4154843919d245c464a42a98ba22d3c51a82bd03aa3212134c5d119be323469e810b087224ca107c5d11a2e322c66e8d2702160af421c894483b300142e88c6118c6316c80e828706e1072621c832b1b15071e0508137813200a207ccc4b00ed02b683f82a881170a1c0e38d70811300142bc857118be319c6368c79050e145c273863718d500a60028c708023349c69485790ae2347c273813722c50016002808b00220ae41348029059e03e467a4029802241f400240118ba202240e4808900221744014918b198500a60148011198a33040d48089000a07642bc857100c2139c88590cb132642ec8508cd0811317440448105003a073c2e88089020a005c00e90970052001400881d900c20ab405690bf217600d40c490c2815b022c00881d91332145c30640898052022c04480050022013c6608cc5035219b40e581cf03a20ad415c81592061022e002808b20fa03e400280ad0117022c2e881c900520014008804f0af215c46608ccd198a06a4103806109ce0ebc26b916d0f3244e2045c00501160ae412f82b50bba175c10790a701f20544174420f800a022c056c2b904be0044663408b800a17442be857101160ad415c82bb049602b484b90a7020a444c1388107003a028c16481cf0a2a19a2056c005056a00446608207225e3312045c08b000a00440ec853b00c1022e04585d1020a028c00e90a7020e425c002804f056a0ae488981cf0576092c3348069011a18bc31987350e4a195c31e814901c2329a045c029000a0a640088cc5199e330404583ab0d65022e0d48011199e01ac002804f011a44e43198cc30e4a199488682b880530014008857d0ae20ad415c82c9228a09c2002c0110ba200146648105003e1b0c008800503b200a468390c71a36145c3594029802200146588029027604b45cb8d60805319140028d2f002232c466485d1020a02c465091150c3e1cd431c80a301c5001632280110ba2001401490c70dce022c09780ad09021c6c84b8cbd092a3342045c5d10022022c0e48ccc811717440e48011009e435466c83af011a18cc39286b922ba326a014c0050c8a00440278029011602b464d871b05d60bec84b8401199633146668cc1188e00b40d4836e805319141098011005234cc6668d0b212e06a428940298c8a00142e88029039304140e1c01f06f900a61098011009e33646628cc122160ebc0d48c9b05f6332c19c820f0c22002c0c840058022076400290c70cda425c26a8005218e19b42e881050146191484b801103b20ab487e81c9009e17742eb81c31aee32d469080690052023453c85411af235f480d82e5228e0af444a41c3800a431c33685d1020a028c32290970022076415690fd009e17742eb806b038602341d483ab06d6363c6c5901b05ca33ac15e888a838700440ec90c708f900a68c18632800b072400885d10d42425c2498645039245a43509097000a19846994005a2d219140e486a1212e15f42b882750022076424881bb000a03b41d483ab06d6070c6c540058396074403585d1020a028c8538107212e013c046862f0c661cd439286290c3e18f42d682af000a00a40398c8900b607b46c4400580d6)) (q (ReplayFast.packedGroup 6 0x42c7964cdd8e6616aa66dce87021e390a66ac109021638aa668c10d1cb5333e0b8819a82f314a40de873922420a2a0bbc17702f21612665c16903350cbe26b832e9993116c5014cc7836a3dda662c5950be90a262e782890e3d1d1e3a38726997b0ef421f4cbb8446405a65cc7410a3532de2a683298c2e1cba072c0e5065132d62fd859d084e09e42e04cb3813e024471940f5814e03d2658c04701b132be331860e995b02f408246d58d520b02323c051215503d609986d50c8e03d2655c04b004532a626485310a660212653c20502ba074c0e247518cc21d4436f863d0a7214642af85f29943412c3554c9788d2020c0944c9585d202842514c938cc61d42648c5fd0bd5323e22f83f081bb02c407e40d781ba005c06b4c8d8a7217d2645c505042532261f8857f0985321e31e8c28990b0f241f84c838b12182a216c42d18d1320632a811498f314cc2f54c778b16182a63ac60b0c2e154a639c045072231c617d832498db08bc332824298d719743074c6988b20f241f94c67878e44ea614c525185131961e483f698c70a741474c618a56181a3a1c52b0e85317e18e83f698bb16942094c5b8b4a09ba62cc31918af0f1c1fa4c5586320fe2629c5ff09313146117829f04ad313e305863d0a3d0bf62bf84c50986012c17e8324989b0f1c1f94c4b863a1322624c6992096450a623c3050995310e2358452985314e428e4b978c8a183a5cac6310d892d3e377848696130c648214aeb8962008a550c46f08812a3e36883e094f3163c82c4a6ba2960f842b09058949714ac1c34a139426091238cc4b10e31284e2b1905894130f242284a03879e114a4ebc66f0581266620f849c9327088c0f04955819a0452496c63d0c1524ae2ea855d20b11f1639c823122420a423ccd1570b511d2611882908e8b05ac0e6474380d601941c34741a2961c1a39fd15720b11cf603380650227051c089473ba296416239bc3bd08851aee02986bb21de427c879800b03211cd600b81888e5b116c22a47218e42378c10b8dec8e4b434c3144723870200cc07c472184160824701471d88c604a2072c0e500b91c6e05b80fc894314d41d1444b8896400a24dc4a10bc2126a38cc4af00451c3e1e7845708fe1142384c0b1023203f2381c4670bd50b5e16e82d70bd51bfe1e383f08dfb092c15c46a18d421be600e80d48deb0b4c2f5414b88ca17aa00ac14b0c22005218ac421078e0c5232cc14b00ea443c32c4073821e00bc03946f384620a2a1a9c35300c501ce0ea807283ef40ac00a41f583ee07d42f546eb89761612166c2cd05051ba616685ea8dcf448439c46e1a256355c07b462da146171a0fec133015244aa0fcc1fd0bce07e2039c0730c5a071236ad0e122551b2e2ea866d05810bfe17f82fd0b091b2634686808d8f421c2f946c38c1e198c24346c18ca6183a139c0af227d09ae135857704e503e603280f88d7f014c84c46b98b92442235bc5c9220d1ad62e490088d6713a481940ad825a02b2071c12d01c51ac609691228d5f01948c2418b8b9e062a352c5cf21c51a8e002901c8d43011c0c4469f8b92419a02fc04f00bd016e027805a80bb013c02e45218b96148228ec5cb0a39147e2e5851e8a37172c28d45198b961462220c5cd088110f62e6843c81eb019c07a418f80a6063a03bc06500ed071603481c481ef019c07b432d80aa0cb2039c06500e50ca602a832886630154198432f80aa0cba0cac0530329064602981908327014c0c940e180a2038203ac06500e9091e2c58246848b162c12242498b1609221f2c58907c90f8e2c483e287c316241f042438b16090a2d5c5870b5517ce2e485f28517173c14544438b9a110a21fc5cd087d0a462e78290851f173c147428d8b9e0a322d7c5870b5d0f7e2c483de8beb17242fa45f98b9217e234ac72d0e411a4639686fc8d171cb4348460d8e7a183233dc73d0d8d193639e864c8cf31cd48ba45ed8e6a17b2336c6b10d5d19a6358869e8ccb1ac434546558d621952331c6f50de5198637a86e08cbb1bd436a46538dea1b2a324c6f50d81191637a86528c7b1c6438446398e321bfa31bc7190d9118ce38c86be8c071d2430146318e921c0a317c7490df118ae35286ea8c231c3c32e45ef8e6e17ba2eac7450ba9183e3a185d48c1b1cec2ea460b8e821752303c73f0ba915be391856e8c071c742b740158c1e00522f7c607002917b630180148b8f014c2f745ad81520144860453b8b16447a0bac59d02e91456023903688a7174422944558ba21152228c5d108a1071e1b281c68a27001463c44d5800a31ca249c00518d912460028c6a88fb0014634443b800a318a1dac00518c10dc60028c5e86df001462e436d800a316a1b5c00518ad0cae0028c5485e7001462942eb800a3162173c00518cd0b7e0028c76855f1a1c156c7190cf10aa629885ea8243457c550411f824217a408f42858a6a07ea109c4292049083e34a864883b31ba435141c985ce178c16f41c78132059604490910021053600e8198811b01940ed803100e500460e38011000a053404b8c6d18ce01ac8538119020e42fc84b80050ba2318c62b8c5318aa08240288139005e0594039862b0e6e18c40468c710752406c63a4165800a07440ea81cb18c105360088005029a071c0088a4b212e00146318c5718b604e415e8c8318aa) (q (ReplayFast.packedGroup 6 0x3b8c2f88edea27f452c571513d884a0d722b5c0cd0baa313c332856b048944ee34c9139a096091256ac5870b122b52662c53d198944de2b58290a26b18343948ae2a26303344034c4f8b96313a0c5c29d031544be2e4860d0e523612896c5c92253163c68e5127985214944965123844a31d288fc4a710a51d063a08c28a23b343c1245119828e044288bc0cd028e3a9288ac1cf003a03f2889cb8d0a7e2e4a888c3e1221b15b412247c58b9e1f12885c589019a3202884c5c90b1e1cfa85bd1570b5d421638d841295db17242e58aec9fcb106442b4e75828e32ba6bcc0651ce901ce1028072868f3f941a34d758a7235e23a8c5250ea10cbe1d7832e8d6b161c35a442b88be10aa017c02f216d33662349084999b14946ba4cc3853e1a7a660c0b701d102b602880ac8edb019c66680691986431c6608cd90af215c43b64d578bf6355a883c5690885441621086fea1ff019c03487488edb135c273876a81cb1db4072479f8b9217343f3476d8f3e1db26c5c0c304911ece0aa8d8a8f3f148c3cf85cb0b1601ac032860b0c6e0e1a3cfc58b0a4601ac03485310fae172c4968c290fb5078609f821905d1039607285330f3e08843c740e58f6614cc3cf852300d6019403481e10cea18c461487b6800f001c000800d01c943f60b4819ca1f3154c19485ae9d3b0a6c0a38e9ca167011c06d4fcb9f963f5428b8f90a13314b45314cfd99fa3c6a668d0cd19a23c3a5f3c0a1013a126a5f2cbe517ce14dc5f44be58a7a14e45f244dd8b4612b426e49e789d613e44f346b3a1321aca70ace15213342cc84c50f58792114a878c4b5004543b605b909aa1d7168426e50e78ae615e42bf90e582e6066a871c1a9040e364a86ec46507ed436e1de83de9a97352c39850d98be6401c82c4659805e1962804c15b20110aa623482a8a1af030c6334caf995e123286ac12d0c8d434e12582b0a19b043c0848e4aa1970b0c24686630d593d662608f58a19304b4052c0a52255431633785aea18714bc30650c184460b0a1d0c45b074142de08780748cb3043c32c50b589863fb62bf83f69fc310cc37ac465078e0fda324c3290a95190e12786b08c5712b4261447988f218ac32142db85b61bd21a4c64906913f7e33282489c0b16ac8388244868306a410386790c8e187c001805a86770cec1a08e04868f3fb47ef83471fc13fb61a183451fd93f9619c833f067a3f92859c33d067e3fc2858c20d21fd38463a38ae29c17384419a8e0aa013068c8044c8f878e323a855ccdd1a6542a629290289b8b07540ed8dc4a14b463c1da4d399a72450a851c1a51eb142862b18244a1333f9c1a38fe8a12b12b426250318afe15cc2074ddba062376a324c6490e61424e28384ad09911396226848089c313942b984e09e1711946264e5786723eea723ce471e16043472b4e47821e04247235091878e119462f508f8b1e17ca842c53501060e926cec29d20e53666394906f0485365e6cb8d9f1b2a042c6ce4d979b2e36640868db49b2f043c0848d969acb167c13b8d64a0ff16742df507d844a0b0a834c3c7081d419e1e7840ea0cb17f467546ed8b2a121c3769005209f14f42f95039853e1a7c81bc2bf206719b43a95031834637aa64bc297192d40b68378244a05711742f550259da236940d68eb6a03b343c8a15013835206947a550118a66132a804c2070d7d3c1e099813520c93b9622e81289d0f119c1f84e7b807e424a73ac20b21e5399e0b981989cb70f44180858481c304e407046e1826602a408486e09ca701ac28b81630d7e08843024e498c7a1b7a721c3c71c0716942c24de38bfe40b26c7c03b00c5344e2b085631a25362e231849e9b130f3c2094d798a4a11bc6bc85690ac2146484e85f29af311bc29287511af136162c785a89abf12b46af4c71898a130c0258c709aff14bc0388d7d8c1618dc1c54d7b8b4a10226bcc46f087935de3608ff89aeb14dc25385189ae70a5c29a808303fd35c6186831b004535be14f82c09adb01140424d278b16349a6b5cdd11ed60ce47b64d698bfa084a271c4ad09c5359e2cd8d658bfa16fa6b1c46b091535862c3841d0e7d357e28084c282f30a940bc4d5d83b6399a6adc42919d5356665784889aaf109c6754d53a00a17d22b7c56f0cba0f7a6a5c6630919352623483a09a833a6c742810b1c5134f683791429a77091469cc6650e66416269ac53303fd10ae21583f09a6708bc1224d318b42103a691c181045e348c1214c6788be319a697ce9502163882694c587054a1ad2640cc810ba9349e814853a9a4b1ca4837853a9a4719943998d1a9a43164c68ec5871a39347e8a58d1a9a3b455c68dc4f90b5529ae2c384190c1e181c32e8a6a9a330da421e4d17877a0f8268ac59d081d344e1f08d11848a343e33286d69a1b182c30b854a9a1714a40de82910a36342631e869a8e2f1c5c3054d07895a1612680c92d0a3533fe30586170a9d336e2e7860c82f3173c0bc4cd599aa336a67cc59319f133f6772810d1cf5335666a8e9d021a394a67dd04f0e99336e66d8f0699bb199466e4cf984ae416467bc61b0e6533d6118903c99e30f3c22a46c98b2608dc12286c904ad33b62c982370536419230cc61907c133ae2ce85c099d3043c0848e4899cf185c3054a8f951e181a672cc6b07bd338e2e6860c99c317a41744cdf9cea) (ReplayFast.packedGroup 6 0xc3e18783f6a57315b421f515d8b1e457295bc42118990f461e884b3238143ae2c090eaa5131b6465e4d53a5121a02388cd530e214ad6061903ca56703ac09152b188463132281c50304254abe2c48d58a55b158421f51918c0e40f436891908b8710a42e150c18c1a1aa486052ab8b161ae42b1903ca553165435c4a6d8b9a172c53652a7a5420b02055c0ab0aa54a960c68f84a547025c09452a19942091294fc4a70b3214dc94ec18d09b1392672485189ab709e46ad529b82460494020c04101b1401e82c90070be9347e2c88d1f19994a6627c822521f14a5e27c89b286070f4418151098b0e44226b4c5051ad14a56110854ca5270c14849529187a21612947c53924554a3636c80eb24e94a2e111871699ff088c67f52898db210fa943c019003a0362831c309082e418c86d52858b9a172c5fa5283808a049a940cd71098549fe111854ca4fb0c6c263527b8a72165c2f952798b92172c62052778c1a1d2c2fc51818b961832569c539044648aa566c4ad21d517b6117903c861717b41854a1f895a131a369ca1f09910e161ef83850c6e1b4a563c5cb2389294e529852f0a4e298a529cbed0a52294a50fc5e524a1286e50d8ac7143d2b065608acd15a60da48c05275877a402a939c5390a9549c600c802106491bc6237858f0de24162910c5cb244124ae49586650486159c2b1873ea4df49bc293852914ad49be5fd852f14e132e665c85aaa4db17342e58c0ca4d7165c2fa4a0b89f213ac5054bdb983210745ed50998a4a4262934c22103bd2cfe59f84171631499e117859304a94996193840a973f2e7c5d952638b222ba2930c21f057d2e7e20e8b9ea4bf2ca420d8b16a4bb233445084171175226e44d8419083a226244dc89b083622d25a1c58f0b2616445a1525b8b0e183292cc4a70a6e146a56dc5cd0b962b6a324c5390c91495e27b84f9133d49562c390b6958f14bc5635253896205ea81ec58b207949460918091024d493e2e685cb185549362e685cb166924ae399892aa4970df41d152498e721b648055247863a491617d8376a487163c69d52418a72423a91fc3691ae948f691e85270a52297a91eca7f0a5e301a90dc525243548ee27b85aea473158422146498c92361291bc5250a5a29b253ec52514f948d627f85c294b7149452d52338a5a28b2918c15105c948be81b85f4a45b0604121522b996e2b8a914c467241f0f1c90751998a624662913d1a9053e40da496c92d199945ee81381888cef45ec33b52258a7214642af85f4a447033488c52218b921734616521f8302477a8e2c593238947ce2e691f2a43b183435482c294fb14b453e521b8a5a29fa90cc52d1079485e17d837a94b714ac2968a5aa3430f1c8d052158b1e164c5a25213841641ea89cd1390aba159c69d5211828e1222327c58b0c9e195482585d50ace09128d0c4232341483e21183f0a41b172c30351398b0e44e2905c5870e7d48267b881a91be91e662c38798a2cf051c8b346ff882a1bfa903c0c31a6544e68e286070ac644e2902c58f0b22300a901c1471add480622c83c90096011c1fb51db8b16476a8ffc29f202d47f6294860ca3f7162c30651dd8c2a16aa84ed1dd213a47d283cc46920f129ae0668a6aa3df19948f751f98e9647d28fbc591238947d629f85950be547ce1de8ce4a3e3412c8f7c563048547b60a3918c9a2334441f2462f8c5e1c9a575c4cb098a0c8457551eb8b92163c8e251e9879e35ea8f3c5a51a0d33962c48ce49b3336647ff51e5a322091a8f1c14710a1478620c91c4a3bf08bc1214fdf9fbe17528eec4a70a7e146250dc5290a4e286a1c4c0710711476e63685d4a3b301c430786530711475e20c91d5819a464a8e6c22f2399474e0a386caa3a310648c9cd132325463614f918ca39f15b41f15071a0e216a28e6c17d04853a4e7498ea9021638ea8e5c0eb1405472634486650cba17542b283e2a38f44341f151c58b161cfa635cc6b07c936661178d98a38712b48e0c5a10b0946fe83885aea37b158482f51bb828e202a39dc6990b1e1cea8dcc293192146de05880d48e131c2424e51b5853e454a8d9d0930995347e68f8706a36313ec2a551af827e0b028d6c5fb0bd518263049058a35718c438851a98b2e0a7c2fa51a786020df28d2c5a10811468e2e584a70b221c7c8c451a18b3a10228cfc5cf19eb162c67a5107a28641c45714c4f989e155c2ac851f1c92110a627c739189e1b648835181959a4604569513f89d6413c89f874c97c3106420d8be0a33b15fc2b98408a33713dc2d45199862e357a8cbc305098546560be84c8a3274164888c72920de1b3c88851918ada0f828c7cd990b5d46363428d32a317172489a51898e5216aa8c0d18115ad428630686070e52412c85085aaa23b44741f0462b89fe18aa8c3cc6b07c5461638287130a95460e2dd8db8a09f165482751819aea2b3a8bfc59d085210225e3c53d178d45f629e8c1aa2f7412c1245179819a203a70ac3d30b091ace3598e14a0a70ef439b905307bd45de0668974a2eb02dc2095173819a1ff28b8c57f01ce03028b7c0e707a603028b6cd3322d332841615167858619bc2d551658452080a82dc74920b614ea8b1c537183945763a390588a43129c29f8520a2b30c5c26451578cba1494307515393ae3ffa8a3c321228b061c2644edf9daa))))) (q (q (q (ReplayFast.packedGroup 6 0xf1c62683f1009240d29c1cc6708be107c9c0c04907e14dfe152823705154dd62c98d1aa10f16242c5884c9c83421c9ba8e40a6fb14c4265537b816202d4229522588ce0fda843c10f1c8138fe08781091c7d1d3e2e585250e9e18f428c92250aae421a3a7c74f0c1615542fa5379a6f23d747cf81a31eed4de69bc81b1034e3d8a9bccf4b03563cf2956c46f200a1b6495685f2989f172c627503388ca0fe2784d0331add126624c809f093939562c4860c9c8b391408681091ca93916722810f1e113a2e7458e2e9d033a0471153779c6a3a3c0858ea49d2f3a240858e9e9d173a840858e8a9d033a040858e969c8339440848e40a6eb04347825341a682154a9b6c52d18e93d3e015936c9e8f00ac02e4e638a66378a6e2c06d1cc637146e3833d1e9d37160ea8dc5067a3d1a9b9c01d03994dc614a81248cfb19f4113536fa5de03529b6c1af00b54dae013805ca6d301c441f5367882a482a9b2c23705194aae2e492aaa6c701a410281d320f54d8604d84a2a6bf14cc261535d8bf6128a8a7c4ad229d05c60b88198a6b700ec06c46bf801a004c35f5037998a089481b5359912a233c0a3880e86030c0422a9245098d44ae1d8848684b30144029825883ef0964895805103ed45962fd91648b8716742e143018afe11541808376a257095412c813922554d5e41c8419106934a629e84eb1a510b86646829905c10d261a485a8a6ab0f4c207518b8b0e462a1dac539076a0b9410c922aa6a708dc089829b0c9644841465185a30a1462025c04b262d4d462fd84310b79415682a843e99f7135c2688fc493e3149429589f08e4b165c67d869e85a305cc0ce42c7814e04ac07b40ad85a20b1c2f5402f805e1c94056534ba6961aa287ac45921e935de2958d76a48708c4921534fa0ba450a9a6c29b268d4d2e31f9346a69303346995207a40e0fd29a3c23105194d1611b8254a68703ac3525341865216aa99fc5810ae609c299ecdd109ae37ca30cc6190b510b8610c82e0a67714cc7f684c8a67313e4110852d24554ca613a8583081d45962ce9164a5db020c97647b38bfe1eca8a3c535228d312e2988c4aa647115c99152a18a664ca28aac5c92635321622c8c849e0f161c8aa439f82563c1a1cec39f0bca0e728b4d169228531ae2c48c6aa2cb109c2de504d819a450a192c0490649385e83a8e09a09a450a4ebc9d70b552f869508e0e97b32f845ec841d18293616292852b18091d1e3a38d8480f301e48b24b19868e382458c8e16a66f039c818533581ce103a999c0e704e129ce5328a72a663160c62d532f895e0c4c261532d899613142578324859f0b3c008471d852a055438e532b88d6127259fc29d10b52c5658a8b3ea65312c40c284c4a64f04a409280b119614c9611e8104a1ab43545e852918b4a4a420efc1bd03bd4c8e23f8a02a16f267c20e89a685e713f485b4035887600d417953218462429298dc5cf0b962e6a7c6cacb0a762dd27c5c5cd0b9e2e2a7a9c31307960fda7a4c56320bd3d160dd86f29cdb178c0944d5d9f1635747a24e698ba24c6a731ce631f1a39b40eb8f529cc7398c0e981db1cd1398e73181d51e91288e14f829d1445429614e828c86df10ec00890a506dd4c7e141826ca63b0a6c549531b94ca380e1e78e02a6331cac2f543b585321ad201ac1cb006a07541da4735803a1cd2395c72b02494c5e17d802296bb2d745b0841b16f12d7620c8b5ca25f161c897437b86f612bc17d84c8a62b106443b50a58396429292fcc9b00212c5692f841d16291a163428242886f18fc38f843705192b562c58ad4a627165c62850d5973a0a6c5a34e0f853a0b0258cc3371c1d2c5e22e83d701f60ddc22a40a98152435258acb15162e106458c53118b464c365328584a5ef4bdc98652fd853a2bca8a0c52f03c9274e4e089d3053627824e1c18120b526c64e191411361404e97e8dc920263cf20dbc181036d2d7620e8b5ca617060429d4e1584ba103a539c5a51c292916524841914891cfe2c38b430e7d299611d9310949f293c539841714c9100e20183fd0b09468e2c391a2a5fb4c2c97e5311847a008a4e1c29f054a270a803c58f200d394e10a8e52a1b3163c86c434180a60d02987c28301114c365ab82a5161d444e8898b8ea61706bc0d18dd0a61337e47cf81a91eed4c1e6b893018b4a0f4c11e858497d7119c1e6802301a20fca5edcbeb26022f6a982c0831a911f162c587c4967f2cfc597530388322bda5cfcb9f17462ee420b8bc4973f2e7c20d841917412fae5f58c21082e30e2980c41b08322f8a97ad1a925ea17d297fc29b11054bf67b190131bc1001e02a8006a5f7012406c52f9969a0a9458352f7853e4bd614e8b00a5e72efc2378bc4a5e3118c8d652ef816602d42c252e1a5c23d8c0d68de0a5db11a425052eb846208bc57d52e99a4a2b8a973c5850172103a972c29d1989418e2379062a5c714ac63a52638b562b8c93152e1835606d46e852df844a1c5a96ec539208d4b6e41a841b10614b6645c841b113d4b5e2d084dea5ab14e442052d381d2103a968c46b19854b3e2d184dea59b17242e58c1ea5970a7c15f52c984f216fa963d0330be94b1614f908719894b0e23383f2a5830f1c95f51f98c1a47e295fc22f238a4af620a92b507e54aee18a8a54a493172c92450f18b421614259c4b321e1) (ReplayFast.packedGroup 6 0x3470d802d0002388c10b800d1c3649846ca804f1b26000c01591251c42092c52c40018012001c0068e1b24c236540278c7b18fa002c713800f0576000430f86250c4e02ec308867f1c3e089c09681490a5a19e40338c80800300249308d9500b6021c000801281770b2c714400f8012001c0068e1b001e00b40094087801a386c016c12d0299004e0058e27001a386c93083411b29003e0068e1b24c2365404390d30c81002e0048007001a386c9308d95013a387c096813b0c81002693080131b29001e729800724c2365400481af035202ec71081691c4500269308d95009e003470d8e2b02720024879913321c2002c711824f0266003c070400b800e49846ca800b00564c0a005c00d1c3638ac09c92611b2a013c6c98009800e38ac0068e1b00d200040058e25001238840b580bb005a187c85e813314b2388a099c24f031d02ee9308d9503520664711402da4c2016c6ca4009800e003470d8e2b24c236540d780091c46093c3c94009a792001e7158e53005a019c70e80090496003470d92611b2a001c6598e1f057a4f0c65f402d8496003470d813924c23654027867921e6195c870800d1c3604e40038e331966028470f8e270b5a0af405d40138352394a006d3c51c5e389c0998e23040e49846ca81a9005a187c85790bd001a04d40c8801306590036016861f1c4e04cc711820724c2365419e8e35026a10040068e36805b001c07492611b2a389c0998e230352001c63f85a5049a38dc20284011c6a0cf47a3805f1c4200b410a9027195638b2126c20724c236540d483ad049a04c40a6424d826a0932099c007277e03a2006c3ad215e49846ca804f0662003465981330cf1085600380e904ba38a209ac4d71c7500fe01f8352826704c470f40bb82924f0c70e4007803e38bc0998e1d000e0eb41d38e371c6238cc2268375076e1392003c0bb1c3638cc04f8e1f025a026c6ca81351c6e04cc70e8e2f0176386c10a80a30c8e001c03583391c6238b42269018842f01a48638e248277092c10b41358176386c09d82150146191c00e80690269093635d86bf066104ce1268e2b278a389c0998e230176386c9308cb31b2a387c37e86b0849b4f1471381331c4602ec70d8e33013632cc6ca86431c3d085e1268e288267085c7178e3b075e02ec70d80670266028c10a9124849b0b2415b4217803a4f1a0cac43506f902ee05d8e2b01ce0ae20a6ccb31c3d04d60e78e24817738ec05b8e1d026a0534711805300ce085463d8c7d01764f2c8a490f3213e43bc71784d705da0cbc1988e2d0666004c17b82f5032a09441268ca51c52180c6ca8727067a0cfc2d48e351c7216ec46940bb8b4202ec05c8c7f1a0d05369df814c842b085400e8199042a38ec10b93ce842b388c10a8e3aa7a305dc0e753cf84be38aa9e6c45f07ed4f2e1d78e2ea79305c40348e24a78f092c0cc4e53a78a389a1d5c3ab1ca54f160508e32a787041c07e53c1825e082433c4cab85fe32aa9dfc2631c514c0e52c8e2084bf097c7145245871a4912930c09b1c650bb626b82ed075e0cc292ecc49268d3f8e28085332125384e9308ca1245935067f183391c25290644d925c9473107445a4a319006201c20c880c944b39046a04a239446289451882a51481288e5118a2f053628e297fcb3f25fe225259fcb3f10dd435697b90d49b9f4bdc9df829d1b9e0a7c98153bfa5f2106458582a516a14ef620c8aaf083203344a353bb977225340668ab4a6af4d5c41f53b9a02a22f29dbc8350fea033441653b581ae0132777ceef070238ca9d9c04901b54c26409881f019a1fca7bbd3091eba3ddc0d28df8a6134c240d681a71b914c2679e81b31ba140969709308967f2cfc42e5015a2f2216279dc1a7035a37326e7c29d053e2bea6e3c8231032051c3f941aba04a06ac6d681a91d7d370e05e80fc835740540d58da28b7316e46e78f3b1b8616e46e78f3b1b8d4bf614f92fca7632cc45c0829b17754ebe2ce84230b79373e2dc81b10366069c6e74dc38356370a8e7c0cd239e40f28dfc29d237d4eb60a39074a3830f1c8e053ab82fa3f7a9d4c45d19e14dde066903c99a333449bb4f099e12330a9d3c319220939261b485271c9210f280ac1ad036a3ada780c1d703aa3aba74ac535202932ee2968cba9cff01c41c54be184622f82697cd2f1cfd39367268f01021a3a5279dc1ad036a06cc79d4e8b8b9e051c90e4e4f821a393a723ce471d154e9622b8454a7470f1c20f840e95d714c457553398a724ce29d0c53109853fb6232831d1fda312a9cfc5cb0a4e18321eac01f07aa03f439651458a660c8c8a2539d89620614625539b8b96149490552c7853a4b1c7075399853a4d2c707539781320ba29cac8432727218c06687f8a723164c66e91dea71f055424e49d78b26275a9c6c41911914e0611881bd052142262cb85c9054a422294ec599253932e6253853709d632e29a2d151036d46fe2e790168e070a5c3814f678186450c20a91be9eab4e046264f418b9a181a6edc5330989372e232831d07e129ce539802299ef0a942c984f31b9633dc5714dcb831a4d122dcc5b91bb6372a2dcc5b9035206947aa45b99e8206bc7b3423384660912166c5b9059936c6099812b1b614e2e10286349e9f17942f381248cfb3d3c0d7867ca713174422c85eaa70f497c17d8010a70b)) (q (ReplayFast.packedGroup 6 0x26224e0c9c1161b149442a49c185260a5c1ff90e30bc627045788af7122a051c8eb8b0119162bcc20b9045135d2706149829707fe438c5868b31162224a4066814722d208944e04b0d852646d42928b0ca36b0a5c1ff90e3053a08c41e785e92392472c0a380cd27320b0407586a90d4e114c31f900508d62cb48da828aa397149449251c9853a08c41228be10d02051c8029121051a0a2c075845308d624948dac50d0bf1438e2f490d90a4a2cf286cc47f1c352e6e42a8c3713122e6c5a28c1f045e051c066829b254d394638d840c981311ac8e54bfd85260a0a5b9c59d270a103a28dcac912ca2dcc5d68bfd21c630221ffc5e9052e146c18e831307fe31a41bb833087ff14ac28d831d0bd20a5c8dd8313079e177420a8e5107fe43642c28dc306ee33c286cc46b063a12b445688b1115e22ac29f90d89d3b44540fc4e518bd20a5c85883cf082617a450180eb05260a5c20f81570a360fbc20a831d237614ac2d282b3110e21844588801115e21d445491b51d3a043c9a9451b879e0a5c2f48c8507ee146c2b983ff2391146e2f493a7052e46ec1e783f7190a107c858851b1ca23c8e14b85dd228a4dba728c4ad0a0d146e14b829302ae0f3c2f485dd0bc6179c26584c303ea07bc0f585150ae612b41418d8f197e0acc87e90251b8e3c9c7288f231e5236e47928f2100660ce428d51c9a28a4dec06a4e1b879e386c50151bb879e456e2ce920f2562108c1919035081d44ce9a78d9ca24b042470750f3853a4572877d3591d35438e0a38be0a163100438d8a029c0f17a414b937b1c0d1c26991847f0e11310e0758c428ccf4d9414581fd0cce42c286ecd3b1549434e07e8454a17702f4081434989ee0d22857c52d24fd0bce23382f287ab0dcc1ea506b852a48c20efc52903bd01e614a8078998f06a46634e378bfe38da187c465061d00d685d803480bf009c02f42c782120b1a62cc42118b1282622c8a089fcf0f1c9c144378b9e10da701c5c923b515be2c4856e9257162c4954cff8a5a33fa395c58923910eae2ee872a80a7014c1d544798ba2380a052c47901493f762c3858b15b93836023906a9c0f035406b8049190935067068d41067a0cd47034e0d9fce3f741a18e0ca13f118429883b3062e0e6a828d1bb11212e960a390ca8def2e9437b5045844a432a649cc932421407e22c93a6895712ac18550178a7a34327dac19b199612c42624fa188ce4412388c53d0e213e262cd84e314b242527a3c52b0a953d0e0cb817a9e7714149a84c958bfe118c14a8c94996f32dc2d54e7988c64142736c3bd1a2e10fc729c0c3256538ee2568c4a8c2b185468d4e39860a357a71bc463271d38d62cd8e3389fe16f2718c545057d38be29686069c5b03ac9914e2b8cde383a714c4ff1ac9389e296926892b3238c27789589c4b03340884e23985e03bc4c54c419f2639e40ea8fa0987714e429e8c3a987f30fc29b8c409c4314e429e88d09c3f116c298837306220e8a70ecbbb019a253a0f2c071201e0792388c7110a95181603486049c371c6c2054ddd8e6a42ca6cac40f015e4b4a692c4ef253d342602483ef20760362683c231048d32fe87282709967108c8364ca78a5632ba640c589151d31fe2c98c7d8b0e456a055c147015531ee2e782370e3d31462e492c48e2b1c54348929c9807162c2e4860d0d6e47ac35484850581016e37990a500b6329a30ec58f046214ec59f86850d02121430e4bf9846217242f492bc974b19b470746e18e4a1d2c3a9906f0c7e19b43709142972f165c14f822f0b16172430685d50d7240f434786a90cd211bc62886e19c1e1b848524b3f9a4a29e237ec41d14f11b061aa83ba8d7f451c73446b1862e4df232bd0730e96191e31f86db25720a32321c06d03aa3572320c01d00422bac93846259012184645b80cd10a50e761d2845b06fa0e722d6c5e90bc6411228dc05f0c3e42f42e3851b16ce0a7c5a4451b85360a945d244e5809e438a1d3c1bd02690e1e28d8d0905150d4e26184af24950cc606e8cf0865f2e5c83a42f385e6108c46d42f391b2119417988b108b20da446342f3865e0bcc21088a285e7116491082f30a4a0fac20a83308683105492a433188ca11645fc85870bca0cc430787990cc2158422180ef16e90cc627484f1098612b460142f388b2488420a82f30662231a179c52708be161c1798a0e86631164910841509ee149c2c38331070e0d042b087988683149c657810b24910cc629385870d810cbe22c922113120cbc210895c865f108c4c5858708ca259c293841505e623c2196d2f7168d0c7e01e806285ef173c90542f58a56462a15bc58b202d097e12f8f891ec2069470c425f9e7637740d98f4284a34cdc38c424f863e4372126c4ad0a0249f210bcfb51f220a1c78c42158b1e231a107c01f003603520eed38d116d06461d9901e831f22944548419115d05361e38dca8293033480e83e4827714bc8ec413983ba0abc12141358a4a4962099c53709da152a070c533099102ee82e869e810f40a490f405b841e03da016c1bd26fd004e2f085df073602541d1400f8a6a4c12006c5810ae609b2005c391242d002659f92ff053e0a944384007852a0b92001c5e11cd9000600093c51c4e082c71d4001800238bc1d78e3a8003001c0008e230006097c9308d9514b238840d78e528007) (ReplayFast.packedGroup 6 0x4c8487f85f71c1e1ae493b80c702560b1c10d859500b643443c285410c69122649c909d126d0ffe8aa80cd1caa40f4377874b0ac608c42f99113028e122a1c7d155071e2e0411893b920790e3e2c5915504a22624496898484a3162c066860f207a19742b6823107c22d9c20b8b92831f45540c5818f04a227ac4788a0f13fe105c0a38d5884a3094484e89fb139e07d4476425193f2273447581f5819a33d20c7c855135242744d6418b8b12162c4d140c18bc6322a05dc9db13c247d44ee404d8bc60134645848908fe11ac14b83ff0a560a4c06080bb031e245c2748699031607d45d38b6912be051c3a3418b9752062c5b641f589d21a648eb890881770304026848908fe11ac14b80bb07fe14ac1e78293254209440fa43578a4a2fb21aac581047a4a020fac18f1212146c90290590e62198c0fa888684a317742f38d5f23ce08f46b841f5831648445b6418b959243cc39d40c1852e17a41ea804d017616941ff83cf052617742f3919903ea0c5c63884c90b0203041d2808104a242c40c540c1862e0f541e7835501820d5c6788251071e4ed2638c29701760f540c384bb1cd107d61498297017601348cc85e907aa0f3c2ee85e703ea0304678838d0996130c0c38c7121620942638c5810b4a062e141818a8183169406041f5809a17a42ee85e30bce0c5c35881f5074924be14e903681831c6c6e18283197d013606080bb0b4a0f3c14b804d0e36103a026c0c1091211fc235829701760ffc29583cf052617a42f18cf1009a24bc6758b078b4a17741bb8e151cb501362f4829707fe035c05d80c10bce0f541288187064202045d5804c925f055c06b82831482242478b8f2d02123b72484c92f128224244b38b0712c909461288e68960f08c45834bff811e0e3c6398d4097e317a42f38bef811e32945d5c09b07492c1e2c790f31a762da4066892e95932a648798aca8183122423f83ff018210ca48bc9650a372fbc56480cd0a351d1e5e3873b97fe259c8eb8bf08d332aa454c8acb15920a743a3418ba3ce32fa060c5e9052e122423f83ff0a560f3c14985e70182008400f801b095e0f548698c71262e16ec36084c903de207444382251f35030614b83ff01ae12242f490b1082a02ec2d2852b079e0a4c2ee85e30bce1a645328e690e32479c65f80c10b7603ac226873b02fa07d425e83a30a4a21545d58b710316301a39dc5e709960c1414b852510aa202c45c814910fd1a662f48297216202ec2d283cf0bba179c00b818721a6453c34c8581197e0ddc2dd832126f91a66149848908fe0a5c20a80bb0a561afc40e88a91002221c32cc2251749122605d83cf0bd20a5c501871b18b9094e39d9320817702ec20a83ff052e0a4c1298917160e122414d829d12524ec40669193065a109c06b815726b209e474d448985260a5c29583ff0176094c5838917056617a485884150bc6122409f8e0909064c8c387847f084e127c075827d01ae4d1c77e8ed50d324ee40968659229639bc53c8e1b071e2c8a704c48905260a5c9ac8489160e245c149829707fe02ec12983cf086a17a470481471c564d1c075845308d61b843fc4e2b852e245c3fc8e1b8c7e1aa433487531c6246a2704c231086a219c370846b0262280c075934d0d3219a4825868b0ea6091498991a9014b0ec4052448985260a5c1ff80bb04a62c1c1188917082a0f3c21a85e905821aa4356906f0c7e198c122934701d64c8c229846b0912382406689810dc22482704cc190dc22ca2583cb0710852f1e7158a78960f0a4c14b83ff0176094c20a8bc7160e21625e3c0bb178e109c42b4bc7852e0a4c0ab8851052e1fdc05d8917028e0a4c14b83ff04a60a6c15982791e49245e1498917108d2c1e2cb82a50bd2457482c846b0e52280c31f9342922f0a4c14b83ff0176094c20a83cf0bd2245c1498b0710b92c3e27f92c8960f0a4c14b83ff0176094c5878bc7084e2f4497b8b06978f17a45878a0301d60a5c1ff82930176094c1598bc71776253c8bc93591a7338247124bc7852e0a4c5e34c43819a22225e3c0d704f22e6c76f4b0f852e0ffc06b82930176094c159847f04f22c3c1528ed5173745cc4444b0f82ae2eec8bc90ee960f0a4c1ff829727762c3c11885e9140603ac89d9364922f2e6c48b91d5160d2e6e2c990591a721ca43938e1d0c7e401415286a518861a7a129c5e92162094c438485b8b763a9a129c25310b621125c7c93d1702475c5ce485b910607ac42d887b23da1fea129c2b3082a109c13e825315022bdc58089c183d6464a129c84501ae08bc0f58e7d1daa094c14f90dd173907ae3fd80cd10ed02ee1ff82970526270405d81eb0bd243645c781218a4a04825c7c7250a4a2e6c42a91ed12711c962928b8e83d714945aa40bb93820a4c2f4829707fe14ac871916903d60a945d38aa91282386c066846b0176450a0f5c9c10526438c8b482a5046e0f3c0f5857320621c9420441eb87fe0a4c2f482970566438c4e09169054a178c86c91b50bce3ecc645831704f613240f58fb71f1e14345e34fb387fe0a4c2f482970566438c4e09169054a436411b83cf1f661674204840f0e4b11ac06f8724a36b0a4c2f185a1233238cc7d9c27b173e3eca8b4c525179d438e14b83ff0bd2270458684351c3611ac370847f0a4a2e6a370c29b046e1b8466150458a4a))) (q (q (ReplayFast.packedGroup 6 0x2ca467b89f68223044457389811726306497585cf26ed04460fa8ad50222173c5c78aa4822304444a78ab714d62eea088c111122647844b84111828e1cfc3658419276103761498297009a044406e848a8aab06c42d5448b89164ee4338448b954a2b5c2e7848a81bb04442f483cf01ba114c235805b05260a5c02685550d3210549ac88cf0b0e4c6c6ac469998d2030c42c8671a33e220a327c5cf05361b2a2aac46b131630e45778bd1173a051c2c582310b9e3564128c415256a31a2088c0dd00b60a4c02681110c9e224c12883cf11022fe442b42518b9217a41e7845308d6016c1498297009a094414e86710aaa162c82f8ae519262442338c5c9119a183437792111019193e2e485e9079e114c02d8293052e013456a86072096193c2f9c5f316ad193e14b804d00b611ac32785c9101a2b540a390608c9f2b542e486072096305c5728b91209a25fa196d04b0be504462e485e9079e0374229846b009a161c196860d169e0a4c088864f065a1064444464f82220a4c438804d0c9e030c63484152211193e0888293108e08c42e4804d20790cb6149888d022304442f483cf01ba114c235804d108a0a7435b41118bd20f3c06e845308d6013435b918b053a044427c89ca82230f3c2f480dd08a6013423585870b92183439486b70b1e1bf48f0829d02224e9c43b4111853a21ca06ec32d01ba01342e4858f26ce044231acd9d0ce24c82196c8830b9e03742c38297065a11ac149804d022210549ac8d59119d044614b871b20cd037614b832d01ba11ac075805b05260134088898b18722bbc5e88b9d028e162c2e78d590c1e10543228c691c4a3082088c297065a037423580eb00b60a4c02681108ab70a742e487390d7244842b190a48223172431a8c69082a0944088855b156904460888ae5122248440a386f682230a742e4858b022109465c88b5712762a8c0a382508c6b172456a860d0c0e1ce4307874b20964484322863517222d5c49d8aa324462dfa31ac5f3053a3d2485245f3a776450c55a41f593162bbc5ce8c210b9e07d22adc58b0b921ce489088932642220228dc9112212244a244c5f10d850cb61e7829721090b1e1638b01065a4d1a163c2c70d4a4d345e842c7973a2d5c901893a843744248e28b02831f0a6c9b241118dce4d1a02dc29700b616741e7932308fe109c728405b8bd20a5c0c791bb009a0a4c02d8111152a24145528a9b153e172472a81470d520b0c112899c82230a4c14b804d031e016c2f491bb0ff6086c5c0858b052e17a48dd804d0b92183c33185d50caa19b41498b4d16f2051c1e78d6f15ee035c0ab81eb1d36044424480eb082a2c1c678421b8bc617a48dd805b0ff6162c28d8b4b16b22d442e485d50c16086c33286171692140c10982c709d2150629e8f468a37178c2f4805b0ff6162c1e7851b0c1e19748e7854116da0c246458b608a83162c2ea866d028e41f440b451b819a193c2e48567172609140a391190d1203ac3318d6308a5016e2f185e90bce016a244d211181244621eacba906122e8202dd1bb00b61fdc2e783d50912146c72a86a90a822b2c55f821b15cd15068f18e0e8a37173c56b8acf053a051c70786cb0d521a9c2aa855b0c7e401482f8c0921491226281848915a22b5c49789a28913173c2c48e550d521d2c2448ae125ca2b9a244c1471d16383c11289ac87ab2aa45578aab0436322c553421b9caa1bbc2c48309082e31ac246810f1af9016e8dd805a83e724fc20b894680b710d4118858b0b9e016c9bb83d480b7200c118858b0b9e349c39c85d5207a146c80291210cda031c31291790b2a1ff414e86b90bea17dc70781310a7e016a0c7c59d009a0a5c14985e30bce063c9d785bd22ca10548aa81f304361224245851b9a4e05f48a7448b9caa1aa43fb885110b20e3c4234489909a162c1eaccf50baa19b440193b9111222d41c7c1471c1d086e43b88450b1207ac8c841f3852e178c0c793af009a03042ce85bd0bd242c420a91651b1211ac0f98cf106ca086a128c58b1ab1086e8aa821b071e216412888bc871f0e3c45b88c91caa2d3a1c7d04f213a1d2c72a88b883e7063c8b2859d0bd20a5c2f185bd21620a4c02680c11b1211ac8aa93af079e17740758dc30b0a2fc41c7806d03e60f54423888922161ff21eac3d51b8e205c415939910250f560ab80d707aa0e849ac82251c423b4a1ead08722aa4ee431291f922c10e867538d9f036a3a621c7c44d052e17a42f384a1074212f40508e9c831f0a4c14b804d0b3a0f3c2f485dd0bce063c21190b1084e16ec06b84ff1b120f541c7844d1b86161425c807d07450e3e235804d052e17a4678838f06ca086a1eac29707aa0f3c2ee86bf07ff160465f438f85260a5c0ab82b3001201f466a421b9012202c84e880e831f13fc2f185e921b203042ce83cf086a2dcc204840f08d61c6c678836522aa063c10d838f177609444a7438f8b16455439c85d5200a199482782c796a62ed4826894884372adc558909d10a9063e8aa8365031e086c42a838f213a2afc4898ad7058e2b9a1c7cabd15c22b4448782c7882e051c957421b86ca1c6c1c7821b058e2df484e8b7a858f0d94163858b0dc20a749548ceb17ae2cac13080d702ae2ffc66a42c792da42744b5421ba2aa0ffc244829d0462162c39c85d5224219b43328d272286) (ReplayFast.packedGroup 6 0x2adc17a84f7274e2a9a17ac2f5029a2aa21b3c051082a0d9c10d455b81de033469c440ba5424a021b3c04d052e0a4c235888b11121ff443883bd01de10fc36e904b209a211a163c0ef077a354c8a1423381de0ef482a936483eb03bc32b414f819a2dfa079ca81122a033457b40e3954a24f40668b8081472a4c49480cd1661016e5e08ab71776387407840518906013414b81d100b607d42e4840b1fce319c64780d50186028c05780b101e6334c77c80511e3e0b1c80c809b012a193c2358f1d1b6e392c787806b004e038c096863b21c2443c32d8077029e0e0c2ad85d5108a21e43328367046617ba079c40b18ce0a5c7f380d5015e016c079804d052617a42f9864f0ce11a661e38d308ce3319c7f380d5015e0f1c5b993a30b4a09f47e6464fa0360b1a2f9c5e90bc6128c04a8c671fce035405783c716e64e8c2d2827d19bd111645980cd109d102e14982b5009a0a5c205810101ae07d4079805b052617a42f184450946024467e8ef309160a746218846891707ac4224445809a0a5c08080d720360254668440b80b6086a0fac05b0bd2178c24c885901e6016c02682970bd2178c0e8810103ea128c44182310816231c0778445191e035c9dc8e8e888b488480c809b012a3c746db90cd19a2392c02480d5014602bc77c80e30c76443c35783832079102e441805b03ea013414b810101e63c3c07788c683eb013414b885901e6016c14985e903ea220a183d0c703f107d615a8495020222540fa80d727723bca0fac13f078e3f9c63380c3206a0c1c78d80ef03ea2dcc617430798ce030c14d8e1716720bde2d293a281e70a5c3fb805b009a0a5c14985e90bc603ca163c3c7081508e680a80f081e720143fd880f0ffa03cc11c82a7878e2dca11cd165053a08c42c5880301e208e409f8e0f0d4e401427f8cc5101108e614e849d08d608e435485f7044a1fca11cc803077a173431f86db0c1a0a2c21e851122c103ce3fe880d178e43cc06ec13f2655016e241804d052e109c212841f00b6037411c82a7058e163c82c8729100a200c3fd87570eaa1ffc245863f0d9e03c486d80cf04620a7459f8bc701e60c1c00a42c792ee09444b780f112750a9e2e48911120a163c9059059053a1ccc803866d0a8a17da11cc0dd00b6109c20f804d052e0744153884f108a215c14e80ef0cae11dc23a858f053a1d741639059200e1ca431f90a5051e08e4108850d0c090a9e1538251019a07ac12980ef11650a9e15388bb248621da153d193118a220468b823101de1b3489090a481bb107c21380dd10b222f4066919311b507d616086a90d5641bc8a58a1281bb0a5c4898427052e107c02680dd12e1044627b925481bb201406e89c11275037607880dd04a103c680e8d1681bb45e48c94015851a0a2c078815d0029016e20f8427009a0a5c149805b0ffa107c55b80dd23aa2eea06ec42717a1016e149829703a2211c44987fd0b922b542c7888b0ec2222443880ef077a03341f08a8f0d9a1b5c80286d9224219543328443087e11149a389551a0e11dc1538383006203e2026c2970526013402d80dd08fe07d410d84150bc617a408888950b922b54303904b221217ca10dc5e90bc612620fac0dd043610542f185e902224c8c0758297009a07d417b82c72772094c0f542f783ea086c20a804d05ed122e40787f704a61fea17bd139058f442442c41f5852e016c2f185e901ba0444991871b08fe0a4c02683cf03ea317406b82b304fa4bdc76a82519176203406688568437037414b93230e3611fc2084111883e1c2463340dd85260a5c02d804d079e17a406e858d0b4a0acc088821b05ee172424582510c9e0b1c33892bf122919c65fc9108858f17242c382b31ac20b1c9d392fc8c9f161c884841d0c9e0b1c14f829d1501193e9d3890684a30bdc1498297009a016c06e85a50222086c2c3858d04a2442454a8a83082a0a9435c8c6908d6381a128c5c9079e17a412892bf15e1122e17b8293052e013402d80dd0b4a044410d858d09160bdc1498297009a016c06e85a504361684338448b8bd217241e78251257e2bea17bc293052e013402d80dd0b4a044410d858d05ee2b9c1288b9285ef03742d28293052e17a41e7804d00b6044410d92ff091509462e7823104a20bda28dd31d1549122e2c382b30916244c1638ab68917146c5ac848b1621146e2c382b3058e24f4494848b8b9e4afa163d1d304fa351210dc21b131630e45778bd1173a2d1c0a3858b0c9d086e46692f70b920acc10d82c7112617248e986be858f24448e98ab4843709f46a1411181ba16942d0858d00b60a4c14b804d0916044456a851b04361b8434c82c68dc3253435fc93b172e249a163c5c9058e106439f42c79806250a10dc5c90bd2183439c86a92242086c34c86b908d6280c07582c7268e1cfc20c8b4c8d33172497b8dcf0e7d086e2e4860d0d52474c1c792f71b9e086a28dc5c915aa1a6428d91d325ee373c884451b9222146c20c890a8d332ad488484191555122e1498297009a016c06e858d0b421694088848b15ca19c65708a9f1a522a2a245c0dd0b4a0a4c02d8297009a16342d081110b924bac245893526ee2de2245c0dd0b4a4bac149805b052e01342c685a102221724245937712fe25ec4908cf711d1122e06e85a50526016c14b804d0b1a16840888c171826)) (q (ReplayFast.packedGroup 6 0xa6c20a8483029e18fc7fd9365014a242c48683bd0c1a0a242878854814b08dc2c9839f01de04249638f09014a33b2054c0c318ce0942051c0150176038c14d82370bc617a4028841504361afc0268297014603741228681200a1a348908ffb26ca43fc711859717c24bd466193130762084405440dd95de2b7448880ef0d4a1a7433486450ea60b1c06e8cc28147005405d80e3009a178c2f48051082a488435f82970b0e03cc08b80a301f204fc17a8ced08d6037c20840f98b260a6c11b8415093a11ac6ce874d0ea6452c345866d1e0e13ac07c414f8bd2178c354874b058203746ce40a38536244c56f80ef26ca19a431f85d50d52028a08bc5930536275c2d5813f0e521c9c24e863f200a11ac9b28d9d122603bc56f40f9846e1d2c3a6863f0d160954333825681e7164c14d82370d92091470286810cca41bc34691210e661aa49338f0709d6199a071c0150bc617a4028841504361afc05d80e3022e164c07980f9154a08bc70293a709ee2d9a07ccc67078e4994235829f20e638443a5906f09ee4e9c6998a9681e702ec00a85e30bd20a5c02884150d7e0a4c10d80e3022e01342f38ad501f2035c0794117973a2a8c8c68d33027e1a0424e900525a103e62c99221053e146c9d88b8b045e0ef46998e050d021a2427486030cba12948cb83e281e71afc071829304360acc13d8ed481c702ec02886bf002a013491082970186319c0718ad5053e165c07c80f30bea1ad43a587530c1a19b42a492ca81e70a7c079846b2072151c70840f3882a17a42f1849d01e604fc36540f99546053c49d40f3882a17a42f1849d027e00c62a189d6802b1afc10d80bb00a2013414b8293002a00c40618c6701e500c605d821b05260a5c02680510d7e00545408b010bc617a420a8b030b1e162c91085e7087a127409f82f9006219bc36585430be900c6026821b05260a5c02880bb0d7e005457c85e30bd2105458185e724422a04580843d065e11dc23a849d027e00c416186a90d5641bc8a5824915c605f4274919d098900c65408b010b162c0c91080310e6617542a48ae280632c0c5408b01052e245491086550cca045c12480310e522b8c0d889ae80631ee401882a103a203e4540858b0c250cbe17c908f093a04fc19786a90e520b0c2a38ae2865f162c83786db0c1a09142b6832e887b02ec10d8293052e013402886bf002a2a045808af90bd22c0c91085e708d60be4847850b0e5241bc886843c8a172c0c2c78d1b135d10f62358a810b161b6c306832f887a142c57f42f98e961d3483786cf229609141248ae30ada05f427484cb212a0c1457e83e309e22bdc9d38af28147152415f4015a442028c14e832f08d60be400a9133124e2cdc07786b72641005614e82f90906030c633801485f32a2448181f51521005600a80cd0d9a2cbc0848634802b08c456a829d123e1ddc3ba8927123a163c6ce83bd018e033c3a5874d0ea61a54837863f0db619b4121843d1c1e0be400a432f853a178c2f484152442127409f832f0186319c56a88430d9a249c337858f258e150c36546cd819a2c9c0779398865f0a745f08a8912062a4407790750b0e163c325832f200a44842fa8c630a1a2152051cb3912522a4c05180ef0462450c340912100120a32051c0c318ce028a2f9c23720de18fc1229365018603bc63385f28d7f086c1498cb48d73149472a46b78d3a19a43308753237a10fa357c2250bed19c62a48e108cdf0b043378ae28be730440668ade85eb0a745f082c10d521a9c326900520e60b1e56e907512210a9e2a48e0484370bd40288415009a0a5c2f485e305ee086c153849908d6203c46388bd058e2162153c2972771086e14b80bb05ea0a9c17b85f304a2086c235829d20e61d4c33685f71c22152435b421b80a2105410d45f385ea02ec14b804d00a20a9c20a85e90bc617cc23584988be70a742f9829d22861a0483790050d5217e42fb8545255517ce42b87f703ea213a17bcfe718ce035405782f6854f014420a82970bd20a9c02682970bc617a40288415093211ac17a85f310b24ee440788c7058e22f22f9c2970bc617a40288415093211ac8b282f50be602ea32dc4ff22c917ce27f829d0be6195c3f98813104a413482e904e8caf0a7411290370bee1894429864f9a7a1aa22f9c8b7206e207a17ac883108a162c17a916509d2172443f84958a72149468643678b0245c217acbfd00a2105414b85dd05ea3f9c63380d5266e195a17ac5e30bd20a5c02884150932013408080d709163a1476d82970ff6122c06b84951d36042c04a800081771774149836705ea17cc32785e30bd20a5c0268051082a0a9c63380c31fce02ec12286810cca448439986710d5e196c4a646af848a199439986890c8a1a0436c8ae3129e2f0483a80ef027e1274235843f0ac23812338cb5915c62d5a327c22d045e08c433840bb8be60bd41b382930bba193c05d822d045e19c67218af081770d9c63380c305ea02ec122465b977e2f44077934725ee195e98080d48c9f0d9c63380c305ea450c05dc681200a13a42f985dd0bd20a4c14b8051082a0d9c1538c8f18ce3f9c1e385e7274e4a842628313004607bc28a831f26020a0c8e09265033a11ac81280ba8be70d9c028841518ce3f9c38c80af206117be292903c85eb0a4c14b85e900a210541b382a7156a) (q (ReplayFast.packedGroup 6 0xb0c30486a90ac640b2089d1390a92051c6a585ae81c717a420e93a710e503160bb81f8814700c400a804d05260024422884f10a2211c07791190c8a1ab41c7885880b715245d24031852e1fda004c00900b6013414b80a30062111448640a380b600244264031802a016c42880310b4e0a4c7f28847018a2162004c5dd0bd20a4c14b804d002a169c06180090062016c1e383f71ea60c8c071815715162a2413e89031506051c07781011e09016e00480c3009a0a5c14985e90bba016c05183c707ee3d4c191885d01c72994721871902020d9a053c29101c6029c22040a38526016c051888881c714445db40a788de2eea051c293009a0a5c02d80cd128a0ef400a93bd006208c42e785e7014605f405384e90b5e1ca436790db060a0384256894b23462522053c4cb212a13141828949094a16442b740a385260a5c02d80cd002a4ef40188b3f129d016e05380cd002a17a4061805b256e00c4004858701c6336c39480a302422ca2051c5e700b600c42e7804d0bd2030c95b80e31a4e05f407b80a70b0e336c39480cd1d16028c0778c0b0b2215544fa40e3814e033400a82970bd2030c02d92b700620024071817d0a76199483787330d52044c090838f2771048600a89f701be304c08bc59109e616aa089c0cd165226dc07cc14720f9038e2f3805b01c603de280909481c7029c06680c300b617a495b80e30a4a27ec2798c1a81c717a495b80150a4a27ec29280e30d56452c2d585911835038e83e8525028e305206fc50101bd03767ad8f9d03463dca053c0c3002a0a5c2f480a7082a313406e8981083225c206ec0c30bd210546268031009a0a5c14e80dd0832187447380e308de25a2071c29d1b3a38443a9866d036217da06ec58f00620a7400a829700b608c40048587124223a406e8ae309d213cc06f897a81bb173c39487270c7e1834802828b0bea14344be40a7806208c42e78587002a013414b81d1014e03743c18981053a163c5e390f314f2401c23a8b3f04a604ac39487330c7e183421b866d0516058428485f7040a181206ec297009a005401880a700b60024062892901ba16bc82c84e90b22261406fc5dd0bce4a846af84ad260d037614b8031009a005405380c50e62198c2468297002a0a4c9ac40a784621dfc3c0897312f20a745e390f314f211cc12981450e521ccc05380f70c7e19b4868828b271617da065c4ad01c1031623790f2817713f447440a5a6960b02051c5cf1d16349c2ea87c5043205f432a81bb03f201b4089405b8186169c00a85e900b610546268a4080b70a5c05280a3006208c42e78009018601342f485dd100a1fe43ff805b100602ec31284ad0fe6400427e8729231e1b3c0be90db060a038205dc3bd09e2468c405405b878e0fdc7a990910646200453291e71012016c40540a58186002401885cf0146033402680a5028e0a4c00a829702ae169c2c385e90bba02ec06284ad05063cb421983c71ea647048a290bb1e0a03bc9888864818b030c3089091115632bc29388d08177352c83b40a58bd2177444c885f1ea642441e383f7112e0c8c53291e7113a016c44f40a3806200540268297117e201c0778253119d01462929254806301342f48031018601446268421014a0f1c05183f6814b173443c40a390e613dc92a852b063a21d2028c04d00a22a742e68297120a005454f8031052621c42c38e75052e0482028c2970062013402880cd1266173447084f924aa149449c405b8a4e47da028c29310e200c414b8931002a2de40a389c709f2431483e4031852e030c2f48415189a005401881eb153500c620c8935019a2a7a004c29700621fec2f48293052e00c4438824b01860054245887b189a051c20a800922a500c62c98587002a013414b82930b9e08dc0188051277a028c199920b20b24e6c29587290e4e1b3c346805b04b2031406680cb155a1eb455483bd21b6466463d82f109562ac2051c293052e00540188051277a013411b85930b0e41649cd87290e4e18fc367868d04b2016c06280cd01962abc55687ad154e03bc1de90db0d264d941488c7b05e211b423882a302ce34b202dc2970526252a028c015009a0a4c14b80310b9e164c06185e90176482c295805b078e028c028405b84962ecc5d88943014a016a05dc5e90526161c20a8c4d01761ca49ba89d4817718342928bb6814b4be423781f48147164c82c87290c7e092c051800926c9028e077888a80a3250c62f8940806308dc2c981d1053600c47ff915319f21ca439390c90c7e1a3431d8ffb04aa440c106816327360712018c29b046e173c2c980c30b0e005414b85e903a21054626803120de18fc3068ffb26ca01444eb82c119da1aac35381fd0d1618ec12a9103041a058c0e2850f0c060f7405181a723be2132051c04d014603bc4fa40a3852e239a028c29b006218fc9b285a7021228c2018c29b046e173c2c985870d1e1aa43948f0704aa095c15f85ab09d615243738666802b013414b805101761afc910801501c6028c0618c6715aa02a405284150536053c2f485e30c1a00c409f849d08d619c481c40318b260a6c01892c6814b030c63380a9014a40544b840a5a442030c6338ad5014a0a6c11b85f3019a1a3c35487291e0e27fa052c29b082a17a42f180a512262b7c56b80ef04664d94235863f093a1aa48d740a58b26) (ReplayFast.packedGroup 6 0xc407880ef028e002405d803381e200c402d8015052e0a4c2f485e301c600cc03b80c101e621dc2f18293052e005402d803101e217a4071803300ee0304079814701de4e6445e40f3828e156c066814702ae035c74d80cd028e205c43e8c8b10e6105c27a885b222d030607882970bd2016c07187f30ff6195c4074077809a0a5c40285e9052e038c02688b3006603c40268015052e016c0188293019a051c2f480e302ae035c74d80c100ee105c75285bb1d4e230427a882080ef03340a38b5f17c22f7a019c04d002a0a5c078803103a222fc2f480e310f6201c45a80ef077a03342ad904d02821a0434486d92242191432e8737087e4c844aa83e307520e04019807708f61b9431440f18062002400a804d052e0a4c2f485e30bce03c45a88bbd128e2f1407780e31766322c82680cd077a1a0434486d90c8a197439b895507c60d94036830507460f52078c0f1009a0a4c44540f18bd20a4c004805b01e203cc5dc8bc90b9a00c42c593a7174613b40908d0d0a6e2f32090c525179903ce2f48293052e03c4071888881e3005414982970062178c07880f310e2048464581f2824303bc2ad904d090a4a2434040f387b2002400a804d052e0a4c5ab894d01de03cc65e832d0db903c61498297006221c48b980f081bf343c68b40318526211c02d80150062037c40941139092214420b884c81bf089406f40e3878e456a06fc84510a2214c0a382c30d4e40149728858814f108c0a6405b80120054026805b01be2b9456e80a708de2bba053c00900b6037c55180a7009a2b740778293156a0054572814701c6191c36a40e395462ad414e8aee81bf00540048297009a016c05382930bce037c5ab8bbf01de038c9dd8bb901e632f436e904b0da2341c68b817d01ee2e7a079d2f317a1038e149800900b6037c5ab80a7009a2efc0778015178a16845e880e30a562eb4090909081c70a4c5ab85cf0b161f1430787390cc24ab455085171799037e053804d0012016c462888101de0054466814701774e6446d405b8b42178c079811301c6029c05d8297052617a402d80df01860334958888881bf03c44448423270a1a6202dc0bb014e044c0718015052e0a4c02d914301de1a0434491210c8a4c849ac907480b7029c07180150bd2030c06692b1116a038c05380bb022603bc2c585cd002a013414b8293028e016c06f411381c6029c05d8015052e0a4c2f485e3022621c409e80c3019a4ac443b413d90f6162c2e6814709fe4ebc06b81571d4e016e02d8e74822f082c895907a822716842f180f281c70a4c423801510a2029c2f180e30b4203ce20a8e3281c7196440940df8202055c7878f050b763c4205dc04d0526222c1498015052e178c02680a702ae140c2f388bf1042051c27f914f275e07bc06b831f088a0e82053c04d052e201400a8297100e029c06f82970012203414b85e70fee02ec40185a10bd2048495840bb81c602ec37786cf21b60c1431540bb8176038e20b87fe8177121c23782391279029e14b8009101a178c14985a1161d028e2c98e048013029c05180e30462173c0048015009a450c34086d9224202ec0798113220e38142b0821501de40f43a484430a2230da089c4f7014d03ce8a186650e6603ca05dc0a30012038c0538015052e044c05d91071301044e051800901c6450c3328733014e03ce20e923a814f028c0718009009a0a5c2f48113014e03cc08b93a70ffd045e8a1906f0d521a24322838f275a2f7c2f493a681e7028c00480e3014e450c34486450226013414b80f3275a04f2079c0090146044c053829723a2038c07991430cca1ccc4a9891d01be25ac08b88e6827b47448a1906f0d5225a41c78c10814f013414982970226028c07180090bd2029c9d38884814f47448a1868122421b6411885cf207a2ec44a180ef014d044e05180e30462002400a804d052e0a4c2f481d102262e845de89470fa24e9c0778bb3077a053c58591430d021a2436c91210c8a197439b843f051a04541f183a9027a0a8c391414f8526005407180a30012037c5e1859104620a4c70284f313b1044e00a80a301c6002402691430cca1ccc089814f01de2f740798b3301be308c08b8a00829f028c00480e3228619943998015052e255c079892101be25ec08b88e88227028c00480e322861a048908015052e4c840a781131301053e051800901c6450c34091210462063c00a804d17ba08545998e0501be282a089c0a30012038c8a18681224208c499086890c8a1b642e780150bd240f408a806d17c64e9c08983830e6e3062089c0a30012038c8a18681224208c499086d9002a013414b85e9274e1cec2f485e7062e0d4c25084e906ca48e470240e38226028c00a80e3009a2e0c2e680090bd24e9c5b084f70e4a05162c390a08227028c00a80e3009a2e0c2e68297126a00242f38b7923262d740898501171a272c2c887251a39044e39285870c0e412c3688249239e05f462340e3809a0a5c051800901c60514089841916ee24c42e68147029e2bdc2c9822f22da0a9c81e414f828a0a5c07180090146044c20c8931029e2dec2c889c709e608948b3414f81c600240518015028a044c06f8b5c82270a5c8c98931028e044a0a2c0e30146002414991d11699038e14980e310e104862568f2281c70a5c3fd80a30012051c07181138226)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d8604b93968ebb0554231871d01624dc2106c5e50bb21614977820c8e9f13e427584e9159a20923a3c467274d1cfe3d9834d1c6d1cee27c88128e57033464f93768e4b0f3c23f91a48e47219c20c88628e13030c153419983321382381ce811c7e393c78146fd846e342a37dc5cf0b96273a377c3bd1a311ba62e592cd083230da373cc1d083230ca372cb3b08322caa14dcbaf05362dd2338c2a511e919662e485cb168900b6016867084370c7410d4543819a3442239c22f26ed0e7e13f831f011100b6274802d095a376c1cf914525420f3426e85a704fe0c7c04486e8805b1b9c1cf802d08ce13dc372832d078e4afc424447188d6150a016c4f70dca0cb4016839f0dce164c9058415191e161c27b832d073e117c27486ef060a19641cf84f7065a1b94960402d89ee0cb4274839f0dde161c37285d50cca1b9c2398a1f060a00b44ae8a511afe2f52016c4f709d20e7c37786e5005a11c45218a4d247e2922239c17d23be495a016c4f7065a13a41cf84dd0dde161c37287392242287c182802d065a256c6bf8bd2805b00b45b08b5b247e11ca373c4f70dcd1bde37b8a430a4e293237bc5290a5e2f4a0a5c53502951bbe25685548dd3168473392d688f737d419f8fc0875309fc20f847a873f12b41cf84e924ae13dc1968ddb02fa13742c384f9136627a485491de873f0e7c27b84f913c90e7e1d4839f09ee1b9426e832d0b0e1834354885f25b6221411192cb11451b7606b8000873f0ea420d86e509d21b7437386e924ae47341cf46e988360cb42c390288dcf137494b439f943e425429185df0bca0c1414a841b065a10542c385d50c0e199433486d1238e030c92880eb0dce0e7c52246e79cf21b8604a871c873f169c5ec9381073d1b761d484dd09d2495c20d85870dba05f437086e58a4a14b452646e1865a04842ea8c6d12311b7620d832d0b0e287c84a83050a46175430386650da20f648e343a9875205f426e84f70dba1b8442a8abf0a524422370c17d09ba366494b43a989d2287c84a852309ee0c1419683a88dbb289c6cc8a188db70f3c87846d5837a33942b48d008d9b0c4c5f546c98b9e172c51b46bf852e31e230ac3112741138e30a84e286af14ac1ab46b78086011c09446ad87a618d22e1c3130b85155618e93a08437119c274853104364df406885548d57118c2ff90488d4f14942968a768d4b14942958c008d3f17242e58c3c83cb17240f2469986ee1c3a34ac3d3266918ee05a92fa89bb13e426e863a8037008400d468f898e132c2bf9040881714cc205463b89d6209200dc01f0036422c299863a8ce313dc4f344df81e2137a333c2c50dd1170e25683230b85137627484dc8cb3286455c8d7f120d1556274932f098615fc2bc85730aa9195e31a80d48bdf17bc0084647a76e14a48b0463b89d235c438c84c28c6b169499a46299012051c464461d94ca390a30cc31f194a132a30ac0f106bd184e0668c808c2305dc0fd460988ae17aa301d33121c90cc622c833087eb0f1c21083f48beb16142ed83f28be717441e485848bdf059401a45c3879a4c422b0c0090401156e20d88488aab38341fb454386ca28220dcc0e70371146e23f91e883cb14bc0f245118a7632842fb450f8a92432a286c2192681142e29c8f468a1315242a192268a0711ac27844fd883e323a278c3c718ce107c93244ab88c2128a250c297093b020c2348124890b0a9480291210d3e11ac9b280eb21e9001e2ff8155000d11ee0aa8c9488e3291c22c847088e70cb45af8af3152e0f2422c92be88e30cb450c8a4707924afa236ce731f920e047dd443f820a049a21ec10526e110de0de8537026a46ac8574383852e0e0a045c08b03f510ce1118cb6885f08bc2f743d987b21ffa1f1c7050df50f66066884887ab13a468642bf857e06ec10c8d72875333942b0920a874314d48dc439f96ba2d921c7c2ad1c4d0e0e29a808304010d9e20c925486a70a4c174432f8b2231f2196c5cb0b922fa2194c2250c29065e0cb92ce85f7466c27b83291e8d0be611780c31c090bd62ae85650c310bc62ff829522010b1e75b8da5034a3aba161c59326810a9e22c8c64854714cc38142a188fe3622148c095023d0a3629b8854814708bc051428b852e020c29a820285130a5c29992f084fb117c9d3425787de4bea129c5250a6e152a024c049250509162c88593137508e611b8231151508ce69b8c74843714c418e84652169084639582450ace15b48c3420d817e4942102c505063210bc2de85df0bc232220fec5730aea10bc58441f9a5de0fa4706410f896205a4262410d821e34ba084c109021a042c75141098002042472c410f9c9a043c0848e3c83eb17fc24e41f3820a047a0f7c1d31cbd03c6078831e83d714e43a741b98b4a103c818857b0b0606e20e2c3cd07ed06e69488a7281e329640788cca834f265c11189de831f0bec18b837682cf115c2fd847f0931058e25385371c91058685993b30991053e2c88cb8827b36c46da812d1b5d04862c580cd1fbd03ce28285c281e3140426e40e38836106452440c19e02000205dcff30a8e3eb202dc05b023d029608f812908ba041203bc22b1f35016e772908c809b30ec61f4033a2a206e2018cdcb0afe312a00ac0eb0149002614b80090066203400a8009006623340048033110200cc004804d118a) (ReplayFast.packedGroup 6 0x1e343c7899f11ba266c4d085af0b261cc4331848d028616bc39886630a5643e408b82fa8467140c50c823304321d3c2c382c3083a0cb44d792e3162526be20e832d13c231fa161c503077626bc50c8233012608643a782c3144e28ac58f8921030201c47304a27882a164c2d5872920de487c9378a2685872adc1618a8a94331d3c2818a5b07762b3c50c4ad18b2641c490f4acb87d60b6a119c9af0a061d3c5688a5b046628645658a2795ae10741968c7f144d2b5e5158593215631fc06185cd18d229a2565c503077608840c08f5094330eec6c1925484670eec3a78587159608cc1108a19083a2872568c50307761d3c52d8acf882a169c92a827f1a9d2b360c0892a95971d3c564ca1b15452ade2958ac4940b0a9c50249b3a4aa31fc4dc841d136526be3a78503135d2636576898c935f26442d3827f156e26bc1968c7f13652ade4c88ab6931b263486189a0956f0eec6a79254956b03546334aab8a66080a281c45f274e2aac20a85a704fe117c48785ff0a060a4c63c857b011232941f84503955610543a7850312530c94634450394b6488449485029563462c4154aab921e2a941498533135a29dc1bd8aa785720042552ca5b0e9e1dfa551caed24a90c961078324953f14942958bd3083a2fea517c5250a5622b2281ca2f0b0e183463f874b0a062c92517cc7f164124a69108aa30b0e31fc3058d0d0c6e14e44948a9f145d2a8e2c38c7f0c1628b44928637153d140e2819240953f13f41828e7e953b2b1420e8ab895374a143064a438b0e183489785cb180d2786295852d13c2290a533c3df14a644bc5334a978832233a54acccf011509862d28585081e09840084a91839e022a533cbbb1ffa299a547c42509692a0e3178a2e9503141c6c782df05fd1e163c288a294f3209c4088825074e205a37bc6f70836294a53bc5ff0c1129ce292923294d7115c2294a338a5a14ac5194a618a4a486251fc3bb0d65113e050844f001d069e51f81a694af495419781dc949f39ec2f485e7011e2eaa526c09726c129264628369115d28fe1128a3e942714b45094a4786222452372d2550dca31f2522c53706d21ffa1f1c36907c528fe1108a3e9463030c84843e3999a0f8c692462fa6ea18bc69240ab844a02aa3abc7570e3e2002509c221196d2646296852b1321283e296928a941714dc42d4a039c8a3a5c000439ba49602548d3839a9403030475649ff865e462c46a49f7a25e1e644fac59111a91b962c885930dc927ae92a89e9883a233a4f3c3bb1a9d278620e8a5693bf235c29c88da8e231c4440649dd93ba0a9414f8b4a93bb2bd414e8b0493b3276429c917c93b7174481549d9a2c6307a363c5c90d8d275e2968a6693ab4ec497c829d053e2bda388c8cd028e224a2e0c5fb0b8118262e886088c5318a444746e98b921ba2209c5950e210c9e19384810825262e2ed85d10bb200449c3898a939f009421d436b825604b4175909706d5070e0e192d292f32f9412f434780e24502086c10d1b2d0cee58c8347067625e24e5c3431b2d26ee0c688088217391c6cb83391c8a00044dd810b1d11271e77483391dd527067778ee893773a7c19c8ea0834736840d18da2936f0fc42f284c8935f20a420e88228e0726bc413410d821a069438149af90462074410923f105526b622f8de29347375419a8dd2933b375c19e8f7e930326046ec498b874a0de24c0cf7d06723e024bcc3471c1511ee23d8fd092e73f0472b8df4817702ec7f8497193e60da4503496f837a216a4b6c4ff1acd25ae29b90fa92d33f1c7bc84d31fa9257e7e88df5068a3eea171c2b905c51c5638a8f4692bb37048c18dbe92b7109428d49578ba2117463c461d8e3218724a9c32301a60a9a4a7c62f0b5525362c8858f0dcd25262c78858928f14ac5904945a64244948a149438a5a31f24a0c4a5232904ee182813a927f2c4c20e8b1e927b23fc0668a6292770c241964937a59a31f238fc52b1e8e123424385532256082c09890ac838b3fb418e939d030e07121edc3db0e3d066628081988a7f129c29f929c926b149492d49318b4e141a497c08f0132080a496c5072541249e2e591fc923b172c48bc52518f92456298909326f9243e487886b121e1d3c2c988910b561c9c39990050cda23648d492cb0a8a462a487c74f121e1494489d18b10dd24468c58b30921f1d3c486c5cb0a4a31fa485c84d08322142484c587120f14948c04905895a4702478c4c119b123a664b88e7813a0a2a151c601054501462e5805091c3023c6c792a2912f172c63f487d81a6034438c487983523e5243bc5371e8d21d619c8df890e3162c9cf4167884e059a0a7c525029d13ce29284f28c770c3c57546158a022b32270c50109c112d62ff8e7887d30fa431d4197896a065a0fec50503f90f2e00f8b168757176c1d5430f895e185201dc3cb061d00e687b8017214e17742ed85d1007200ec21f485d8b16336a42dc5cb1a01201e0278d928fff14948c247fb89fe3e22099c5250265190e10c864289e713cc8c547d18b9e349a071ca4f148a038c20e8a608f73222420d8884866314c426242f58e9e495417a926c864b0ddc19842ff8b0a0bfc1f483248f671d3c63e4785883622f23c1c3b7093d1b6e2e886da8eff455492a42e18a721c4c3a582e10a991dde30093888eeb16841e38d9518ad)) (q (ReplayFast.packedGroup 6 0x452c837921f075a1074418436780b2243c08b874f0a0601e629980788587119c070887d267505ce17181170b261d3c0b9841505f231a20b9c2e300b2254c1e58719079217441d4890f052a045c2c9874f0b4e16a4394872f0e4e19ec31986170a0614cc0708ddb060a0c6418983bb0a0e008c1618367070a12145ea84e509b605ca1b3d1550b2614941b38485180d140e52d8ad10d9234821d4c059121e0b8c2d383a8875b3d0453442e380b20b8c2998079121d0e165b88b750c5e14e48d88b6f01ee2d6a1b3cd1d27360d662958b7085c7045c2c98d2305c6169c08b935714b61b248e242e380b2243c0aa85ff052a169c13f82e284b30c641a44245a4ea394c68b4143819a037668991110b5103262b2925480b301643a780c90286037432c8233121e1d3c12c82fb13362a1c42a874f05f6091450a933915250916149853314ee2a241de8369048a347c54642458a6612b407b80e1048a2a1217dc0cd0289096632c82330e9e161c49289031236237c12c88f50c0e31f40c091f084b3243c149853314ee247c1de836904b2347c49142598a6612b407b80e112320916182841b0709050e064823300b21d3c2d38143165a172c37292550c2a2c52119c525128d050e0a180c90e9e08cc5458aed06cd08ce06691d7028a172c59e41438192243c3a785a7124a246c49088df0a4a10642d782fb21f21ca439782930a66086433d86170286094c07b8922819301643a785870b2616ac8a580c906ae4b3430340c98e9e164c2d5872920de045c9a48233022e1d3c2c985ab0e5241bc9a4914b0b0e032490688ec8193045c3a785930b561ca48379349121e03242ff914b045e161c916824511fe0a4c29986091e8225d2122c74f112d03263a7859300b203241ab893681931d3c2c985ab0e5241bc08b9349019208ce292852b12c5032608b874f0b2616ac394906f26921cbc30b8639045e03244728963245a349447d89610a6603dc4a891b10a72259a064c1170e9e164c2d5872920de4d2411787270d1a096439886630e5e185c8a5890f0576161c906897d0f0e032208bc8550a4a1d3c2c98aed18f9037658d852b1221032620c871e80b3016418c83490e9e037420a8c850192045c07084a510ca21a44308a4510d5045e06e874f00b20c640648349082a32149268a5b065e21a2064c5930192016418c80dd082a32143a785ab0e5241bc11981170b2616ac394906f243e296c5368c7c8467164c18c8415190a1d3c42a8adb122d032606e841500b20c641a4874f048a16ac394872f0c2e08cc1d6906f06321d3c064811781c215fc90340dd80b20c641a4874f0b4e045c29980e1099615fc2bc857305a20d6406e82190b5e1cbc30b85030a4a154a281c8ad090f14ac2a9405180a221521acc05906320d243a785af0e521cbc30b823306b20eb64da887113790d663a7805906320d242d7872f0c2e08cc5178ac7104d08ce4d0885510ee26a208bc74f00b20c6417d85930b521ca40648a5b0692169c5648acd06b208cc08b4359990a29b492a411784fe067c08b93788693140450f42fb94b6161c2d7872905f60d245668a2d10e228a21a4ca15124e215217dc98f124e26f2119c2190b2616a4397861714b6154a06ec11704fe037208bc35904fe404a064d06f0b26296c2c3898d1a6631f406185cd0b96281202cc0c9046614cc281890f0e9e0d2402c893f0526169c2c3852b05f61074196811685f714ac8c58b40822f182c63a8637022d01661a4841500b2140c17d8a9f0e9e164c2d5872920de161c69980c318d22a6a1a4c2330a66243c14985a72366022c0b883050a060eec064874f0b5e1cbc3198349075a2c4c272852516410eb61a4874f0b5e1cbc31982330a66243c14985a72366022c0b883050a060eec02c80c9090e0eb4272c34b21f206bc0d48f3e890f121c2928bd2890f1d3c2d7872920de477c39786330b4e14cc8d9830507760d2c00281af034a3dc47c18acb1ec90d263a785af0e5219ec1198533121e0a4c1a480c8875b0cb48e240598192243c11982930a0601645438a8b150a400420e87290cf614cc3a783498b4e14ac08b90f880b3140c064890f04660a4c3a785930b561ca433d8059153a14cc3a782c38b4e14ac16141178432050a02cc2330a66243c14985a72366022c0b883050a060eec08b874f0b2616ac39886630e5e18cc06482fb0f5e2ae43498349091a0d2c09883ad00b22c3487c84e5035e3cfa17dc2330b260324487852b0b4e14cc3a785ab0e5219ec14982c38a1a050e10181fb00da023c0b8838b252616e208bc74f0b2616ac28180c90466243c1498ac50e5e185c394867b0a661d3c2d38ab721f2086442a820303f6094c036808f02e22b841c585b9060a3f8a064c233022e0b0c0e88503121e0aec3a782fb083a16bc064872f0e6226d43c988df0f22185c331852b091a121c7a3855302860ec490942fb865a278c29589b281931d3c2c985ab0e5e185c064821913e2154a064c74f0b2616ac39886630e5e185c394906f022e140c1dd8233058614cc4878293040601b404789f105f623943cb85530a9634cc06491c5091a44ac1058c6f0286201a17dc74f0b2616ac394867b20de452c2c38d3310e23d040618a05060a0e2a161c5030e9e26e44f785930b561ca44388a0c822f140c11981d1121e0aec3a790b7134e) (ReplayFast.packedGroup 6 0x36aa01dc20f0075127e2ef85e705d1012623380d30092489224bc5c9202d10f6041829708d2325c21e8124891b2a5c45e4485872a0e5c1d586aa887b02c497d44338ae217aa1ffd31510f50fa68a18e53268d0ed667790ed02450ea620e9254870b31fc59843678b92181a167c55b109907f60fe8204806b174480d8011059e00d485f86a286ab162436a42fb8a561b0a171c5250769096628084e2849b08ec1aa420d8836050a0a2c2b905c9032666d8a9880f30a544ed40598b4e0164022807901920514256914501c20c4c2998a65120a0024497930e828b01e425680c901c214cc07b8009093e022a071c29712ad032603c80c904b2011402c807901922a9420a822b078e1212064c0790c2a01143a78a5b028a296c10685af0e521cbc36786170192299a03fc52b14bd01e603c824d052e14cc02280590b4e038c070857309620bec07381cf0e3201fc10040e380f2093414b804500b2038c18d830d14ca169c1c2424d81c601e43a3824d05c50d5e189832314ca0f2c38c85f285eb039c65f40e3849a01e402285a70c02038c1ab85a700b201e407184670e9e2a9420a86ff189a1694191831301a20bd21abc4670a660a5c28383ac81c7169c12680450e9e01e430080e3052e255c1b385af0e521b3c1ab43678b4e2f6c54f918a86af488429992550d4a16441ab830523650d5e1ab90db273614ac5fa40e394b6455492a85a701c62e7c06e894d0865093603c8463049a4e9c2d3805900f209343a784fd18ce3f9c06883130b4a0bd653287191501093603c804500b2169c17a8367052e0934186831b14ca0e162d28533152a0a0c15a826c86cf1d3c52d915513fd093607084b10506093217ac74f22aa0bd496c87850a4a0bde2c78c7c85eb016403c874f0b4e10f429991b30a660bd414b846320764bec1c2843e85eb0a5c29984630a361c3c4ab8497236634246398128828b4b643dc878515a64b6a03cc2f706ce01e402c874f0b0e0bd41d48c59203e030c91081450c1a1ca493143a9882a1d3c1d485db08b2170c9108c570186462c4f583e885eb01642d28079078e0bdc1b38415008a169c3a786a50b2216ac3939005153e0c644db85810962066c14182f504d90d9e17b80450e9e01e41b385a70c0216bc3948a430b5e1cbc30b852314b61a94004938907fe094c60343ff8a4a2fec3788bf486cf0bdc022874f0b5e1cc4331852b07fe4d641b389f687ff17244fb42f785ee01e21f4c145157d0bde17b805886cf172c2468c3685f70a0c09e42f585320d9a03cc0590e9e28bc03c42a18b4a115c15090b10a3509360cd82b5001901e603c8a570aba159c2e5885522be381203cc079082a146c126407985ea256c03c42f585ea49542e685cb15b645dc936424da44231f42c78591130a2ba417d8c1c80f344bc92a855d0ace172c57692cd00f2150c4c4420da4aa157403c40dd93b2106c5f240798b521ca43cc8a4312764b32022c059008a037403c8349049a03dc2f285d9061a168c2568295262229941f4820d24a21b6c0824079808a01e418c8fa101b90ee62bf887d244901e606e807901ba01143a78a5b22aa295c1dc8a8e85c745543a78a5b14ad04f62bf857907fd037606e82190e9e08a452d82e30e26154a06ec0dd008a0c641a4874f027a1ca4272c5ab065f2b8c4fa413d808a037418c82e30a660a4c09e81fa85c745542c384e481bb011430a82e301ba1ba43a7832e81bb0b8c15d874f0b5e1cbc39886170cc61dfc1ab8b0d01ba475489887550ead143629e898889cb296c30644db8e9e455419743678d4a14942958cc5180d0b8e022827d05c6185402242e38e9e0b8c299829314ee4884197ca2f13fd0b8e8aa8a5b0e9e0b8c19788d4827b038425881ce808b04f41148045082a04f41b385a709ca01643a781cb1136119c37f85a5189a0c8c18980d114ca2fac38c84db1501139605084b486cf04f41148045082a01642728367125214322e1c3c70c6a140a286c3c7090235ea281c323062618721b3c4e5027a117c2ff8045082a028404e84a2827b140c09e807908ce011420a80590dfe169462683230626034453287190c3a17cc2ec837b194a0dba09ec50300b2169c2868533052607ec1018367212a023c04884ad0b463f8c8a2831314ca44542f98379027914362818045082a01642d383c70a1a12162568485136d14361e383a90a0e179434784c5064618d438c450389ca14cc1498203008a1d3c2d38a4125b21e142ff852501220ed2272c0450dee1d3c8c5878481bb0d5c06e8b0c82c34bbc0b04045808a08a45524045808a01e45524485994a0c8c18985a3095a29942f9921706de170c0e584da808b016424284ad154a14cc14981fb0406038404780450122127c189924714ca445409ed1c1000a10ec00890cf21d204f4012449fa4e2073a192c325054d0fee24f83fb0945136e11d8f42890b169c55283678a660a4c1b381fa887b296c3bf43ad898a15e42f543a9878e31347aa8656870b141c8d9804526590d9e28392a1039d0d660aa84630eba10f217cc0e705410b8e571918b0e52294c50d8a33132241bc826930b0fe9016602c874f0466244a0b9c52506b101668aa80590b261d3c4f88c7c822f4514366405980b21d3c08b82e3121e0ea40b9836700f21054233859314b60e1417c8c54870b164c2c38d1b0e52))) (q (q (ReplayFast.packedGroup 6 0x3c4a05bc09f1e4204c404a8e65013637441d880a11ec602340278d790c4635ac9b58dd080eb1884887861f011a3dac0508f630416026c6e8804f012a39940138065013e3c840a08679025a3bec05b807507023dbc226908c80eb4f0c03a4141875e3db2046c0a11ec6082c04d8dd1009e0254732802700ca027c7908d051eda0ebc0a98f73067a017430f86210c4e4f0433c910f0cfe3da4098812b025a3dd47898efb02b63cf404681db0282404c113415b816e03a42d28265080e32aa0a9c09f1e42054c098812d1eea100477d41539eda0ebc0508f630416026c6e880951cca009c0328807013637440508f63198e1304809414f8b763ea20a4c6c925421414938413787b22262015c5330c324a84070800f212a4df43ae802b0c4a45842e580090bd6066c1cc820103761d54292813504be18f40c5860a8057003c3ae80d71bb612949be8533212a186495080e100560a4c2f5819b073208040dd81490316209c86f8136829325e427d8eb51b5a069475f402b8a6603846ed909526fa003c3ae80d7060a15cc2bf8619029e092c0a985bd082a0524299909525423ad46d681651d6a36b401581d103363afc0ad81830cbe42f42e381cf1d8d05960d28fb51d7d05260b284fb09de25645eb8b6302922af20b2c18b0df60594145828513f213b44f2428b91c613b4475428582920f948ab885482cb271427689cc82a74df41908ddb0afe14cc84a830f2542038414182f4829f035c1688279121e3ddc2df89d1135628444fe88ef1252149439541378a4a216a07dc29d0bf103b61288625029e4582070c5790a66038426180ed072e023c01440ed8bba03ec04c80ed03fd03ee09b85ee81c3038407d8185039d03ee2ee857d0af215c42bd85330bb224bc07d820302ca04de1c6802881f70e5c01440e18af2451c2ee800f0a6603841008ca9050a0e5c09b40e18bba176c29984c100fa07fc05083a481670dac1b6400f852e020c00785f3001e325c14b849d0162020c05980e10bae003c64b8297093a02c404180fb11ea0c4470f92ed195a396a07dc00f192e0a5c24e80b1020a0a2c14b800f093a03842eb844f27a103862eb800f192e0a5c24e80b10aea15dc2b9914701f618ec07085b1062e43c428340fb801e1a5a059c2c30705003e0a982bf0106003c3008e95056a027c4c5400f801e0f5c18780b2801f027c00740b381f60df464d80b287af027c47888e681f723d447340b3810611a414b80fb07ae049c04f80b30b3a336404e8585097a0a2a15fc151057e1a5e0418297192e127405882c391ea387c08242bf88d2020c14582c3057e0a5c041843d0d921bda15fc2970a660b5c2bd85710af215f434b8ab30bb2007497d8126802b005406191430d0241bc89086a9057e1bca00ac46901060a5c64b8127027e0052108c5890421071623281c4929b060471349478b9247fa2ecc4c90bb21612000c00114011be600c86f8927f26747c1493b8e324e8249bc75504a24ee432384dd24551ade35b8188925308c411b899a924f169c52380588b37166c91a49238a5a4a52490c5d523de31f248fc17d1229246e625855502fa13a497446738b3619ca48cc3c7084616746ca92c2922f13bc110818d268a487a1c3c2a5070d077e10f81de922708840ef491189f2284a482c4f92721240e3a7918a86630cc402c42af8a4a1d3c94741df8302077c157930a91f719b43328669128923d60c381850045239613c859f0505237e2e493b9193d07963fb8859105a079442548dd91b60a94440489b8b4a4ca244bc5df229d21f6094812501624d6a208c40f08220f3c240487789fe376a435c74f05ed1e4e3c98337068a36f2434c2250a2117e62c585cf0a4a14e40f58cdb0e721d2c89085f908724c82391c4fb0aa5152e2989158891b17fc3c643ff8a4a152a1edc58b1fbd07d641f81bd1101011620a81f5121610540fa83db0e4612343fc84dd15c61ca483785a7008a4d5c98583fe808b10540fa83db0e4612343fc84dd113614cc1ff910725d2030c0be804501ee07742798c9722bd0f6e20a81f5079e174448583db02fa164c8ef86650e6618be3a785aa87b7092c2c9889b0b4e1d3c02c8531062e466413f890b0992077411784a50ae616ac16887290b26161c3fc818d0c5e3dac68183db11711fe640f8419104507d623f845703e9101e2028407204d1ee69778cb08f5f0884112882e8f2f26c44e947939e620cfc6dd479193761fe23c7c09b012e4d723c6c531201917062cf85c080ab013c02a8df28ebb0c749be47578bc2338235ac4dd0d691d569dc853d0c491d1e4088223103110ae36483cd085504f62b9813c8e630a64008410982123c340848ce91d191c7e5018cd1066a391a37bc5330d051b6e2bf8579095e0bd62d28a6505ea008a36ac19b0a351b362998187064646ca364c5330962061426443cd8afe45141e646c38ba2116c1d0451b8b4a146a161c31d05851a8e2c385af0e5241bc367860d14a6286c32391e48d1f08f48b7467b883e0f1c6bd45a9883e05322a0c4ed0a81094e2d4872f0c2e094a331c3c90ba248048bd44718d8611c46bb46578a5a339c94a463588de1bb2134c53d04d1182625c83b88c0713b424b45f388d214c498c455b8b12162c560426b86220c8453240c18b3e180c1354001800203040ed8ec08a3708f499944e3938e) (ReplayFast.packedGroup 6 0x94436e4129876e41e2087c5250c9103fe0c6802681e3211c42290870b9e175433688130d5e2162076c5090cdd022e2c8894f09b1017e26e805e810f4cf46fd4073863e24ba02fc6b515c61ccc3368e3080b7162c0434053843e0a7c91740458a4a14b453840438e26248a00dc529037a08dc1c3400180a6138405b80270086011426e88d309a6006c000805b1ce100060228053004e02dc27084dd11a6134c000804d835a37ca00dc0530a360134022801b11ea1d1202dc0530002138402284dd016e009c46984d31be601140298027016e138426e88d309a2092c19980731f2501160218053004e092c00083331bf2011402d8e7700e63e42021c0010112014c026851b0b4a010c38c840b211629941388403012a0d8202dc045000237e4029804d004e092c1998c451cee017c0f3861f1f3e42f4103815303250116045805300024094044804d008a05bc0b6840301420d82022c0530a3613840268045030e1b6c205404580a613840458027000237e40d490251aaa0224026817d016e06241158043008e316477089370e3a0a5402d82dd0552054c022408b80a6009c0008df903524094270804d0a36169405b933f04e2102c11d824d031202742f285e7008e1adc9d389371dc101ce316805e80a71854665804d8d62016405b804d00a6132c2f293a713fa1624508861511a614dc2538073132e36144b789d080a702dc3588059009a284430a88d30a6e129c2e58073132e27cc182831b06320c344fe858900a6022c6bf88ee81170f3c02c8a110796117438c83011cd203ac4df86fd13a1014e4f98305142225c4666870b0ca63fe2026c6150d62016400080b700a617441e7804d04be067c2d290e480a71ac402c80b7009a000404586b100b202dc92788d300e6000412f8513033e3ed405085a5013a177c2f290e5274e0fec2ad84ef00a5022e04580ed1c3206bc7b040ed836a06c46e6408b9f5e37b40d98f5680e702dc358805900024a8400490111bb614cc1828319095a234c0cd8073011601b46c281bb03d216e450889f3026a1c2c329838a80e714cc95080091bb612b40cd8059094a361410081bb00e627f42c48a111416234a039c04d04bd00f62998560800301cc000831b012e0d4401e80b7013209fc14185a5037204b42ef85e50bce2934172909b0821000601e84cb0bca4e9c3589011016e179c26384b1095e016404d8099012e07341bb808f10fa035c12889c100022972039c03d00e603b4263834921cd03b6039808f007a1ac402c80b7069e0c6c04c8097017603b424f81a71f3503b62629095021e1b6c0ce40bb80122aaa039c03d0d62016405b84e10305014e52d8d0c808b2b5452d88d30e9e18343948ae315d21b9c495403d81da00f438c8045098617949d385df081624ec52d80f109c2026c04b8099016e014c03984a301fe164405d86e91a3a1fe207fc04d02823fd2039c05301da00f438c8045098617949d3840b1276296c07884e10136025c04780b7082a32c4039804d02ca3fd2039c5910e9e01cc3a784c30bce179409487551dda135c75f40739b221e62029c0ed007a1c6402284c30bca4e9c2f385df081624ec07884e10136025c04c808f02fa02dc4698053082a1d3c34f887d0d45014e25181dc808b03b401e87190816026c04b8099011e03c427080b7062e0c641868d7106a205ac97d8073031e0564469874f008a07cc3128ef101fe189477b8ec71da23a9c75f8e910256014a0acca5b0136023c0e7827f1cd204148aa81590b221eca0acc11f009a09440c58e9303b501ce05b80ed05060c6497d8d7102d6056404b8099011e03c4270818f039e234c10984dd1e5e3b8473b8fcb1f2201cc7cf40ed81e2138401e80b701da0d440dc8205044e0a040e74227807a0d440dc8213921e234a102c03d01da0d440dc80b70132025c0ffc27f03cb0ae40e441dd83ba02ea022c0450175076e27788ee837300740dc41cf82a6009a0c5cf851fea135c7f441659f0e134c7f5415399f625a2076c0f102a6146c00f84e1007a02dc0478099012e026c39a80090a6607fc1ce81bb06ee05943ab818b274e4c9c03a80ed009a0944771418b8132025c078809b02ca1d5c0478421264e035c0c180ed8e9e03b4770418391a601344b44165811e243c0adc8d3004e11b44f9818d1645054e00f80f1007a02dc0a985a501ce299413a808f01320a0c00e81cf058a34d439a4153816e09fa0a0c74f11a613bc41440b78852084c817859d0bfa02dc9aa80e704f102de10985df085202dc087814101e235c41af4141a29e439c26240b7a2ca1674214841108524594817859d040a084c2ef80b726b617f404b808f000604b40be803d01361c64074835b0816097418b84792442156c52d860720961c0c3d781e50fa2122c124412d8996131418d8718816f084c2eb85df0b3a0814214916506c204b48ce84c5013e32c421491650b3a084c2ef85d7016e04b61af831b082235c438c8405204e131205bd17f079e084c214836106be0c5c04a800309c24594050859d040a156c38181ab0c4a45849dc84ef0a4a125a046c8111976206203ac0d701aa02d41f8405d815e095a013c0271ee1013e812881a804f3de404d8dd1012a3994013808d1ad601747b683af016e3dd40508f630416026c6e8804f012a3994032809f1e42187c03a86790256)) (q (ReplayFast.packedGroup 6 0x228419682cf11450b860188058859f149443542c1844a0aba142c2a524d509f680981dc84a712e49774237896a055404a937082631724306874b0d52181c345829f128e04c416041f9a56217840ba41dd811a077420f814d103a20ac29581f91052459427484ff104a14f42ca8413102e411c152846b0cf620520fcc08d09fa0c4c415841f029a20747f3827d00c6206c633805909ee130425e8ae305be1cbc0fc86170b42150441241dd83ba20a43a782e11561077640f858905c202348b284ff104a13a411b408d84a6077404684ff09d2207c2c482e1104a08de24b882a811b209c11b82cf001e20441868531011a10540ee881f0b12094c2e588170c1618f453c862b060a0a12167c82b059e0b862928826859f17243f9808d082a077440f858910460b3c73a8818859f077440f82cf04a508de411808d082a077440f858904a6207429582370fe6209c2e58e7510320b3e6b2881508e603c211bc81d0a56023420a81dd103e094c05b881b061208dc29988271022205c142d0df050908de40e81dd103e094c05b881b0612208c2c482fd10561724831882108ba0b3c235823708a10b3e41181dd103e20742e4808d082a162417d408d9056208c12980b71036077440f84170b3a16242e482cf09fe16f42ef85fd0c32206417087f3061a02340078a3e811b20642e48811011a122467f430d8a5614b440e800f10210b8608381471cea2e940ab85491e710b3e2ce88250dda11ac2378821079e10220eec25303fa206c170882b0b3a108c1e380a7103a0eec2958d8103ba0b3a170c82b04a607f440d80a7103a105429583c70b3a03c40ee858b059f180c41242539052094c1678415029a01643a7817d105620a407892e9102d0b3e414825301e20b740be82cf103a14ac49542cf9052094c07882e10e5241bc16742e1a0b216bc2c984dd10290b7602c875d1c7600c42108506859f362c18e903308423f82129c8290ff2094c40e805902fa14ac414892b01e1094e41588290ff20b3c40d9199104a1d3c12942cf89ee043c41342538b1e094c41341cf8f26073a06fc0df1a65014e2cb8052858b0c6421542c38a5e0e22146c4ad10ed0a2e29282e0850b172c1aa427189de1c52134c52f1cfd0996296899284bb1bfc520425b88421dd212cc259069104462968110849b026483542398b0e248211bc3651aed070626e8ae2837f0f1c633841f1fce38dc81a840c826308bc8d48cc31c0640fc1d881312011010e2928d208037010c0e08ae5046e2abc0df8a1d10aa21ec7148a8b0472006c5734043837e28744d3885515c213bc43d83a70e0a010a11bca1d134e215411b8ae109de10dc43d4237934e0704572823709f602dc55d423790aa28740df89a703822b9427f82bb045608842e58d3f0cad06fe0df88548383287442a852912062b9a0dfc53915cd01be1b4852701de385c92e9143025e1a1c34086890c7a1b648908645201611043a481150ad20f0c1e281bf038201bc28c83b11a59089e296860e843f06a401342138f5e1d1a009c0130f1900ce019853a840f08840c080332459081676d85bb1de507a66f085bb1bd5079e1128722839f3cdc79983391b8106e62c59279173211c411883050e1240f20d6c58b01e1069e62580588327236429b88d481e303c40de88570326073c0dc4193837a216442b80f106fe119418e8531032646cc0d681a703ce07a442786f109fa21420f4c3c908a60a9c90091b683cf06f442b88590b1e204c68d8727200a11ac9208854837b16740788423078e21640de884b0a5607f442481dd10a61654134846b2341077627f859b095a16f482185d70bfa0c8c189931104f106f605380f0822708948df40f181e206f4167811310ae077410341bd816e204c0de884b0a5621642e4912910ad03c60de884b040a2124295908710b203c40f3860310a503c60de884b0a5603c20f3c1e903ce204c84388590b9238a43fd853310aa20b429c8656840f081c32d8852840f06f4425852b210e125c42c4205816e079a0f4c1e703bb077427d881283cf215c39d885910ae163c0de884b0a5617243cc41a7834e204a0dec1bd016e079a0dec1e7037a10548438859022611848b285fb09d213fc42988130f1e14f40f485130f1907a642c85c90012195c41641dd909202de28280b6837b14c40f3885503ba003c4168845037a216429c8525109a421c2e48355060a216c315911e83bb216442a852503ce421c2e487f703ba214473a884710b214e429285c9108a4224686884309d235920eec85910aa14e429885c908c2109c8b284e91026363432b81dd2359079e1bf884d10b2172442b858f032621240d6919b0e521ae442a41dd801220b20edc283000106e63a78aed109621442958587037234320e7c84b0a5609f4424885909ee462a0dcc84b0a5606e442484f7083a2a8a0dcc615051a214a0d6c415029a0b3a0d3c00f105a216499c88548327212c0c9919910a616440d3825310a9069e8cc88530b22064c2d587330cda105418a890b08c20ecc42c913f08d6314c24d8813108e04fc83e419389ee13ac424919910a5063e0668210831709fc12d8cd68313292446b418788be26620c1c0470d4105e62ca922e82d712bc26441658a5e181a0acc8af26d220320a9c8791bdd05062d2931e803705e42ab801a825b155418e83b88257) (q (ReplayFast.packedGroup 6 0x6dc6c280f1048e1a1c30b9273180a06e461a418b845a062c0dbc5af0e5241bc12380f08317361457787d11739040e04085810a66132410c84c3228a13a40be804709fa081c11e822d00120f1c19280d50206315c1fb8415031606dc179418b8bc2062c3ab41b7812608ec2d7872920de06da11dc3bb021225944bf8987247e25da10cc581228a020411e8c591f420352023c081040e08f411d8581008e1bd401180d5060612841b99324810308f42be8502808f00241e385350102093c0238682840f14cc0048091013a42e20e1c1c90c0106de12180f0834712bc18141378806316a086c5a504b2140435681971ae1042e6c2800f14f901062258f55236e0fca00fc19f04bd005e06b8cb10e6a038474a401383ba0b446b480410bfa41b42ce85bd0026030c00b801f063e130462b8625026e4e540c6835a803f007c04980c30bfa16742de906d021a042c07480b90385042e0868017003e042c8368625026e4e542fe859d0b7a41940478009031a0dc404882e521360f4c05c858509720d6a086c10b001217f42ce801f20da41a431280f1272606341178599021a1c0430d825505320244172410d8b3a41a4312906d01e24e4c69291608217007c061906d021618949db80f1122e4e4a085cc571e1635b200fc5fd0b3a16f4274906d02160864086801f20d218949db80f1035a4c2c343866b036e245c1038790803f042c836859d0346419404c82c9018617f42ce85bd20da03a400f83d30386497c09b8585097202846a0410d8452042e05d859d20da042c0dd810d20d24edc0788181071e1a1c90f9392840f0334431410d821641b49b980e8821717f42ce85bd20da04340d181ad01d2030c2ce81c3276e04dc08580f083870f4c0e18c568347160c05c92d2821b17f42ce85bd20d24edc09b80f1035a042e0c084e9046208841038e5d00ae371200bd06d033d004e836819f0b3a0104836824d0702005c009810b0b3a17f42de84c120da16741c0809509c6014a085c01320da16741c080170126068a009d06d20ca16741c080170656042c1c182d305b217f42de838b07a64d541c48409198212e425b810d05b6004c223872d01420e52009c32b234e1204009848f072b35044e0895087174b4c1e79003021a1e421c1d06d20ca0b642ce83810bfa16f426084bb07124b4c1e7900307050e261e992e6821741b42ce8381002e17f408585bc8707014c1c1879082170e040d1832b021603a41e983888217068c20783cf20061304029879109c6027c0854017994a023c0318097002e4b4c1e7900300a61c7c3c8438981721baa1c1ca0313963342126c041049a32942ce906d0702368c75e8eb9067b0cf4029424d849a0d6c0294381869e035a126cd8f01363aea0e1c4b90be9010616880411ad241b42ce891903860e04464824d113a22dc45588d520c62302126c3cf04990e0646a85fd038603c471b84b508d61a94050906b070e0a6406192aa838717f414a81c30af60aa2168c5fd1c6907ce47085e500e501066b4906d0b3a01040e18d9503e5070e14a85fd055211a42e881c283e7167483681f3049b0f2c96941f3870e41b4266859d07060b4448c81f3081e41b46608389023d07ce832906d099a16741c182d10bfa2464165824d070101066b4906d099a41942fe8919052a15ec2bf83d3079e0aa402082cb02aa041412681f30702067487e92710da507ce26680d9003206741c040418bfa167414a857b05520f3c1e985830afe41b448c81f30f720bfc02084c9020a3d3a0f9d06d0bfa13340cf82950af60aa41e783d312320e1c0f98389811e0e021c3c6e109690e0e2bd85db03850e0602983bb07020634431886110ca219c831886e870324fc02941938a7a064a0e1d06520da15c414a81c300220b2c1da840e86fb176c47084d486d3067c07f4361872a0eea1adc98113460d0c19e8f7a868f08841a342c7a28621ea01dc03b07350a4609182910bc6128a0d1c2c7034606bc0d48eaa86ab08841128a3c844f173c1134351a14637d21a7c3c71b2900fe01f8d8f18ad0cce29d887a80eb10c42fd85050b7a23942e24031863a4244018804700e906b643f81ad1106172424a81dd065a13ec05b8052865b220c44082cf10fd0c6e2b1830f89ba16aa186c30900a50bf68a5862e859f24242c7874f231101d603a83f8856f09dc044405380a6227a145c1810fa10a16296805a83bf162c15b87d10baa08640be86691e8a07ea029c1dd050a20c418781df10be0a2c442805311450a2e14584e9050a0bf4418428b83be217c18781dd050a20c4491871320de487c07841df861e0a2c16781dd050a20c42748d65110a03c40ef887285170774142883104420b3c196828b113a13fc7148885045634fc507428b850a20c40ee89230e261c141d38872850b1494167830d0bfa0a4c078828504ee359471484e910e6228c44e859510ba0a2a142c285061f14e44514285861e0a14451430f90be03c40ee82cf0e961d3483786911a4a227418d828c850b217c1428872861b0c3427481dd110a089429282cf065a13fc44e85370a9a1c4c8fd80f0861b077444282250a4a0c3444e84ef0a6e1534389906f01e214cc30c830f063705f429d8872861f14cc7da825e861b221445180f1059e0a340be81dd044a144443942fd8a520774167832d1aca03c402d885e859f) (ReplayFast.packedGroup 6 0x416c0c0879482330a740338069051e1a6c156806504c9045e05e87a90f96019c03487b713861e72064c0c90f6d02f600780bc821743fc3db41038f7a43fc3d640f58f8a1eb2072cc630f8502f6072806700d601940348a4b0d8a448405e87c70fa6318c3f740bd80d6019452586c50c624484295806700d202f428f91370f950396033806b00d21f343ed87d718521c343348c630f7d0356032806904ca14b480740ada14e1db2040c081015a034e2138012815b03543c487ed015a1f7c3da85250b96019c032910a815b03543c480d30f4e1fb429280e500ce01ac03280690f6a1f249c0869b055a18dc31e80ad03c6250428f40d381ca02042ff806700d60a4c53b87e501a6198407a84410fbe11ac22f8433037d034e3f6806b00d21c2c06940f581aa1e2403380650c8a25543da40d58fda035404085ff00ce01ac03480e30216313c3f240d58f4e1fb43cd87b50a520194034818101aa19d40f140d580d601a431880d398521fc2040c08101a61fc4040876901a61f94033806b154211bc3f6806b0ea1034e009876701a6108c3b240d381ca004c20a806700d601a439b90530dbe0c1431e80d310aa1edc290862b0ed5034e03580670e6e1b8c33490ff0ebd032662490fe810302e400985fd01021f2c2e480c901a6108c3e040d38f56019c032910b01ca01e43bc40c98a5a14ac3d086c30f7d02062fe80c901ca01e4078806700ca01a487f869b0d3a18dc32289550e861f1429680808193004c0358069019243fc34d863d08461f7461487e08193004c21187b0818b321c34d40bd80d601940348a4b172a30a205cc7b50b161fc42e4806b00d2449c3f640ad860a01ac161831d0fb1020e211801281031df43618772809f078463a404981e2450c0d6403d858e03c2011c0010012119c0278023017a0124040803d08ce00240118127010600441e39225017a048c633804f020e00040628533095a0eec04482d7238202b406980b901923ec446e886c819301640f684c10e9e3b8410b8f1901ea3bfa062c04f01a90206027800104fe020401e84670012008c00880bd0246013c00085330a0e022495082d7033a40940ee408180460322024c28101120202011c3c7018a3a1c1898001018a0f1c6ca85a1078e002401e804901a2008c008804f125904064b9805281cf4b7429c855f0ffd0316299803d00120f1c02480d10e320fbc06280d1009e0f1c004803d0092004400086c90986008c11f83d10a0d034e0008009078e16848e0823f02da1842062c001078e031420f85d10ae20c9a062c5711b29013e2338001078e108c2ce8d95256100f600083c7198200f42118d14807b013c08e80d101a600041e380d501ce168425980c5013202248e0823f02da05dc01e40c58002013c08c80d501ce079448782b3018a43546a340c5809e034c06884b30b42047400083c7238208fc0b680c481cf013c0088d8f01ce040c008810100a5040e27e80d5009e04640688011000200241dd80a12102052c15c81c282030044073850701aa257a073c04f07de00046608011206224b408b40d5800209fa027c3c7244a0c4c02740bd812e2652027c01101920f1c91284672562319c0008009001e08a41dd80d5030a23d426084bd017a238413f80892382067423d804e81ab02ec08d81fe81930004487846725620a0415990d51a8e020623392b118ce0a8a023c00918f10096679820280230c640408421002603247d083f5008e14540be80c3220a1784000825b078e321400883150012083c13f819f0eae1d840488375013e0d8c23684e9097616142c6922101aa199439985ab004a234a06ac8af016631f2064c3f5008e3e8428a817d018600041e38421190a004418a809901260204009827f06be13a425d8585041e16349108375014211b445785870b561ca483780b304720322059c249161902067d083f50842321488285e1000213f418a8d5b041e0dd41408157121e06243888f2a808f44142f080010166356c000825b220a179418a83f51f4202040498561034202cc2108c85041e0dd404980590142011a059c2290103002488285e50bc2000412d842103f6080c0d0808f04fa0204009827f04f902066ad8280808f09ec0ad402593e603fc59140118842420a000c011004a0204299800101ce140c05940018012011c0088e43000212c41e391c30b4a40c406a83eb18f2066c166827481ab00940408533016703548d94081808e004472184bd095e02cc04082a711ea040434740b3897a0ee2040c00101aa0a0c02380111c860f1c8e185330b4a09cc81883ed0cce332c13a4025878e169462c831908423e840128273081d009602380111c8612c429980091521000602380111c8612c42998009004a02040004025808e0f1c00891c31c8612c425780d50d9a0bd2008c5db274e15e48a280e10ba2035403183790112004424981c708760a0c16580b30049035602383c70846035418e81030bae15e42e88175242e0982081c0d50846170a06ac423008e1694004920f2452315c2f285e10bb616f472186f9010312ec54840478b0208f40409145008e48a421180d518ad011e2c080810a66451402384fd047a15f400481030c3a068c3bb8378820702042c0853309920864261914509d205f402384fd047a08b42be83c70206119c912825d018618740d183790316))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2c46d89df002a01a41e484591412115423582fb24f61b1c20a886d0b1a32141ab804080d301bc4668037115e235c462923f11b500de46b80f1006e003c034403791ae149400a84650b9603c42c59091006218342ea80c308421c4c3328053049204cc0be8e3b11a50056036837f002a0944406806b00de22ec46688d70b9603c43b78525008e08441ed937705de00dc2b6815f046a184c20b830a80db235c457852701e2005412885cb0b164eac46b88af0a4e03c400a825111760844036883f11ae22bc29380f10b96162c182901113be0f52036c8af002a035c128880d03a201c40958093012a32740428019039a3acc76781d31d89005603688d703ea06b441f852901e20054449829500d60d9445d85cb0b16089c30587c50cba198431e80eb026a234c05e846919e2231421c80c5027e048c94d8e6d015e02d420a8d30818b03c403788d700da20fc29481ad03ea23343e2806b0b16172c1b280eb017a11a467888c50872418205ec0f111ae01b441f8529035a07d43e280eb00d60d949d4818880db235c2e5806d13be03c42c581dd035a02b63e8885d1a1a1c4c0d8854e80db235c293800f115d01ae03681bb00d622ec46b85cb01e2162c29280ad0ad62032056c00f03ba235c29281bb115e02a446989df0a3a02b438584fb0ca622847fc85331c7102b6292851d23563d1a054c4a70a6e13bc3ff406d802a224c03580a902fa235c29282931176172c299820100da02b400788af149618dc64140ad81e209448cf832c815301ac45d88d70b9603c4054880d0a4a0482054c8d7001e22bc29380f10fa20cb2037c0ad015202c405e818900de20fc0ac80c504a2035c095808501260de400c8ecd1d6207340e98ec2818b01bc41f80a9017a0624058880d115e235c2e580f10b1604ec27e406f815202f40c480ad002a224c037845f052614cc731837b125e124a037c047017a231405488af0162203446b80f10ede0944037832c817b115c2e88015112617fc05e829318f102f671680b10152056441f88af101a03c42c588d70a4e172c2ea865518ee18dc88581151176030c1e493cd060a09a2058c8d7015222bc29380ad002a224c2ff846302aa02c407183cb11b620fc05e83c9018a4e94535830106ca11ac27480e6818b03c441f88d701d606b40fa93810d360ab44a68828817b03c400a8893052a235c29385cb11764a6c03380eb0cd24e040d640b1815222bc05688d7002a224c07888c5031202c445d80bd018a234c1a480cb00a620fc0ee8309044206047a680a11ebd03161de815508c60a5466681630e0e1c2c23586d10cc238dc20a8244817b231405888bb0152062400a889302aa118c14a88af11ae02f439f846b0dde1d4446d40bd860a40ec7fc929b251a1b12058c0a903120054449815508c60a5445784fd060a3fe436286d9016203ac09180d104ae08da058c0a90312231400a88930bfe110423581868153235c00a8893015a02a4007883f0a52055414a85ff055214c44ed8579118a312c26488bb060a121405891f281530cb405480bd107e235c294919f01e102f60548461002a224c1498535017a035c53b80151126203446280ef1cc6429c64c40bd8a6a00544498293101a02b42ff814b2712429c46280ef125e0baa058c415096902b6058904b015902c60be8081810203c2056c0f111ae14942c5836711b5020629d81ac80d7235c0788069907e06b44898828802b236c1968829053a03c41188e13107e01a44578015101a21a481b914d02fa234c354906f1c76413445d40698a5603c42c5811280cf16242ea40658162095a023c04700ca18bc023858f0ee1019604080690e5201ac42a8729017a193403380650a5602b43c38955022a030c3ee81c50fad02f68a580470b0e0d9c3b840ad801e1f5a035c5cb0a4a496c02340698e5202b4382806900d630a483787a90f6e1e7490f87ba815b1ca431f80ac81731ca42c38ce2815b02b442a40818e52020405c87290102215205cc7290c7e02b687f87c6810318fc04087b721fe1f2a040c04700d601a43a081c0808f02043b180ad008e1d6a056c759017202b407840b9830203c2056c58b0446019403481390ace0352023c0c5017a019c035806501ca1f9c3c580470fc21cdc37186550231011e05c80c901ca1fac2fd80bd015a011a072c0c90ed2031407a870d0cd202040338069020603943e74103818a1e7c07a870b0cc2040c318806700d6110c2ac85250e7103d6062806b00d203d4614810380ce01ac3f1873708821f74235800109e103d637186690102019c03480f5022e1f4a07ac06b00d230a2023c45f008d032605e80f50f161e1c05e80c501921e0207ac0f50ee103260358d74818b03143e580c5017a1e2c06280b90206042c3f5842d01860322085c0c500ce01943f0810b0d3a191408cc9550f6d042e062810a82070314081873d0c964484085410381021f52062c0bd00d601a408180f50f0e031408c40f580ce01ac03480f50e7a1944325863d224230a408bcc630f8d03d6040806700d21ef43e9852501e9040e0818116823302f4040806700d21de4631877a820701ac0348c290e1a19a408c808102050466035806918521c34334806718c606b208bc0b902ce1fa205ec081017a046408b875a823302f43d287bd00ce01a408d4117822e04643af411b8f5a) (ReplayFast.packedGroup 6 0x229a033c83700760dfc4618023114e231c29385cb0b16019c09f86cb053e0232033c5cb1166149c03386690cca00ec03881ac811b01844324071852e0a74057816c80df0a740ef40478a5a011c432406180e220dc037806b00760a24231859f1e760a5c470800f118e02340b9829d22ca0b9c27f80610a7a1a92046c1dd00d601bc213806b118e17242cf85fb0b1616f4274912280df01c441b88c700ea014c01d800f0b92162c453808d0a5601ba05acc2703123f4a03ac0b700d501c646381dd030221a40d6406b80d6231c3a78ae3229601c42c3923706cd01c603588c70076003c02c817d0e9e03c4974806b118e1d3c571872f0c2e00ec007807101da2fd2038c06b118e1d3c571872f0c2e142c5c3406f89f6448a035cb891856281c56e924f00d62fdc4638539015901ae01d800f14de30ac5c481a315b900ee0de803b01e2222c035807100de01d4029858b03ba13ec910912280e303e403f87290b0e01c4483897480e302d403f80710e52161c4838c0c80e3137405e806b23aa01c420d817d00a6016401b91a7213d03e601d890e817b231c10a803b155a02f4544829f0652269205ecb0d022502d607880b5017a4e741e6874f1b9610542d7872f0c2e231c46180ed8a720ffa05ec05902fa229c3a7812a816b02d402c817d0e9e06c408140b58b5201aa051c74f05c23d9c7f6406b8076222c07888bf100a231c0a3858b0b9201ac05a80a3017a061a051c58b0b9201ac5c48a350146475c57c800116ed02f62958525053a2f8405e866f14de06ec5fb40bd8e9e30aa05ac147016a148c2928b8704620a740ba868502fa453c46040b58b1617240a381870c1a1aa407c89c881470a7c2e4814701da474a01dc03b036e0054051807f0e523f74483403b837e02d40db8015118e1724051807f0e5248dc01d81a0816b02f40db8015118e1724051807f22963f7407080b518c22b0a05ac1b7002a02f4070805902fa231c2c780a309ba02d205ec0bd036e3f74051801500fe1ca44838c24807706dc00a88c70b1e028c26e80b502fa00ec02c40bd837e120c0db8015118e172405184dd0382014c20e810f022202f40518001106d07060db8015014601fc3948fdd0226241c296852b0146070400092ba838306dc05e8014837f06dc00a88c70b1e172405184dd161a31f20dbc1b701e206b44598805244208c49bb81bd8a4a230a0dbccb30145068e4898a068147068c0518add166e3f740db8a6f0a5a281c90f904b06ce231a0dbc8c70346028c0db8bf70a5614cc56e8b37045e3f742e483670c16412c3488617140e090c0be8c2b1a4a234c84a84e90a1506de0d180a312ee2b740dd81b7118d06ee06180cd038a303a0dbc5c90346028c59b8add085e30aa051c0f1118e163c2e481a31fba028c0dd84f913da0bf463040a3814606dc46380e10e9e163c2e48c7d0a4a02f2051c1b7118e163c2e4874f037611940e2831d273a0f3406183f1082a1e6429280f101462cd20ddc05902fa31f42958ac327222c720dcc533135a0b141cf41b78e9e231c2e488370a5a068c7ee9134836314b42958a548347231c00984231ad2014c20a81bd100a22cc432844503ba08bc2e493490a8617b43438689060a148c31c865d0c560f84460856909ea14f494e41a19caa3032045c4a90115062e45a913101e1062629e8c2c830f0a743654185899a0da20c1c18d01fe16ec75f4175a5ca23ec3a9416d853a0fa2023c58b18a2011a096c5070259001e049800682c70a5415440518e9e10648eb805082830a640a041158b0e18342e985cb022a21520afc41b1471056e2968525146d0566586860c829f29843bf414d82fa18340a5cb0d0a7605ca09dc1dd24123e6a034cd5d00d207bc7354139a122060c01d4135808a106484c403b8a62069c232831d007504c619980f0825714ac0814127961a3664539404f809e329a05cc0b900fd03be07782aa824314b4145411da07a15b4640411ba0de450c06184690c7e0a54246871d02aa0e4439883e881c311840708e62822701fc39484dd0b0e18348c58f8a80ff047408d84dd0b5e10542d482e102fa047400084dd15c6044c510807f0205044e1878949061e15742c381131c5d046e08e800109ba16bc20a8ae3023629d4170852d02fa040c00d411b89ba16bc20e8121023a000426e85af082a0c3c2ae8ae30b0e0534170810d17aa05f4528811b157d048626e832f061d03be0ec80ee823b1374571830f0b2216bc46a86150f09046e089816482330ad44c54117a402187208ac4dd0205044e825914b0636090a085c17d020708e42ae85672235011e023813081eb011c0fb40ef808e4522075cf591f75039e7df88751f8902b6295858b015903962c584fb01a103560c0834681a308849b640cb912e19ca064c5bb0f1e17a403940c5829e3eaa05ecc2512ea475c60640b58b561ca483780bd049228c405a40bd8b561ca4837853b126601c45bb40b58e9e16ac394906f0a762e1c4388b6a815f17940ef408589de248a038c0cd0492085466e406d83d237a2035c52d028e4302034cd5d0c86075c7a5404181363f4201bc54b00b1005601b88af11ae149c2e580f10b16183430587130c6e18f446d89df24e6153c274801506ca35dc5258c290a320c140ea84a526be20fa00ac8d70b9601bc4668037115e149c078858b0c1a)) (q (ReplayFast.packedGroup 6 0x4114586805f019a012202fc907183d010e3a7805902fa010c02f807f0e5241bc03a872522aa052c1a040758086115c2e880831cc6017c03f872f0c2e01640be800703ba01d4295895b00a6079c5e781331795020e003923d00be01fc394805902fa045202fc04308ae17444878e6300b2422c34c404380b205f400381dd2442017c021852b0106348454940838a56020a021cb250086301a041c74f047101d603f872920de3e3202fc07f0e52001c2c3805f120e301a02fc52b0225012e19d8052804748f4089401f8a6e2442003c01f000e1d3c571872920de07748c5815b161a4c2c04191070a4a24f200fc01f01c201640be874f15c61ca4837814b2315007e3a7858f0b9231f4003874f15c61ccc33687290c7e41bc586852500ea007c0118083128a2222011c1730b522df200fc74f15c61ccc33680070a4a01d458685330e5241bc2c7820d019a413402980b31c0a05cc5aa919902fa08b40048a950b4e243c0a0805e800f077400f804b0162014c003805902fa1d3c05a80bd10aa02e4974841b00462df205ec05902fa2b8c39786170582142c55492e9169502e602c817d0e9e2154974929916a902d602c817d0e9e2b8c394906f029502c60258007121e007c02c85a7000e16944ad842503b60de426084bb06061a5447a404b803e077452d912c803f1d3c571872f0c2e077400f82210a5a154a00fc04b020e003c00f874f15c61ca40ee85a7016217fc14a815505c628dc42a92e90236247a058c0170e9e2b8c3939005121e02c49208a3d017236740ad40b18162243c12580170e9e2b8c394847708ea02d416082af0a4a1e8c50b821d10ba03ba05ac0b10be21d3c571872f0c2e0d542a840b18e9e2b8c39390050b1e32341aa91dd1479012e298831703220ecc047913c803f17443a78ae30e4e4014394906f03ba14c400f890f0d56012c2c78c8d267219c447b404b91fe21549858938803f007c1d98531062e064423f84250122126a00fc5a7003e249c48a8321009612e4734404b8a6213142b982f90c75007e29884570ba2169c5f782a10d560a0c39a817d0ba21d3c571872f0c2e1ca483783cf0b4a1c3c813804b003e12ec23c822d04862c349398854815f02bc04683150036169433180a2811b0c5404640af88b24e9c04680af00b2422c1e5920108b217449d3861d003502be02c92010ba202bc00d873521161872057c05924020f2422c83190d420fda051c5a705b9013e0278058811b000400d40838a7605f4051805880f304d4093407591da262449c86af129501c603c801680d7114400b40478b0e18348c5931a808b092c4ee829a800f118c2ff81551cc6038c1ac8007011e0db41b5804503e2273c178404588c617fc0718359011e398c2bc8ddb008a004c2dd8088808b003c02c80b08083059c00b40319a820d74029401f81ce014a00dc00b063e006c00580450e6a007c27e83231569007e02280310082007a022c5a704fe243c018800b00a606e41dd8045098225ca022c3bb0e9e3f42018c01b0016169c029831d08ca1d3c84880310a2a0f9c13f80892386141c073401f801605f4078874f0b5e1ca48378d99008e19641198c7c8037008c078801b14b6002c3a7810a80370c74298800b02fa014c094831d0772003c10d801f003621ec9c8891b1681007e00f91550751007e093841d0089002e02c801f0016013e0d386090eb9002e02c801f001e1d3c029800b02be053a005c90f052a016429886ab02aa29dc2bd85710af215f42ec83ab00162a9a016c0530836275c1c2401f80b2007c71d89310eb9007e02c85310e9e169c02991b3060a007c016804f0b96106c2d786b90e51013e029874f0b4e016429891b3060a007c01685cb0b0e013c24a8b30809f014c3a785a700b214c48d98305003e2434016c90f00b21d3c42a92150b561ca4837802d165a27ec60f921f14c603840af88b50de21a4c00b846b199216841e79084805b1d3c90a85ab0e4e1a3439786330e521b3c20d8143124a23b411783df07ca24141e083bf019e0d2c0bf81a501e9007e3a785a70a0e2d0c19884a5009e21542d5872f0e4e18e4346801f005a050c492898911da260c94e90570be244fa016cb2d13f6306c4ec929c803f169c283805308360374016801f13f5013e3a78b431239013622d8016808f158c2c7859304862a4a020c58700a610744f48839115217242c782fd02c900b601685a704fe010201dc59f0b7d00e60268fc4802f011c4458039002e077201cc03910c9005e00b803b06fe01d403580130072014c1dd80f109f6013c2dd8d8701ca20dc29987fb033e4a94460404f80d617f401c81850ce6230201dc0d300d5005e0358013084e01d403585fd002600ec14a804f00e211a4154800f0a622fbc04485bb075a005c39a807b087d01c65b585cf00ea014c0358013009e2b0c1dd8039163a27b427d80e514aa14cc0a487fb033a2fcc07f818d0b763e12027c08300d500e601d806b00ea01c401c82950bfa0aa413b808d0776279c078858b009e13346b284e9118e125405a404f807601ac03a80710072359427482770bfa004c20a8295055213fc5f98ad9170a14ac2c585cf009e308c046c2f101260d6201cc2b70072018a038c0471115019e14b81f2808f011c07840618b760b7a023c8c700ce20dc030804680cf00ec0e88067001e) (q (ReplayFast.packedGroup 6 0xa4c63c852b009a2292029c0151ad2077406380f1019a039400a805b00024ee400984270316005c31285fd0b3a16fc274803701e2162c20a806101c21bb43fa846f0a6646e402686c11002014c07540e5802a016c00080c72772004c213818b002e189407880cd0bfa16742df84e9006e105418688010a62018407086ed0fea11bc07240c7802a17f42ce85bf0023004c02d800101ae10540088204817f026c76d40a79aae0052008c09f002a355c00882b901420722008c015077600441b08393072e016c2cf8d6501360adc1d080a1097209ac2c281cb014e02fc07e40a7802a13a402d80f10b16000426084b900d2058451288ff1202149424b896d11f9004604d8011002f25b400a4011802a03bc04a83bb00b6004c2fe853107460d9405083530392004415c81cb032a029c264857f027a1c6c2008016814f00540e4829900b617f41a980011bba1cd405380fd1c82031c47f81eb120103be0508756818f31044b580c681db280c72380b11b2d016e0a8805a818701d41e99174814b49c4146819b004e0d440ee405b802a17f414a82e9013200542fe829505d2030c02d80930002004c076903b1a120292076c015052a17f4174805b01420402061c0151ad200542fe829508d203b41544071802a17f403840538a56183435e871300a606bc24340bd89de060a030c08901363542021c0150052359400085fd0cce0b6c64882d500b60774021939500f202f49dc4043835a005401482db1aca000406b91b903ba199c02d804300c2005410480010026105415d80f100f208846d68ef7106a19f42a280c280c33b9c0da8da880b735a400a4043835605c47688da51d963b040d982871d5e3a0c39a80fc806b4e5498493b70c8e016c0784029802a35a400a80430bba359407782df00c200a4248808d08fa025492280350755018600080d700c20caa077c0150bfa026404b814481db238404440e7815e3f02072c04d2371038e07180e51bfe028c7ed40e5810602c470040e39fb237f419e8fd68073009c01c9025014202ba070c58b01a103766fb8fbd01623f0a06ac1810cee0352069c29500a217aa05cc4cf1bf502be7e880af1be9029e05c8ed6807f3a9c75485471d31000600a859d084600041a784230026000413c81f8800300540fe842301a6029c01f800109fa0eec0184001802a108c06981fd007e1ab400080130456029c191831309820ddc1b7861c81a7005421185a50b7a175c2f085c3241d033e18680ce8023422c00840cf80fe47ca05ac0b51f91031e2868982818704742b2911c8173369c0588ed8800f435c05c8006817b0b9414993b704423e8c15281ac800f034c0034061800e4c24009808900f2018205cc0c3002a109c1c340b59f9e10e478a40b388c21e0a035c04900d5014e1a5805281630ce402940af867e014a051c34300a5023619b805281170d140294083866a014a03fc41700a501e627d805280eb10d4082401788a6005a02fc449002d016623f801680a3117400b404f88ae005a024c3cf002d010e2e88016807b17741be403781ae237a016c30523e5008e79485bb1e69007e0e7805280371acc0294007800e094200ac00700290046298831102d5002e11082251475001e003800b003612b40d3817d0022455400085a300fe1ca483785870cc604c400b80490c2a45ac029401b801602bc00b80110016006c027817d0b4e007c18a812c803f01fc394906f2296161c0a58f408037004400580010016006c051800b0ba2004439a908b022d006e00f801b0022008c00d81390015007e910801100fe1ca4837800b0e9e028c0be82f7005a28c4059401b8022000400540118016006c008801f1686002c00d831500b205f452d805e803f002c00d831500a20162005c0f1007a007c01b80430a66002c0be874f0a4a040a021c533001605f43a7921510aa16ac394906f02064e441248b2d046603340078924801703dc0054037807a007c003804300ea12b401b4075801621540be874f00f2040a021c5cb003e12b401e80070e9e14941678043006f00dc028c19902d21382021c5a717b6495200fc03d000e1d3c8aa801f00861a9c3724043803e136c003874f0b0e003c02184e50e52241c4c180511861007e26d9155007a001c3a781dd003e003c02184e50e5224d442a807510f62cf46948c36803f2d0c041801f14fe28b46948a36810745545a1874f128501d63a784e50e4e1a345a1841923a2475c06780c7124a260c2868d99031a08bc0bf808b01e9007e00f84f31505017e3a78c7d02062bb2021c74f09ca1cbc31c89d9007a1d3c0ee85a701ae09fc771862522c24ee429f9394807b010c003807f0e5241bc3a7805f010601d420a815f0832014c098887b007a0434120904d07ba25ec8d1897c810701fc394804300be41bc2c3890716fa45848a1407580fe1ca4021805f0e9e161c0a1807522aa4114306407580fe1ca4021805f23260b3c8b0405fa2aa161c0ac4047803a1b52021d1550086011a024d21b0c19011e03f87290b0e29843064043a2aa01fc394906f0b0e003c0a68058805b01640be814a800f010c2d48007008e486c02181dd0b0e00b4394906f0c1a159c2e58a7f245a2bb2016c74f00fe13942d585af23321574016404780860384487807f0e521d3c023804301c2243c03f872920de0234003800f0b0e) (ReplayFast.packedGroup 6 0x1c208804904c6101403a819501f2036405a85df0bc2178c050809524a207ec0348a2511fe23cc068890101f623da018c033003200840168a6501c2007438c80cf24be1614000800702f603640248075007602840458093006204a421e810901e206b4057880b01f6203a01dc1cb017601f40944033803200840168a6501c2007406784e902fa05a426088f5006609b2012c019004200b453280e1008a033c92f802521ca05dc8139252804b00b4000811701ca13a4003857f0076126408680b317ce126c2f29271012a0094264817d006500ee00084050076123c230807a807700b408b80070032007400080d903ba03c402280cf1136332c026807509d203f401d829101420254938830701da00cc0c087f4809b03940278059093100ce04580f103ba06b4095804d0066017c05880c480770edc07e402d8076007406a802c8077000407280070122031c05083b7025249c40718121020a042c01d830d0442013201dc03b022a2c92048c4ab00f749c401840458086011202fc0830146379a026cde51f4a0cf47d34045832e013407b402d81d2104200dc58301de178c2f085d70246049404a807b05fe00c2003c097013e006c022809f012e00c400084bf0032007438c92710122001c01080d50822017c5328585017a00b4024405f803a03a2022c043013e025c0188001097e130400c801d0e3249c40488007013a0084072902308c212640ca80210032017c02280e1261901160cf804d04f9001e00381188017001c005403b800e011200ac03b002904b6003862880db01b400a40cb81960052064c0c90029031606280148257001c109412982920052093d02f002904860038796823b001c3d7411b8b36005208bc5c1002903060608014822b001c4ee4113800e2e6a088c289002903ce0798014821f001c828410d8b5a0052085c0071445041e0038dc6820b001c4ea4103800e4d6207ed35d002903e6675801481ef408400a40f588520052077c5bd002903ae2db801481cb17ec00a40e18b3e005206ac59d0029034e003888881a3001c47c40cf800e0ad2063c007056102f60038156816f001c44340af800e1ff2055c0071119029600388908133001c44a408f800e223a045c007045501de2dd801480e3001c417405b800e28ea029c5b5002901360038278802303c40268011100501362e481dd0052001c444858b00f2004c06888a5001e20d2020d1650029008e00a80b700463f347e0833d010637d46528fba8047001c00a80410046355c0ab4023802a0104026805309fe025c011809d0d92066c09d40539f7601047e8808b012e37d2026c041012e37d40ee804d1fa206d404e8f9a809b01040118297098212fc048809d04050106003800100823b6c0788d4d1a9e01345cd805309d20774891852522bd014e7e8807903b901360268e7b009a039c00a80011aa216d426080231d2a0292026c04102020054047800320fe29ec04c80bb0045010e27f8014808335447e08041006e363c0804037806e095a020cd8f015d00de00a85b304a500b60ca8d488047001c1098076803f005420a801f09d216ec011895d01623c9a015c52b019d00a605b8014802f3fbc7fb833d1c31004e03c852b224500460ee8015016e01e400980110b9a421c45e84951171004e0038889116a010c03c80aa8023010400a4007802a001c000801104ee03c42c581dd10c600ac452852b002600b430385ed0d22031c45c8d250a66005c45b4013802a000400380110056229413b886303ba004c2dd802901e217f401b817d030220d445c86bf051a01441f188b6806f03c4000800700562294295805a8057005400980110b7600a42fe8163002a14c40088277000e000443181dd01e2162c01b804d0b9a0a1441a802b02fa477c33285d50087149445c4037802a004c00885bb0052010a003d155000d00b601681dd0b9603c40009161107a0354405402d802a00440ee800101ae172c00985bb0a66005c8b088d109de328a003c015002209dc00985bb01e2000401b8007019a077402980d30a66005c0cf802d272a20043c8880909de3e141dd834d09864584252853704e100b6069853300a601c401680e1060a28bc05e40e1802a004413b88610a66005c455859901e208bc1de8013082a15bc25388ac805b0054069853300e2004c20a852b005a02f600a8533002600442dd80f1017a132a069c05303ba03c406980df824206b2069c833035a077407880ad25aa20f2029c015002200dc0ee80130b7600a42fe805302c6031e00a8001002209dc0789395050a4eda029c03700a603c401580bd82fa016e3e881ac80a70004078852d0a4a014c15f915e80a7005400980110b7600a400085fd02c64eda01bc015002209dc01b852d0a4a014c51680150a46004c00885bb005203c420a85fd01be034c52d804d00873244527804280a700540088001002616ec01485232372105407885250a56014c06f805101ae013413b92a1002e067460080bd13e1014e00a80f100261054029804d1a2e1b5c332824902fa00ae00a8011002616ec2fe86b10055014e00a801104ee2c8201bc0150026105408e80f0802f005400882770ff5004600a85fd0b3a16fc6b48011002a014c000805b006e005c078858b002610542fe80072612062c31293b91ad201e43aa86570dda20d4030849708de)))) (q (q (ReplayFast.packedGroup 5 0x89498d921d0206003c45880290025005e078884101be077200ac0010b92004484381dd005201e48918a610022005400080f11172232c00b8a2f001e035c05e9161021e3a9c287802900fd005e00485330b9201bc0d640158002172484385390a4a0774014807925bd0046008809901e206b40ee8001002a02dc0078113233e149405240158b9202b429c80a480230004038852d0132172484380f10baa19940ee81810101000e0648002801b03ac001400b80ee000a003c0111179001629b80848007029c06780050112000c0058017001a099c2568017026e001a006c01701c20034273400b8006033c021801701c243ac13740058006005c07084ad0086137c0654003803a001400080151b4e007c001800701ea00640028017002a369c00380f50496027c1dd8db906fe11a40058df1071a0e5c0108d9b005e36ca005c005013e36e400380f5002a0eec64b80a11bc237ec1058df3075e000c6658027010e033c176800b1bde04bc35d4019820213040734015802e000c00080471961000e002800701ea005c00e8df3003200546fc80e70bc2178c046809f077602e46f88db9025a0e5c001806502490066002801d1b9237cc02a8089000e03d400080530036035c9438037020200641dd8e95039a02840678ddf1bc237ec6f7872102ba074c1d7812f057a18149b1805b0a2e02a200dc01d000a00046d3801b003f1d546fd401b800a007400380f500460eec05088e902563782002c02303ba001400b80a1003e001402b800701ea005c07083fd21ca009c80980390352130400d4021802e0384003840100ba01ac061811e803f033c0604019800e040404f801e802f005c0ee861500f2008c04d80a1008637e48128f9f035e29647ae4017800e03d4053801903ba005c00e819f001e009c0638007082a022c0a992e1204a404c08584c1044201b400dcf9901623e5a00cc3bb0045005e00080a7003203cc003841500f2006c9ca818b0046018405080f1022608947cf8ba51a56014c0218809006a03fc00b819c803703cc06b80791dc2010c05f8da700460284764819f043d006605380d7017a4c240838e9a800f03cc08d8019000e066a00cc0f30036007400c80dc803b026c011401b994a006c09384c104f9006e0508022803300646f980a31f710066041833d1be1005e010801d0d9223d40948535017600241cc85ea800f001c00c8062800f008401280cf24be01140258007003a006400080d5008219040b4816f204e23d4024808b00ea006c06d802d035601e43aa8016805b041c984803e804b01140168031199e00cc00c802114ca038400e8719019e497c2c28001004a) (ReplayFast.packedGroup 3 0xc003807f0032233a001c53300520044001801b0032203a00dc4cd0222064c289401583ba001400b80f10b1600040068011001600a400a8019101e233c45e800f007a1afc458802b00a1006600c9036802b004400584e90a6600a400184d50222089400a880a802f03c40ee858b002213a4112801511b205d40d640158a4a0052002c017108203c400b81dd030214b400280f10d0e090c2b38c76800b185c00288d8802f077429e8017023a05e400cc29d0359005e00884e90a7a1724078858b0cae01c2009c58b002500360068010802b172c29b87168023010400a80110a4a2362008c0010022005400b908703ba)) (q (ReplayFast.packedGroup 2 0xe00680110016001400380290006019c004803d02221afc02880990c6a02aa004c00101a601fc00d80aa800f001c00080f10006034c06680110016001401480d700123bd429e80988013000400680d3019a14cc03f8009015601cc195878d016e14ac186818e800f02bc001c001002e07740028029002a) (q (ReplayFast.packedGroup 1 0x6b400080048013000c008804311aa1724078808f00260772003c00311aa172407881dd011e089400884e90b164db441d40058c9e17da000c0010c49) (ReplayFast.packedGroup 0 0x52004402180f103ba000c04788d5044a001c00488ab001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31479 : (runProg 6 (evenMask 217) (s31479,get4 s31479 0) p31479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4101 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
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
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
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
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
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
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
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
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h40 h46 h56 h64 h72 h76 h84 h87 h90 h93 h99 h107 h114 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u119 := (R (R (R (R (R Z2875 u87 87) u103 103) u117 117) u120 120) u127 127)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s31479 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4740 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1127,(R Z5165 u84 84),Z1127,Z1127⟩,⟨(R u107 Z2222 107),(R Z5743 u117 117),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6852,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z292,(R (R (R Z4824 u12 12) u76 76) u93 93),Z292,Z292⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5313 u90 90) u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6036,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3563,Z7055,Z3563,Z3563⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R Z4936 u127 127),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R u65 Z1704 65),(R Z5429 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u114 Z2695 114),Z6408,(R u114 Z2695 114),(R u114 Z2695 114)⟩,⟨Z3792,Z7293,Z3792,Z3792⟩⟩,⟨⟨Z875,(R Z5041 u127 127),Z875,Z875⟩,⟨Z1931,(R (R Z5550 u93 93) u127 127),Z1931,Z1931⟩,⟨(R u121 Z2962 121),(R Z6673 u40 40),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4091,(R Z7614 u99 99),Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u56 Z1195 56),(R (R Z5207 u90 90) u127 127),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u107 Z2270 107),(R Z5788 u127 127),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3352,Z6887,Z3352,Z3352⟩⟩,⟨⟨(R u72 (R u71 Z370 71) 72),(R (R Z4847 u12 12) u76 76),(R u72 (R u71 Z370 71) 72),(R u72 (R u71 Z370 71) 72)⟩,⟨Z1562,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1562,Z1562⟩,⟨Z2505,Z6136,Z2505,Z2505⟩,⟨Z3610,(R Z7075 u99 99),Z3610,Z3610⟩⟩,⟨⟨Z700,Z4959,Z700,Z700⟩,⟨(R u114 Z1757 114),(R Z5460 u117 117),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2745,Z6472,Z2745,Z2745⟩,⟨Z3837,(R Z7413 u28 28),Z3837,Z3837⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5077 u84 84) u90 90),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1974,Z5591,Z1974,Z1974⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6734,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,⟨(R Z4199 u93 93),(R (R Z7696 u28 28) u119 119),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4783 u12 12) u76 76) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1296,(R Z5246 u127 127),Z1296,Z1296⟩,⟨(R Z2319 u46 46),(R (R Z5871 u117 117) u127 127),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3428,(R Z6922 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z436,(R (R Z4878 u12 12) u76 76),Z436,Z436⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5363 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u114 Z2602 114),Z6244,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3658,Z7107,Z3658,Z3658⟩⟩,⟨⟨Z761,Z4980,Z761,Z761⟩,⟨Z1832,(R Z5493 u127 127),Z1832,Z1832⟩,⟨Z2839,(R Z6532 u119 119),Z2839,Z2839⟩,⟨Z3877,Z7499,Z3877,Z3877⟩⟩,⟨⟨Z1041,(R (R Z5101 u84 84) u127 127),Z1041,Z1041⟩,⟨(R u57 Z2093 57),(R Z5631 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3120 u122 122),Z6791,(R Z3120 u122 122),(R Z3120 u122 122)⟩,⟨(R Z4383 u93 93),(R (R (R Z7749 u28 28) u40 40) u99 99),(R Z4383 u93 93),(R Z4383 u93 93)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R (R Z4802 u12 12) u76 76),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1373,Z5270,Z1373,Z1373⟩,⟨(R u126 Z2388 126),Z5984,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3498,(R Z6954 u40 40),Z3498,Z3498⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4907 u84 84) u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1654,(R Z5398 u90 90),Z1654,Z1654⟩,⟨(R (R Z2662 u99 99) u119 119),Z6316,(R (R Z2662 u99 99) u119 119),(R (R Z2662 u99 99) u119 119)⟩,⟨Z3739,(R Z7135 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u1 Z821 1),Z5007,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1869 u99 99),(R Z5525 u93 93),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u57 Z2940 57),Z6592,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z3997 u12 12) u76 76),(R Z7566 u119 119),(R (R Z3997 u12 12) u76 76),(R (R Z3997 u12 12) u76 76)⟩⟩,⟨⟨(R Z1100 u30 30),(R (R Z5126 u84 84) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2159 u46 46),(R Z5689 u117 117),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3202 126),(R Z6829 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩,⟨(R Z4587 u127 127),(R Z7801 u99 99),(R Z4587 u127 127),(R Z4587 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4746 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1137 7),(R (R Z5171 u84 84) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 (R Z2236 u99 99) 107),(R Z5752 u127 127),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨Z3320,Z6859,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4828 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1464,(R Z5319 u90 90),Z1464,Z1464⟩,⟨(R (R Z2477 u46 46) u64 64),Z6052,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3569,Z7060,Z3569,Z3569⟩⟩,⟨⟨Z653,(R Z4941 u90 90),Z653,Z653⟩,⟨Z1723,Z5435,Z1723,Z1723⟩,⟨Z2720,Z6420,Z2720,Z2720⟩,⟨Z3806,Z7299,Z3806,Z3806⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5053 u117 117) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1949 u46 46),(R Z5564 u93 93),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6684 u40 40),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨Z4115,(R Z7632 u119 119),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u72 Z1222 72),Z5211,(R u72 Z1222 72),(R u72 Z1222 72)⟩,⟨(R u107 Z2276 107),(R Z5831 u127 127),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3372,(R Z6891 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4852 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1569,(R Z5341 u90 90),Z1569,Z1569⟩,⟨(R u57 Z2521 57),Z6180,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3615,(R Z7081 u119 119),Z3615,Z3615⟩⟩,⟨⟨Z704,(R Z4965 u127 127),Z704,Z704⟩,⟨(R Z1787 u43 43),Z5466,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u62 Z2781 62),(R Z6492 u119 119),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3859,(R (R Z7446 u28 28) u99 99),Z3859,Z3859⟩⟩,⟨⟨Z976,(R (R Z5083 u84 84) u90 90),Z976,Z976⟩,⟨(R u7 Z1992 7),Z5601,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3092 u64 64),Z6739,(R Z3092 u64 64),(R Z3092 u64 64)⟩,⟨(R Z4251 u127 127),(R Z7714 u99 99),(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4787 u12 12) u76 76) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5251,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2332,Z5906,Z2332,Z2332⟩,⟨Z3446,(R Z6927 u40 40),Z3446,Z3446⟩⟩,⟨⟨Z457,(R (R Z4884 u12 12) u76 76),Z457,Z457⟩,⟨Z1637,(R Z5371 u90 90),Z1637,Z1637⟩,⟨(R (R u114 Z2611 114) u122 122),Z6260,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3675,(R Z7118 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),Z4986,(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨(R Z1839 u40 40),(R Z5509 u93 93),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u56 Z2891 56),(R (R Z6544 u28 28) u99 99),(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨Z3881,Z7508,Z3881,Z3881⟩⟩,⟨⟨Z1049,(R (R Z5107 u84 84) u93 93),Z1049,Z1049⟩,⟨(R u121 Z2115 121),Z5645,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6796 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,⟨(R Z4415 u93 93),(R (R Z7754 u28 28) u40 40),(R Z4415 u93 93),(R Z4415 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4808 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1384,Z5285,Z1384,Z1384⟩,⟨(R u126 Z2394 126),Z6000,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3505,Z6978,Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z4914 u84 84),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1658,(R (R Z5411 u90 90) u127 127),Z1658,Z1658⟩,⟨Z2666,Z6340,Z2666,Z2666⟩,⟨Z3756,(R Z7147 u40 40),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z840 65),Z5013,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,(R Z5532 u93 93),Z1879,Z1879⟩,⟨(R u57 Z2945 57),Z6616,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4023 u12 12) u76 76),(R Z7588 u28 28),(R (R Z4023 u12 12) u76 76),(R (R Z4023 u12 12) u76 76)⟩⟩,⟨⟨Z1105,(R (R Z5134 u84 84) u117 117),Z1105,Z1105⟩,⟨Z2171,(R (R Z5704 u117 117) u127 127),Z2171,Z2171⟩,⟨(R u126 Z3209 126),Z6835,(R u126 Z3209 126),(R u126 Z3209 126)⟩,⟨(R Z4659 u117 117),(R (R Z7825 u40 40) u99 99),(R Z4659 u117 117),(R Z4659 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1145 7),(R (R Z5188 u84 84) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 (R Z2240 u99 99) 107),(R Z5767 u127 127),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨Z3326,(R Z6867 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u72 (R u71 Z362 71) 72),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u72 (R u71 Z362 71) 72),(R u72 (R u71 Z362 71) 72)⟩,⟨(R Z1472 u30 30),(R Z5325 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2485,(R Z6076 u99 99),Z2485,Z2485⟩,⟨Z3575,Z7066,Z3575,Z3575⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4950 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u114 Z1744 114),(R Z5442 u127 127),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2729,Z6436,Z2729,Z2729⟩,⟨Z3826,Z7305,Z3826,Z3826⟩⟩,⟨⟨Z940,(R Z5062 u84 84),Z940,Z940⟩,⟨Z1957,(R Z5570 u93 93),Z1957,Z1957⟩,⟨(R u57 Z3020 57),(R Z6711 u119 119),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4129 u84 84),(R Z7650 u28 28),(R Z4129 u84 84),(R Z4129 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4772 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 Z1242 57),(R Z5222 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2285,(R Z5843 u117 117),Z2285,Z2285⟩,⟨Z3384,Z6895,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),(R Z5347 u90 90),(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6200,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3620,Z7089,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z714 7),(R Z4969 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1791 u43 43),(R Z5472 u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6504,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,⟨Z3863,(R Z7461 u99 99),Z3863,Z3863⟩⟩,⟨⟨Z983,(R Z5089 u84 84),Z983,Z983⟩,⟨(R u7 Z1997 7),Z5609,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3102,Z6749,Z3102,Z3102⟩,⟨(R Z4275 u90 90),(R (R Z7736 u28 28) u40 40),(R Z4275 u90 90),(R Z4275 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1359,(R Z5257 u127 127),Z1359,Z1359⟩,⟨Z2342,(R Z5950 u119 119),Z2342,Z2342⟩,⟨Z3455,(R Z6936 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z473,(R (R (R Z4894 u12 12) u76 76) u117 117),Z473,Z473⟩,⟨Z1642,(R Z5377 u90 90),Z1642,Z1642⟩,⟨Z2620,(R Z6276 u40 40),Z2620,Z2620⟩,⟨Z3710,Z7126,Z3710,Z3710⟩⟩,⟨⟨(R u72 Z798 72),Z4991,(R u72 Z798 72),(R u72 Z798 72)⟩,⟨Z1859,(R Z5514 u93 93),Z1859,Z1859⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R Z6552 u28 28) u40 40),(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,⟨Z3885,(R Z7517 u40 40),Z3885,Z3885⟩⟩,⟨⟨Z1076,(R (R Z5113 u84 84) u93 93),Z1076,Z1076⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5652 u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6808 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨Z4441,(R (R Z7761 u28 28) u40 40),Z4441,Z4441⟩⟩⟩,⟨⟨⟨Z267,(R (R (R Z4813 u12 12) u76 76) u93 93),Z267,Z267⟩,⟨Z1391,(R Z5294 u117 117),Z1391,Z1391⟩,⟨Z2405,(R Z6012 u40 40),Z2405,Z2405⟩,⟨Z3522,(R (R Z6994 u28 28) u99 99),Z3522,Z3522⟩⟩,⟨⟨Z615,(R (R Z4920 u84 84) u127 127),Z615,Z615⟩,⟨(R u1 Z1669 1),(R Z5418 u93 93),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2674,Z6360,Z2674,Z2674⟩,⟨Z3760,Z7161,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z849 65),(R Z5020 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,(R (R Z5538 u93 93) u117 117),Z1897,Z1897⟩,⟨(R u121 Z2954 121),(R (R Z6636 u40 40) u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R (R Z4047 u12 12) u76 76) u127 127),(R (R Z7592 u28 28) u40 40),(R (R (R Z4047 u12 12) u76 76) u127 127),(R (R (R Z4047 u12 12) u76 76) u127 127)⟩⟩,⟨⟨Z1114,(R (R Z5144 u84 84) u117 117),Z1114,Z1114⟩,⟨(R Z2183 u122 122),(R Z5716 u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3231,(R Z6840 u28 28),Z3231,Z3231⟩,⟨(R Z4731 u127 127),(R Z7844 u40 40),(R Z4731 u127 127),(R Z4731 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1182,(R Z5196 u90 90),Z1182,Z1182⟩,⟨Z2254,(R Z5773 u127 127),Z2254,Z2254⟩,⟨Z3337,(R Z6883 u119 119),Z3337,Z3337⟩⟩,⟨⟨(R u72 (R u71 Z366 71) 72),(R (R Z4839 u12 12) u76 76),(R u72 (R u71 Z366 71) 72),(R u72 (R u71 Z366 71) 72)⟩,⟨Z1553,(R (R Z5329 u90 90) u93 93),Z1553,Z1553⟩,⟨Z2501,Z6108,Z2501,Z2501⟩,⟨Z3593,Z7071,Z3593,Z3593⟩⟩,⟨⟨Z679,Z4954,Z679,Z679⟩,⟨(R u114 Z1752 114),Z5452,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2740,(R Z6456 u28 28),Z2740,Z2740⟩,⟨Z3830,(R Z7360 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z5072 u84 84) u127 127),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1968,(R (R Z5582 u93 93) u117 117),Z1968,Z1968⟩,⟨(R u57 Z3033 57),Z6716,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4171 u84 84),(R (R Z7690 u28 28) u99 99),(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4777 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1253 57),(R (R Z5234 u93 93) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2310,(R Z5852 u127 127),Z2310,Z2310⟩,⟨Z3422,Z6899,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R Z5352 u90 90),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R u114 Z2589 114),Z6224,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3645,(R Z7100 u99 99),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4975 u93 93) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,(R Z5487 u127 127),Z1822,Z1822⟩,⟨(R u56 Z2827 56),(R Z6516 u40 40),(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3873,Z7484,Z3873,Z3873⟩⟩,⟨⟨(R Z996 u28 28),(R Z5095 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u72 Z2074 72),Z5615,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z3116,(R Z6783 u28 28),Z3116,Z3116⟩,⟨(R Z4313 u93 93),(R (R Z7741 u28 28) u99 99),(R Z4313 u93 93),(R Z4313 u93 93)⟩⟩⟩,⟨⟨⟨Z157,(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),Z157,Z157⟩,⟨(R Z1365 u28 28),Z5263,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2380 126),Z5968,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3470,(R Z6941 u40 40),Z3470,Z3470⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1649,(R Z5392 u90 90),Z1649,Z1649⟩,⟨Z2635,(R Z6292 u119 119),Z2635,Z2635⟩,⟨Z3733,(R (R Z7130 u28 28) u99 99),Z3733,Z3733⟩⟩,⟨⟨Z811,Z4997,Z811,Z811⟩,⟨Z1864,(R (R Z5520 u93 93) u127 127),Z1864,Z1864⟩,⟨(R u57 Z2936 57),(R Z6576 u99 99),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R (R (R Z3979 u12 12) u76 76) u84 84),(R (R Z7526 u28 28) u40 40),(R (R (R Z3979 u12 12) u76 76) u84 84),(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩,⟨⟨Z1083,(R Z5120 u84 84),Z1083,Z1083⟩,⟨Z2136,(R Z5668 u117 117),Z2136,Z2136⟩,⟨(R u126 Z3197 126),Z6814,(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨Z4547,Z7772,Z4547,Z4547⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),(R (R (R Z4818 u12 12) u76 76) u93 93),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5305,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2423 u43 43),(R Z6028 u119 119),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3531,(R (R Z7000 u28 28) u119 119),Z3531,Z3531⟩⟩,⟨⟨Z625,Z4924,Z625,Z625⟩,⟨(R u1 Z1678 1),(R Z5423 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u56 Z2684 56),Z6380,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3784,Z7184,Z3784,Z3784⟩⟩,⟨⟨(R u65 Z856 65),(R Z5035 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z5544 u93 93),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2958 121),(R Z6656 u40 40),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4067 u93 93),(R (R Z7596 u28 28) u119 119),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩,⟨⟨Z1123,(R Z5152 u84 84),Z1123,Z1123⟩,⟨(R Z2188 u122 122),(R Z5731 u127 127),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z3235 u64 64),(R Z6846 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R (R Z4736 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4741 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1128,(R Z5167 u84 84),Z1128,Z1128⟩,⟨(R u107 Z2225 107),(R Z5746 u127 127),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3317,(R Z6855 u119 119),Z3317,Z3317⟩⟩,⟨⟨Z293,(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127),Z293,Z293⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5314 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2454,Z6040,Z2454,Z2454⟩,⟨Z3564,Z7057,Z3564,Z3564⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z4937 u90 90),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R Z1706 u99 99),(R (R Z5430 u93 93) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2700,(R Z6411 u28 28),Z2700,Z2700⟩,⟨Z3801,Z7294,Z3801,Z3801⟩⟩,⟨⟨(R Z887 u50 50),(R Z5047 u117 117),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1934,(R Z5559 u93 93),Z1934,Z1934⟩,⟨(R u121 Z2963 121),(R Z6675 u40 40),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4093,(R Z7623 u40 40),Z4093,Z4093⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z4761 u12 12) u76 76) u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u56 Z1197 56),(R Z5208 u93 93),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u107 Z2271 107),Z5818,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3353,Z6888,Z3353,Z3353⟩⟩,⟨⟨Z387,(R (R (R Z4848 u12 12) u76 76) u127 127),Z387,Z387⟩,⟨Z1564,(R (R Z5338 u90 90) u93 93),Z1564,Z1564⟩,⟨Z2506,Z6163,Z2506,Z2506⟩,⟨Z3611,(R Z7077 u40 40),Z3611,Z3611⟩⟩,⟨⟨Z701,Z4961,Z701,Z701⟩,⟨(R u114 Z1758 114),Z5462,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2772,(R Z6476 u40 40),Z2772,Z2772⟩,⟨Z3840,(R Z7424 u28 28),Z3840,Z3840⟩⟩,⟨⟨Z971,(R (R Z5078 u84 84) u90 90),Z971,Z971⟩,⟨Z1975,Z5596,Z1975,Z1975⟩,⟨(R u121 Z3059 121),Z6735,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨Z4201,Z7703,Z4201,Z4201⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4784 u12 12) u76 76) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5247,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2320 u46 46),Z5878,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3430,Z6923,Z3430,Z3430⟩⟩,⟨⟨Z440,(R (R (R Z4879 u12 12) u76 76) u117 117),Z440,Z440⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5365 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R u114 Z2607 114) u122 122),Z6248,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3663,Z7112,Z3663,Z3663⟩⟩,⟨⟨Z762,Z4981,Z762,Z762⟩,⟨Z1833,(R Z5502 u127 127),Z1833,Z1833⟩,⟨(R u56 Z2879 56),(R Z6533 u28 28),(R u56 Z2879 56),(R u56 Z2879 56)⟩,⟨Z3878,(R Z7500 u119 119),Z3878,Z3878⟩⟩,⟨⟨Z1044,(R (R Z5102 u84 84) u93 93),Z1044,Z1044⟩,⟨(R u57 Z2100 57),Z5633,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3121 u122 122),Z6793,(R Z3121 u122 122),(R Z3121 u122 122)⟩,⟨(R Z4391 u93 93),(R (R Z7750 u28 28) u99 99),(R Z4391 u93 93),(R Z4391 u93 93)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4803 u12 12) u76 76),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1375,(R Z5273 u117 117),Z1375,Z1375⟩,⟨(R u126 Z2390 126),Z5988,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3500,Z6955,Z3500,Z3500⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4909 u84 84),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1655,(R (R Z5399 u90 90) u117 117),Z1655,Z1655⟩,⟨(R Z2663 u99 99),(R Z6324 u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3741,(R (R Z7136 u28 28) u119 119),Z3741,Z3741⟩⟩,⟨⟨(R u1 Z823 1),(R Z5008 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1870,(R Z5527 u93 93),Z1870,Z1870⟩,⟨(R u57 Z2941 57),(R Z6600 u119 119),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z3999 u12 12) u76 76),(R Z7578 u28 28),(R (R Z3999 u12 12) u76 76),(R (R Z3999 u12 12) u76 76)⟩⟩,⟨⟨(R Z1101 u30 30),(R Z5127 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2161 u46 46),(R Z5692 u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3203 126),Z6830,(R u126 Z3203 126),(R u126 Z3203 126)⟩,⟨(R Z4635 u117 117),(R Z7808 u40 40),(R Z4635 u117 117),(R Z4635 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1139 7),(R Z5173 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 (R Z2237 u99 99) 107),Z5763,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨Z3321,Z6861,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4830 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1469 u30 30),(R Z5320 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6056,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3570,(R Z7061 u99 99),Z3570,Z3570⟩⟩,⟨⟨Z654,(R Z4942 u90 90),Z654,Z654⟩,⟨(R Z1735 u50 50),Z5436,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2722,(R Z6424 u99 99),Z2722,Z2722⟩,⟨Z3808,(R Z7300 u99 99),Z3808,Z3808⟩⟩,⟨⟨Z917,(R Z5056 u127 127),Z917,Z917⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R Z5565 u93 93) u127 127),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6688 u40 40) u119 119),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R Z4119 u127 127),(R Z7633 u28 28),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5215,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2279,(R Z5833 u117 117),Z2279,Z2279⟩,⟨Z3373,Z6892,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4854 u12 12) u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1574,(R Z5342 u90 90),Z1574,Z1574⟩,⟨(R u57 Z2522 57),Z6184,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3616,Z7082,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z707 7),(R Z4966 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1788,Z5468,Z1788,Z1788⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6495 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3860,(R Z7447 u28 28),Z3860,Z3860⟩⟩,⟨⟨Z977,(R (R Z5086 u84 84) u90 90),Z977,Z977⟩,⟨(R u7 Z1993 7),(R Z5604 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6743 u40 40),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,⟨(R (R Z4259 u90 90) u93 93),(R Z7716 u99 99),(R (R Z4259 u90 90) u93 93),(R (R Z4259 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4788 u12 12) u76 76) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1341,Z5253,Z1341,Z1341⟩,⟨Z2334,Z5918,Z2334,Z2334⟩,⟨Z3451,Z6928,Z3451,Z3451⟩⟩,⟨⟨Z458,(R (R (R Z4885 u12 12) u76 76) u117 117),Z458,Z458⟩,⟨Z1638,(R (R Z5372 u90 90) u127 127),Z1638,Z1638⟩,⟨(R (R u114 Z2612 114) u122 122),Z6264,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3677,Z7119,Z3677,Z3677⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R Z4987 u117 117),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨(R Z1844 u40 40),(R Z5510 u93 93),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z6548 u28 28),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,⟨Z3882,(R Z7512 u28 28),Z3882,Z3882⟩⟩,⟨⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R Z5108 u84 84) u93 93),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2117 121),(R Z5646 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6804,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨(R (R Z4419 u93 93) u127 127),(R Z7757 u28 28),(R (R Z4419 u93 93) u127 127),(R (R Z4419 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1388,Z5287,Z1388,Z1388⟩,⟨Z2401,(R Z6004 u99 99),Z2401,Z2401⟩,⟨Z3512,(R Z6982 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z599,(R Z4916 u84 84),Z599,Z599⟩,⟨Z1659,(R (R Z5413 u90 90) u117 117),Z1659,Z1659⟩,⟨(R u56 Z2671 56),(R Z6348 u119 119),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3757,(R (R Z7153 u40 40) u99 99),Z3757,Z3757⟩⟩,⟨⟨(R u65 Z843 65),Z5016,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1885,(R Z5534 u93 93),Z1885,Z1885⟩,⟨(R u57 Z2946 57),Z6620,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4031 u12 12) u76 76),(R Z7589 u28 28),(R (R Z4031 u12 12) u76 76),(R (R Z4031 u12 12) u76 76)⟩⟩,⟨⟨Z1107,(R (R Z5137 u84 84) u127 127),Z1107,Z1107⟩,⟨Z2173,(R Z5707 u127 127),Z2173,Z2173⟩,⟨(R u126 (R Z3210 u122 122) 126),Z6837,(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩,⟨(R Z4671 u127 127),(R (R (R Z7826 u40 40) u99 99) u119 119),(R Z4671 u127 127),(R Z4671 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1146 7),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z5769,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3331,(R Z6874 u40 40),Z3331,Z3331⟩⟩,⟨⟨(R u72 (R u71 Z363 71) 72),(R (R Z4836 u12 12) u76 76),(R u72 (R u71 Z363 71) 72),(R u72 (R u71 Z363 71) 72)⟩,⟨(R u126 Z1541 126),(R (R Z5326 u90 90) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2487,Z6080,Z2487,Z2487⟩,⟨Z3579,(R Z7067 u119 119),Z3579,Z3579⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4951 u90 90) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u114 Z1746 114),Z5443,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2731,Z6440,Z2731,Z2731⟩,⟨Z3827,(R Z7322 u28 28),Z3827,Z3827⟩⟩,⟨⟨Z942,(R Z5068 u84 84),Z942,Z942⟩,⟨Z1961,(R (R Z5571 u93 93) u127 127),Z1961,Z1961⟩,⟨(R u57 Z3022 57),(R Z6712 u119 119),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4131 u84 84),(R (R Z7651 u28 28) u119 119),(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4773 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1244 57),(R Z5224 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2294 u76 76),(R Z5846 u127 127),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3385,(R Z6896 u40 40),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4860 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5348 u90 90) u117 117),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u121 Z2547 121),(R Z6208 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3632,(R Z7090 u40 40),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z716 7),(R Z4971 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1818,Z5481,Z1818,Z1818⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z6508 u99 99),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,⟨Z3864,Z7466,Z3864,Z3864⟩⟩,⟨⟨Z986,(R Z5090 u84 84),Z986,Z986⟩,⟨Z2067,Z5610,Z2067,Z2067⟩,⟨Z3105,(R Z6754 u28 28),Z3105,Z3105⟩,⟨(R (R Z4299 u90 90) u117 117),(R Z7737 u28 28),(R (R Z4299 u90 90) u117 117),(R (R Z4299 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4794 u12 12) u76 76) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1360,Z5258,Z1360,Z1360⟩,⟨Z2344,Z5956,Z2344,Z2344⟩,⟨Z3456,Z6937,Z3456,Z3456⟩⟩,⟨⟨Z484,(R (R Z4896 u12 12) u76 76),Z484,Z484⟩,⟨Z1643,(R (R Z5378 u90 90) u117 117),Z1643,Z1643⟩,⟨Z2623,Z6277,Z2623,Z2623⟩,⟨Z3712,(R Z7127 u119 119),Z3712,Z3712⟩⟩,⟨⟨(R u72 Z799 72),Z4992,(R u72 Z799 72),(R u72 Z799 72)⟩,⟨Z1860,(R Z5516 u93 93),Z1860,Z1860⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R Z6560 u28 28),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,⟨Z3886,Z7518,Z3886,Z3886⟩⟩,⟨⟨Z1077,(R (R (R Z5114 u84 84) u93 93) u127 127),Z1077,Z1077⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5659 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 Z3181 62),Z6810,(R u62 Z3181 62),(R u62 Z3181 62)⟩,⟨(R Z4455 u117 117),(R (R (R Z7762 u28 28) u40 40) u119 119),(R Z4455 u117 117),(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R (R Z4814 u12 12) u76 76) u93 93),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1392,Z5296,Z1392,Z1392⟩,⟨Z2409,Z6016,Z2409,Z2409⟩,⟨Z3524,(R (R Z6996 u28 28) u40 40),Z3524,Z3524⟩⟩,⟨⟨Z618,(R Z4921 u90 90),Z618,Z618⟩,⟨(R u1 Z1672 1),(R Z5419 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2675,(R Z6364 u28 28),Z2675,Z2675⟩,⟨Z3762,(R Z7163 u40 40),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z851 65),Z5029,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,(R Z5540 u93 93),Z1902,Z1902⟩,⟨(R u121 Z2955 121),(R Z6640 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4055,(R Z7593 u28 28),Z4055,Z4055⟩⟩,⟨⟨Z1116,(R Z5146 u84 84),Z1116,Z1116⟩,⟨(R Z2185 u122 122),Z5727,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z3232 u64 64),(R (R Z6841 u28 28) u99 99),(R Z3232 u64 64),(R Z3232 u64 64)⟩,⟨(R (R (R Z4733 u12 12) u76 76) u84 84),(R (R Z7845 u40 40) u119 119),(R (R (R Z4733 u12 12) u76 76) u84 84),(R (R (R Z4733 u12 12) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1187,(R Z5197 u90 90),Z1187,Z1187⟩,⟨Z2256,(R Z5779 u117 117),Z2256,Z2256⟩,⟨Z3339,Z6884,Z3339,Z3339⟩⟩,⟨⟨(R u72 (R u71 Z367 71) 72),(R (R Z4842 u12 12) u76 76),(R u72 (R u71 Z367 71) 72),(R u72 (R u71 Z367 71) 72)⟩,⟨Z1554,(R (R Z5330 u90 90) u93 93),Z1554,Z1554⟩,⟨Z2502,Z6112,Z2502,Z2502⟩,⟨Z3594,(R Z7072 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z680,Z4955,Z680,Z680⟩,⟨(R u114 Z1754 114),Z5454,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2741,Z6460,Z2741,Z2741⟩,⟨Z3832,Z7366,Z3832,Z3832⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z5073 u84 84) u90 90),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1971,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1971,Z1971⟩,⟨(R u121 Z3046 121),(R Z6721 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4183 u84 84),(R (R Z7692 u28 28) u40 40),(R Z4183 u84 84),(R Z4183 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4779 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1276 121),Z5242,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2313,(R Z5864 u117 117),Z2313,Z2313⟩,⟨Z3424,(R Z6900 u119 119),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4866 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1606,(R Z5356 u90 90),Z1606,Z1606⟩,⟨(R u114 Z2590 114),(R Z6232 u119 119),(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3649,(R Z7102 u40 40),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z723 7),(R Z4977 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1826,Z5489,Z1826,Z1826⟩,⟨(R u56 Z2828 56),Z6520,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3874,Z7490,Z3874,Z3874⟩⟩,⟨⟨Z1023,(R Z5097 u84 84),Z1023,Z1023⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5616 u127 127),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3117,Z6785,Z3117,Z3117⟩,⟨(R Z4367 u127 127),(R (R Z7743 u28 28) u40 40),(R Z4367 u127 127),(R Z4367 u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R (R Z4799 u12 12) u76 76) u93 93),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1368,(R Z5264 u117 117),Z1368,Z1368⟩,⟨(R u126 Z2382 126),Z5972,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3471,Z6942,Z3471,Z3471⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4903 u12 12) u76 76) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1650,(R (R Z5393 u90 90) u117 117),Z1650,Z1650⟩,⟨Z2648,Z6300,Z2648,Z2648⟩,⟨Z3735,(R (R Z7132 u28 28) u40 40),Z3735,Z3735⟩⟩,⟨⟨(R u1 Z814 1),(R Z4998 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1865 u99 99),(R Z5521 u93 93),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u57 Z2937 57),Z6580,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨(R (R Z3983 u12 12) u76 76),(R Z7527 u28 28),(R (R Z3983 u12 12) u76 76),(R (R Z3983 u12 12) u76 76)⟩⟩,⟨⟨Z1088,(R Z5122 u84 84),Z1088,Z1088⟩,⟨Z2138,(R Z5671 u127 127),Z2138,Z2138⟩,⟨(R u126 Z3198 126),Z6816,(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨(R Z4551 u127 127),(R Z7778 u99 99),(R Z4551 u127 127),(R Z4551 u127 127)⟩⟩⟩,⟨⟨⟨(R u72 Z288 72),(R (R (R Z4819 u12 12) u76 76) u93 93),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5306 u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2426 u43 43),Z6029,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3545,Z7005,Z3545,Z3545⟩⟩,⟨⟨Z632,Z4926,Z632,Z632⟩,⟨(R u65 Z1692 65),(R Z5424 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2685 56),Z6392,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3786,(R Z7217 u28 28),Z3786,Z3786⟩⟩,⟨⟨Z859,Z5037,Z859,Z859⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5546 u93 93),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2959 121),Z6660,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4071,(R Z7605 u99 99),Z4071,Z4071⟩⟩,⟨⟨Z1124,(R (R Z5153 u84 84) u117 117),Z1124,Z1124⟩,⟨(R u107 Z2216 107),(R Z5734 u117 117),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 Z3302 126),(R (R Z6847 u28 28) u119 119),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R (R Z4737 u12 12) u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4743 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1132 7),(R (R Z5168 u84 84) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2228 107),(R Z5748 u117 117),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3318,(R Z6856 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4826 u12 12) u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1459,(R Z5315 u90 90),Z1459,Z1459⟩,⟨Z2461,Z6044,Z2461,Z2461⟩,⟨Z3566,(R Z7058 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R (R Z4938 u90 90) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨Z1712,Z5432,Z1712,Z1712⟩,⟨(R u114 Z2706 114),(R Z6412 u28 28),(R u114 Z2706 114),(R u114 Z2706 114)⟩,⟨Z3803,(R Z7297 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u114 Z897 114),(R Z5050 u127 127),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5561 u93 93),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6680 u40 40),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨Z4101,(R Z7625 u40 40),Z4101,Z4101⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4763 u12 12) u76 76) u84 84),Z35,Z35⟩,⟨(R u56 Z1200 56),Z5209,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u107 Z2273 107),(R Z5819 u117 117),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3355,Z6889,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4849 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1566,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1566,Z1566⟩,⟨Z2507,Z6172,Z2507,Z2507⟩,⟨Z3613,Z7078,Z3613,Z3613⟩⟩,⟨⟨Z702,(R Z4962 u117 117),Z702,Z702⟩,⟨Z1760,(R Z5463 u127 127),Z1760,Z1760⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6480,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3854,(R Z7444 u28 28),Z3854,Z3854⟩⟩,⟨⟨Z973,(R (R Z5080 u84 84) u90 90),Z973,Z973⟩,⟨Z1976,(R Z5597 u127 127),Z1976,Z1976⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6737,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,⟨Z4203,(R Z7705 u99 99),Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5248,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2321,Z5890,Z2321,Z2321⟩,⟨Z3443,Z6924,Z3443,Z3443⟩⟩,⟨⟨Z447,(R (R Z4881 u12 12) u76 76),Z447,Z447⟩,⟨Z1633,(R Z5366 u90 90),Z1633,Z1633⟩,⟨(R (R u114 Z2608 114) u122 122),Z6252,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3671,(R Z7113 u40 40),Z3671,Z3671⟩⟩,⟨⟨Z768,Z4983,Z768,Z768⟩,⟨Z1834,(R (R Z5505 u117 117) u127 127),Z1834,Z1834⟩,⟨(R u56 Z2882 56),(R Z6535 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3879,(R Z7502 u28 28),Z3879,Z3879⟩⟩,⟨⟨Z1046,(R (R Z5103 u84 84) u93 93),Z1046,Z1046⟩,⟨(R u57 Z2102 57),Z5636,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3123 u122 122),Z6794,(R Z3123 u122 122),(R Z3123 u122 122)⟩,⟨(R (R Z4405 u93 93) u117 117),(R (R Z7752 u28 28) u99 99),(R (R Z4405 u93 93) u117 117),(R (R Z4405 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4805 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1379,Z5275,Z1379,Z1379⟩,⟨(R u126 Z2391 126),(R Z5992 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3501,(R Z6961 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z519 u43 43),(R Z4910 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1656,(R Z5401 u90 90),Z1656,Z1656⟩,⟨(R (R Z2664 u99 99) u119 119),Z6328,(R (R Z2664 u99 99) u119 119),(R (R Z2664 u99 99) u119 119)⟩,⟨Z3750,Z7141,Z3750,Z3750⟩⟩,⟨⟨(R u1 Z828 1),Z5010,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1871,(R Z5530 u93 93),Z1871,Z1871⟩,⟨(R u57 Z2943 57),(R Z6604 u99 99),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R (R Z4011 u12 12) u76 76),(R Z7583 u40 40),(R (R Z4011 u12 12) u76 76),(R (R Z4011 u12 12) u76 76)⟩⟩,⟨⟨(R Z1102 u30 30),(R Z5128 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2162 u46 46),(R Z5698 u117 117),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3207 126),Z6831,(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨Z4643,Z7813,Z4643,Z4643⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4749 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1141 7),(R (R Z5174 u84 84) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2238 107),(R Z5764 u117 117),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3322,(R (R Z6864 u40 40) u99 99),Z3322,Z3322⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R (R Z4831 u12 12) u76 76),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R Z1470 u30 30),(R Z5322 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6060,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3572,(R Z7063 u40 40),Z3572,Z3572⟩⟩,⟨⟨Z657,(R Z4944 u90 90),Z657,Z657⟩,⟨(R u114 Z1741 114),(R Z5439 u117 117),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2723,Z6428,Z2723,Z2723⟩,⟨Z3809,(R Z7302 u40 40),Z3809,Z3809⟩⟩,⟨⟨Z926,(R (R Z5057 u84 84) u90 90),Z926,Z926⟩,⟨Z1951,(R Z5567 u93 93),Z1951,Z1951⟩,⟨Z3018,(R Z6700 u119 119),Z3018,Z3018⟩,⟨(R (R Z4125 u84 84) u90 90),Z7639,(R (R Z4125 u84 84) u90 90),(R (R Z4125 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4768 u12 12) u76 76) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1235,(R Z5218 u117 117),Z1235,Z1235⟩,⟨Z2280,(R (R Z5834 u117 117) u127 127),Z2280,Z2280⟩,⟨Z3378,Z6893,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1577,(R Z5344 u90 90),Z1577,Z1577⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6188,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3618,Z7083,Z3618,Z3618⟩⟩,⟨⟨(R u7 Z710 7),(R Z4967 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1789 u43 43),(R Z5469 u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6496 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3861,(R Z7449 u28 28),Z3861,Z3861⟩⟩,⟨⟨Z980,(R (R (R Z5087 u84 84) u90 90) u127 127),Z980,Z980⟩,⟨(R u7 Z1995 7),Z5606,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6746,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,⟨(R Z4263 u90 90),(R Z7723 u40 40),(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z4789 u12 12) u76 76) u90 90),Z87,Z87⟩,⟨Z1352,(R Z5254 u117 117),Z1352,Z1352⟩,⟨Z2336,Z5930,Z2336,Z2336⟩,⟨Z3452,Z6932,Z3452,Z3452⟩⟩,⟨⟨Z459,(R (R Z4887 u12 12) u76 76),Z459,Z459⟩,⟨Z1639,(R Z5374 u90 90),Z1639,Z1639⟩,⟨Z2613,(R Z6268 u99 99),Z2613,Z2613⟩,⟨Z3707,Z7122,Z3707,Z3707⟩⟩,⟨⟨(R Z782 u8 8),Z4989,(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z1855,(R Z5511 u93 93),Z1855,Z1855⟩,⟨(R (R u56 Z2900 56) u64 64),(R (R Z6549 u28 28) u40 40),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨Z3883,Z7514,Z3883,Z3883⟩⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R Z5110 u84 84) u93 93),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u121 Z2119 121),(R Z5648 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6805 u119 119),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨Z4427,(R (R Z7759 u28 28) u40 40),Z4427,Z4427⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4811 u12 12) u76 76),Z247,Z247⟩,⟨Z1389,(R Z5288 u117 117),Z1389,Z1389⟩,⟨Z2403,Z6008,Z2403,Z2403⟩,⟨Z3519,Z6988,Z3519,Z3519⟩⟩,⟨⟨Z606,(R (R Z4917 u84 84) u117 117),Z606,Z606⟩,⟨(R u1 Z1663 1),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2672 56),Z6352,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3758,(R Z7156 u99 99),Z3758,Z3758⟩⟩,⟨⟨(R u65 Z845 65),(R Z5017 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,(R Z5535 u93 93),Z1888,Z1888⟩,⟨(R u57 Z2947 57),(R Z6628 u119 119),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R (R Z4035 u12 12) u76 76) u117 117),(R (R Z7590 u28 28) u99 99),(R (R (R Z4035 u12 12) u76 76) u117 117),(R (R (R Z4035 u12 12) u76 76) u117 117)⟩⟩,⟨⟨Z1108,(R Z5140 u84 84),Z1108,Z1108⟩,⟨Z2175,(R Z5713 u117 117),Z2175,Z2175⟩,⟨Z3229,(R Z6838 u119 119),Z3229,Z3229⟩,⟨(R Z4715 u117 117),(R Z7828 u99 99),(R Z4715 u117 117),(R Z4715 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1148 7),(R Z5193 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,(R Z5770 u117 117),Z2242,Z2242⟩,⟨Z3333,(R Z6876 u40 40),Z3333,Z3333⟩⟩,⟨⟨(R u72 (R u71 Z364 71) 72),(R (R (R Z4837 u12 12) u76 76) u127 127),(R u72 (R u71 Z364 71) 72),(R u72 (R u71 Z364 71) 72)⟩,⟨(R u126 Z1542 126),(R (R Z5327 u90 90) u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2489,Z6092,Z2489,Z2489⟩,⟨Z3589,Z7068,Z3589,Z3589⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4952 u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1749,Z5444,Z1749,Z1749⟩,⟨Z2732,(R Z6448 u119 119),Z2732,Z2732⟩,⟨Z3828,(R (R Z7357 u28 28) u40 40),Z3828,Z3828⟩⟩,⟨⟨Z943,(R (R Z5069 u84 84) u117 117),Z943,Z943⟩,⟨Z1962,(R (R Z5577 u93 93) u117 117),Z1962,Z1962⟩,⟨(R u57 Z3029 57),Z6713,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4139 u84 84),(R Z7688 u28 28),(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4774 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1245 57),(R Z5227 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2295,(R Z5848 u117 117),Z2295,Z2295⟩,⟨Z3386,Z6897,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4861 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R Z5350 u90 90),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R u121 Z2548 121),Z6212,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3642,Z7093,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z719 7),(R Z4972 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1820,(R Z5484 u117 117),Z1820,Z1820⟩,⟨(R u126 Z2818 126),Z6512,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3866,(R Z7470 u99 99),Z3866,Z3866⟩⟩,⟨⟨Z989,(R Z5091 u84 84),Z989,Z989⟩,⟨(R u72 Z2069 72),Z5612,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z3114,Z6764,Z3114,Z3114⟩,⟨(R Z4307 u90 90),(R Z7739 u28 28),(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1363 u28 28),Z5260,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2346,Z5960,Z2346,Z2346⟩,⟨Z3458,Z6938,Z3458,Z3458⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4897 u12 12) u76 76) u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1644,(R Z5380 u90 90),Z1644,Z1644⟩,⟨Z2629,Z6284,Z2629,Z2629⟩,⟨Z3713,(R Z7128 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z800,Z4994,Z800,Z800⟩,⟨Z1861,(R (R Z5517 u93 93) u117 117),Z1861,Z1861⟩,⟨(R u57 Z2933 57),(R Z6563 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨(R (R Z3973 u12 12) u76 76),Z7520,(R (R Z3973 u12 12) u76 76),(R (R Z3973 u12 12) u76 76)⟩⟩,⟨⟨Z1079,(R Z5117 u84 84),Z1079,Z1079⟩,⟨(R u121 Z2126 121),(R Z5662 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6811 u99 99),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨(R Z4467 u127 127),(R (R Z7768 u28 28) u119 119),(R Z4467 u127 127),(R Z4467 u127 127)⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R (R Z4815 u12 12) u76 76) u93 93),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1393,(R Z5297 u127 127),Z1393,Z1393⟩,⟨Z2415,Z6020,Z2415,Z2415⟩,⟨Z3527,(R Z6997 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z620,Z4922,Z620,Z620⟩,⟨(R u1 Z1674 1),(R Z5420 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2676,Z6372,Z2676,Z2676⟩,⟨Z3763,(R Z7169 u119 119),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z853 65),(R Z5032 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1919 u69 69) u103 103),(R (R Z5541 u93 93) u127 127),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z2956 121),(R Z6644 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4061,(R Z7594 u28 28),Z4061,Z4061⟩⟩,⟨⟨Z1119,(R Z5149 u84 84),Z1119,Z1119⟩,⟨(R Z2186 u122 122),(R Z5728 u117 117),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z3233 u64 64),(R (R Z6843 u28 28) u40 40),(R Z3233 u64 64),(R Z3233 u64 64)⟩,⟨(R (R Z4734 u12 12) u76 76),(R (R Z7848 u40 40) u119 119),(R (R Z4734 u12 12) u76 76),(R (R Z4734 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u56 Z1189 56),(R Z5201 u90 90),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2259,(R Z5782 u127 127),Z2259,Z2259⟩,⟨Z3341,Z6885,Z3341,Z3341⟩⟩,⟨⟨(R u72 (R u71 Z368 71) 72),(R (R Z4844 u12 12) u76 76),(R u72 (R u71 Z368 71) 72),(R u72 (R u71 Z368 71) 72)⟩,⟨Z1557,(R (R Z5332 u90 90) u93 93),Z1557,Z1557⟩,⟨Z2503,Z6120,Z2503,Z2503⟩,⟨Z3595,Z7073,Z3595,Z3595⟩⟩,⟨⟨Z683,Z4956,Z683,Z683⟩,⟨(R u114 Z1755 114),Z5456,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2743,Z6464,Z2743,Z2743⟩,⟨Z3833,Z7384,Z3833,Z3833⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R (R Z5074 u84 84) u90 90) u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1972,(R (R Z5586 u93 93) u127 127),Z1972,Z1972⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6732,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,⟨(R (R Z4187 u84 84) u127 127),(R Z7693 u28 28),(R (R Z4187 u84 84) u127 127),(R (R Z4187 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4780 u12 12) u76 76) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1277 121),(R Z5243 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2316 u46 46),(R (R Z5865 u117 117) u127 127),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3425,Z6918,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1614,(R Z5358 u90 90),Z1614,Z1614⟩,⟨(R u114 Z2596 114),Z6236,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3653,Z7103,Z3653,Z3653⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4978 u93 93) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1827,(R Z5490 u117 117),Z1827,Z1827⟩,⟨(R u56 Z2830 56),Z6524,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3875,(R Z7491 u28 28),Z3875,Z3875⟩⟩,⟨⟨Z1032,(R (R Z5098 u84 84) u117 117),Z1032,Z1032⟩,⟨(R u57 Z2089 57),Z5625,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3118 u122 122),(R Z6786 u99 99),(R Z3118 u122 122),(R Z3118 u122 122)⟩,⟨(R Z4371 u93 93),(R Z7744 u28 28),(R Z4371 u93 93),(R Z4371 u93 93)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4800 u12 12) u76 76),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1370,Z5266,Z1370,Z1370⟩,⟨(R u126 Z2384 126),Z5976,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3472,Z6948,Z3472,Z3472⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4905 u84 84) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1652,(R Z5395 u90 90),Z1652,Z1652⟩,⟨(R (R Z2660 u99 99) u119 119),Z6304,(R (R Z2660 u99 99) u119 119),(R (R Z2660 u99 99) u119 119)⟩,⟨Z3737,(R Z7133 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u1 Z817 1),(R Z5001 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1866 u99 99),(R Z5522 u93 93),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u57 Z2938 57),(R Z6584 u40 40),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R (R (R Z3985 u12 12) u76 76) u90 90),(R Z7529 u28 28),(R (R (R Z3985 u12 12) u76 76) u90 90),(R (R (R Z3985 u12 12) u76 76) u90 90)⟩⟩,⟨⟨(R Z1097 u30 30),(R (R Z5123 u84 84) u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2140,Z5680,Z2140,Z2140⟩,⟨(R u126 Z3199 126),(R Z6817 u119 119),(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨(R Z4575 u117 117),(R (R Z7798 u40 40) u99 99),(R Z4575 u117 117),(R Z4575 u117 117)⟩⟩⟩,⟨⟨⟨(R u72 Z289 72),(R (R (R Z4821 u12 12) u76 76) u93 93),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5308 u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2427 u43 43),Z6031,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3547,(R Z7043 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),Z4932,(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R u65 Z1694 65),(R Z5426 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2686,(R Z6400 u119 119),Z2686,Z2686⟩,⟨Z3787,(R Z7248 u28 28),Z3787,Z3787⟩⟩,⟨⟨Z864,(R Z5038 u117 117),Z864,Z864⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R Z5547 u93 93) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2960 121),Z6664,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4079,Z7608,Z4079,Z4079⟩⟩,⟨⟨Z1125,(R Z5155 u84 84),Z1125,Z1125⟩,⟨(R u107 Z2219 107),Z5736,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 Z3303 126),Z6848,(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R (R Z4738 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4744 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1135 7),(R Z5170 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2234 107),(R (R Z5749 u117 117) u127 127),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3319,(R Z6858 u40 40),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4827 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1461,(R Z5316 u90 90),Z1461,Z1461⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6048,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3568,Z7059,Z3568,Z3568⟩⟩,⟨⟨Z652,(R Z4940 u90 90),Z652,Z652⟩,⟨Z1714,Z5433,Z1714,Z1714⟩,⟨(R (R Z2717 u84 84) u120 120),Z6416,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3805,Z7298,Z3805,Z3805⟩⟩,⟨⟨(R u114 Z909 114),(R Z5052 u117 117),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R Z5562 u93 93) u117 117),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6683 u40 40),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4107 u117 117),(R (R Z7626 u40 40) u119 119),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1203 u8 8),Z5210,(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R u107 Z2274 107),(R Z5828 u117 117),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3357,Z6890,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4851 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1568,(R Z5340 u90 90),Z1568,Z1568⟩,⟨(R u57 Z2518 57),Z6176,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3614,Z7080,Z3614,Z3614⟩⟩,⟨⟨Z703,Z4964,Z703,Z703⟩,⟨Z1771,Z5465,Z1771,Z1771⟩,⟨(R u62 Z2780 62),Z6484,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3858,(R Z7445 u28 28),Z3858,Z3858⟩⟩,⟨⟨Z974,(R (R Z5081 u84 84) u90 90),Z974,Z974⟩,⟨(R u7 Z1990 7),Z5598,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,(R Z6738 u28 28),Z3071,Z3071⟩,⟨Z4247,Z7708,Z4247,Z4247⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4786 u12 12) u76 76) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1312 u28 28),Z5250,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2323,Z5898,Z2323,Z2323⟩,⟨Z3445,(R Z6925 u99 99),Z3445,Z3445⟩⟩,⟨⟨Z450,(R (R (R Z4882 u12 12) u76 76) u127 127),Z450,Z450⟩,⟨Z1635,(R (R Z5369 u90 90) u117 117),Z1635,Z1635⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z6256 u28 28),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3672,Z7116,Z3672,Z3672⟩⟩,⟨⟨Z774,Z4984,Z774,Z774⟩,⟨Z1838,(R Z5508 u127 127),Z1838,Z1838⟩,⟨(R u56 Z2885 56),(R Z6536 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3880,(R Z7505 u99 99),Z3880,Z3880⟩⟩,⟨⟨Z1047,(R (R Z5105 u84 84) u93 93),Z1047,Z1047⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5643 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3124,Z6795,Z3124,Z3124⟩,⟨(R (R Z4407 u93 93) u117 117),(R (R (R Z7753 u28 28) u99 99) u119 119),(R (R Z4407 u93 93) u117 117),(R (R Z4407 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4806 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1381,(R Z5276 u127 127),Z1381,Z1381⟩,⟨(R u126 Z2393 126),Z5996,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3503,(R Z6972 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u107 Z535 107),(R Z4911 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1657,(R (R Z5402 u90 90) u127 127),Z1657,Z1657⟩,⟨(R (R Z2665 u99 99) u119 119),(R Z6332 u40 40),(R (R Z2665 u99 99) u119 119),(R (R Z2665 u99 99) u119 119)⟩,⟨Z3754,Z7143,Z3754,Z3754⟩⟩,⟨⟨(R u1 Z830 1),(R Z5011 u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1876,(R (R Z5531 u93 93) u127 127),Z1876,Z1876⟩,⟨(R u57 Z2944 57),(R Z6612 u40 40),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R (R Z4019 u12 12) u76 76),Z7586,(R (R Z4019 u12 12) u76 76),(R (R Z4019 u12 12) u76 76)⟩⟩,⟨⟨Z1103,(R Z5133 u84 84),Z1103,Z1103⟩,⟨Z2166,(R Z5701 u127 127),Z2166,Z2166⟩,⟨(R u126 Z3208 126),(R Z6832 u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩,⟨(R Z4647 u127 127),(R (R Z7823 u40 40) u99 99),(R Z4647 u127 127),(R Z4647 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1143 7),(R (R Z5177 u84 84) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 (R Z2239 u99 99) 107),Z5766,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨Z3323,(R Z6865 u99 99),Z3323,Z3323⟩⟩,⟨⟨(R u72 (R u71 Z361 71) 72),(R (R Z4833 u12 12) u76 76),(R u72 (R u71 Z361 71) 72),(R u72 (R u71 Z361 71) 72)⟩,⟨(R Z1471 u30 30),(R (R Z5323 u90 90) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2482,Z6068,Z2482,Z2482⟩,⟨Z3574,Z7064,Z3574,Z3574⟩⟩,⟨⟨Z663,(R Z4947 u90 90),Z663,Z663⟩,⟨Z1743,Z5441,Z1743,Z1743⟩,⟨Z2726,(R Z6432 u40 40),Z2726,Z2726⟩,⟨Z3823,Z7303,Z3823,Z3823⟩⟩,⟨⟨Z938,(R Z5058 u84 84),Z938,Z938⟩,⟨Z1954,(R (R Z5568 u93 93) u117 117),Z1954,Z1954⟩,⟨(R u57 Z3019 57),(R Z6708 u119 119),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z4127 u84 84) u90 90),(R Z7643 u28 28),(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4771 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1239 57),(R Z5221 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2282,(R Z5837 u127 127),Z2282,Z2282⟩,⟨Z3382,(R Z6894 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4857 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1579,(R Z5345 u90 90),Z1579,Z1579⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6192,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3619,Z7084,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z713 7),(R Z4968 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1790 u43 43),Z5471,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u62 Z2792 62),Z6500,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3862,(R Z7451 u28 28),Z3862,Z3862⟩⟩,⟨⟨Z982,(R (R Z5088 u84 84) u93 93),Z982,Z982⟩,⟨(R u7 Z1996 7),(R Z5607 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6748,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,⟨(R Z4271 u90 90),(R Z7732 u119 119),(R Z4271 u90 90),(R Z4271 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4791 u12 12) u76 76) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1358,Z5256,Z1358,Z1358⟩,⟨Z2339,Z5942,Z2339,Z2339⟩,⟨Z3454,Z6933,Z3454,Z3454⟩⟩,⟨⟨Z460,(R (R (R Z4888 u12 12) u76 76) u127 127),Z460,Z460⟩,⟨Z1640,(R Z5375 u90 90),Z1640,Z1640⟩,⟨Z2619,Z6272,Z2619,Z2619⟩,⟨Z3708,(R Z7123 u40 40),Z3708,Z3708⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),(R Z4990 u127 127),(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨Z1857,(R Z5513 u93 93),Z1857,Z1857⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R Z6551 u28 28) u40 40),(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,⟨Z3884,(R Z7515 u99 99),Z3884,Z3884⟩⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5649 u117 117) u127 127),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6807,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨Z4439,(R (R Z7760 u28 28) u40 40),Z4439,Z4439⟩⟩⟩,⟨⟨⟨Z265,(R (R (R Z4812 u12 12) u76 76) u127 127),Z265,Z265⟩,⟨Z1390,Z5290,Z1390,Z1390⟩,⟨Z2404,(R Z6011 u40 40),Z2404,Z2404⟩,⟨Z3521,(R Z6992 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z609,(R Z4919 u84 84),Z609,Z609⟩,⟨(R u1 Z1666 1),(R (R Z5417 u90 90) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2673 56),Z6356,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3759,(R Z7158 u40 40),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z847 65),Z5019,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,(R Z5537 u93 93),Z1894,Z1894⟩,⟨(R u57 Z2948 57),(R Z6632 u99 99),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R (R Z4041 u12 12) u76 76),(R Z7591 u28 28),(R (R Z4041 u12 12) u76 76),(R (R Z4041 u12 12) u76 76)⟩⟩,⟨⟨Z1113,(R Z5141 u84 84),Z1113,Z1113⟩,⟨Z2177,Z5715,Z2177,Z2177⟩,⟨Z3230,(R Z6839 u28 28),Z3230,Z3230⟩,⟨(R (R Z4719 u117 117) u127 127),(R (R Z7832 u99 99) u119 119),(R (R Z4719 u117 117) u127 127),(R (R Z4719 u117 117) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1149 7),(R Z5195 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2253,Z5772,Z2253,Z2253⟩,⟨Z3335,Z6879,Z3335,Z3335⟩⟩,⟨⟨(R u72 (R u71 Z365 71) 72),(R (R Z4838 u12 12) u76 76),(R u72 (R u71 Z365 71) 72),(R u72 (R u71 Z365 71) 72)⟩,⟨(R u126 Z1546 126),(R (R Z5328 u90 90) u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2499,(R Z6100 u119 119),Z2499,Z2499⟩,⟨Z3591,Z7069,Z3591,Z3591⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4953,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u114 Z1750 114),Z5447,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2735,Z6452,Z2735,Z2735⟩,⟨Z3829,(R Z7358 u28 28),Z3829,Z3829⟩⟩,⟨⟨Z958,(R Z5071 u84 84),Z958,Z958⟩,⟨Z1963,(R (R Z5580 u93 93) u127 127),Z1963,Z1963⟩,⟨(R u57 Z3031 57),Z6715,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4147 u84 84),(R Z7689 u28 28),(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4776 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 Z1248 57),(R (R Z5231 u93 93) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2308,(R (R Z5849 u117 117) u127 127),Z2308,Z2308⟩,⟨Z3388,Z6898,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4863 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R Z5351 u90 90) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨(R u114 Z2587 114),(R Z6216 u40 40),(R u114 Z2587 114),(R u114 Z2587 114)⟩,⟨Z3644,Z7096,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z720 7),(R Z4974 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1821,Z5486,Z1821,Z1821⟩,⟨(R u56 Z2826 56),(R Z6515 u40 40),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3868,(R Z7472 u99 99),Z3868,Z3868⟩⟩,⟨⟨(R Z992 u28 28),(R Z5092 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u72 Z2071 72),(R Z5613 u117 117),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z3115,Z6775,Z3115,Z3115⟩,⟨(R (R Z4311 u90 90) u127 127),(R (R Z7740 u28 28) u119 119),(R (R Z4311 u90 90) u127 127),(R (R Z4311 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4797 u12 12) u76 76) u90 90),Z141,Z141⟩,⟨(R Z1364 u28 28),Z5261,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2377 126),Z5964,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3469,(R Z6939 u99 99),Z3469,Z3469⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4899 u12 12) u76 76) u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1646,(R (R Z5381 u90 90) u127 127),Z1646,Z1646⟩,⟨Z2632,Z6288,Z2632,Z2632⟩,⟨Z3715,(R Z7129 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z4995,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1863,(R Z5519 u93 93),Z1863,Z1863⟩,⟨(R u57 Z2935 57),(R (R Z6568 u28 28) u119 119),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R (R Z3975 u12 12) u76 76),(R Z7521 u119 119),(R (R Z3975 u12 12) u76 76),(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨Z1082,(R Z5119 u84 84),Z1082,Z1082⟩,⟨(R u121 Z2128 121),Z5667,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3195 126),(R Z6813 u40 40),(R u126 Z3195 126),(R u126 Z3195 126)⟩,⟨(R Z4539 u117 117),(R Z7769 u99 99),(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R (R Z4816 u12 12) u76 76) u93 93),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1427,(R Z5303 u117 117),Z1427,Z1427⟩,⟨Z2417,Z6024,Z2417,Z2417⟩,⟨Z3530,(R Z6999 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z621,(R Z4923 u93 93),Z621,Z621⟩,⟨(R u1 Z1675 1),(R Z5421 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u56 Z2683 56),(R Z6376 u99 99),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3764,(R Z7172 u119 119),Z3764,Z3764⟩⟩,⟨⟨(R u65 Z854 65),Z5034,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5543 u93 93),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2957 121),(R (R Z6652 u99 99) u119 119),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4063,(R Z7595 u28 28),Z4063,Z4063⟩⟩,⟨⟨Z1121,(R Z5150 u84 84),Z1121,Z1121⟩,⟨(R Z2187 u122 122),Z5730,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z3234 u64 64),(R Z6844 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩,⟨(R (R (R Z4735 u12 12) u76 76) u90 90),(R Z7851 u119 119),(R (R (R Z4735 u12 12) u76 76) u90 90),(R (R (R Z4735 u12 12) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1193,(R (R Z5204 u90 90) u117 117),Z1193,Z1193⟩,⟨(R u107 Z2269 107),(R (R Z5785 u117 117) u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3351,Z6886,Z3351,Z3351⟩⟩,⟨⟨(R u72 (R u71 Z369 71) 72),(R (R (R Z4845 u12 12) u76 76) u117 117),(R u72 (R u71 Z369 71) 72),(R u72 (R u71 Z369 71) 72)⟩,⟨Z1560,(R (R Z5333 u90 90) u93 93),Z1560,Z1560⟩,⟨Z2504,(R Z6131 u28 28),Z2504,Z2504⟩,⟨Z3596,Z7074,Z3596,Z3596⟩⟩,⟨⟨Z699,Z4958,Z699,Z699⟩,⟨Z1756,Z5457,Z1756,Z1756⟩,⟨Z2744,(R Z6468 u99 99),Z2744,Z2744⟩,⟨Z3835,(R Z7388 u40 40),Z3835,Z3835⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5076 u84 84) u90 90),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1973,Z5588,Z1973,Z1973⟩,⟨(R u121 Z3048 121),Z6733,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4191 u90 90),(R Z7695 u28 28),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4782 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5245,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2318 u46 46),(R Z5868 u127 127),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3427,Z6919,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4876 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5362 u90 90) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u114 Z2598 114),Z6240,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3656,Z7105,Z3656,Z3656⟩⟩,⟨⟨Z758,Z4979,Z758,Z758⟩,⟨Z1828,Z5492,Z1828,Z1828⟩,⟨Z2836,Z6525,Z2836,Z2836⟩,⟨Z3876,(R Z7496 u40 40),Z3876,Z3876⟩⟩,⟨⟨Z1038,(R Z5100 u84 84),Z1038,Z1038⟩,⟨(R u57 Z2091 57),Z5630,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3119 u122 122),Z6789,(R Z3119 u122 122),(R Z3119 u122 122)⟩,⟨(R Z4379 u93 93),(R Z7746 u28 28),(R Z4379 u93 93),(R Z4379 u93 93)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4801 u12 12) u76 76),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1372,(R Z5267 u127 127),Z1372,Z1372⟩,⟨(R u126 Z2386 126),Z5980,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3488,(R Z6949 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z493,(R Z4906 u84 84),Z493,Z493⟩,⟨Z1653,(R (R Z5396 u90 90) u127 127),Z1653,Z1653⟩,⟨(R Z2661 u119 119),Z6308,(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3738,(R Z7134 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R u1 Z819 1),Z5002,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1868 u99 99),(R Z5524 u93 93),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u57 Z2939 57),Z6588,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R (R Z3995 u12 12) u76 76) u93 93),(R Z7541 u40 40),(R (R (R Z3995 u12 12) u76 76) u93 93),(R (R (R Z3995 u12 12) u76 76) u93 93)⟩⟩,⟨⟨(R Z1098 u30 30),(R Z5125 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2157 u46 46),(R Z5686 u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3201 126),(R Z6819 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,⟨Z4583,(R Z7799 u99 99),Z4583,Z4583⟩⟩⟩,⟨⟨⟨Z290,(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),Z290,Z290⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5309 u117 117) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2428 107),Z6032,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3550,Z7054,Z3550,Z3550⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z4933 u117 117),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u65 Z1695 65),(R (R Z5427 u93 93) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u114 Z2694 114),Z6404,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3789,(R Z7255 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z866,Z5040,Z866,Z866⟩,⟨Z1924,(R Z5549 u93 93),Z1924,Z1924⟩,⟨(R u121 Z2961 121),(R Z6672 u119 119),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4089,(R (R Z7613 u40 40) u99 99),Z4089,Z4089⟩⟩,⟨⟨Z1126,(R (R Z5156 u84 84) u127 127),Z1126,Z1126⟩,⟨(R u107 Z2221 107),(R Z5737 u127 127),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3306 126),(R Z6849 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R (R Z4739 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31479 ok31479)
