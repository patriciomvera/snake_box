import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s16160 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126452293746784) (lf 57349) (lf 57349)) (lf 7449485359) (lf 1876069) (lf 109960223260744)) (node (node (lf 1400971) (lf 11140644902) (lf 1400971) (lf 1400971)) (lf 15235375299) (lf 2023651) (lf 11543756844)) (node (lf 14295408787) (lf 1679437) (lf 3211553) (lf 13422362688)) (node (lf 3422855203) (lf 16577716441) (lf 3482023) (lf 125352782102592))) (node (node (node (lf 1204363) (lf 91268592222216) (lf 1204363) (lf 1204363)) (lf 1450033) (lf 65428391780423) (lf 94566456066072)) (node (node (lf 1187979) (lf 12751257662) (lf 1187979) (lf 1187979)) (lf 125908377215173) (lf 1693419988264484952) (lf 954857685445673004)) (node (lf 18143619751945) (lf 5436465223) (lf 3350935) (lf 13422805064)) (node (lf 6778363941) (lf 66526426865689) (lf 3441021) (lf 109959619280968))) (node (node (node (lf 10000343173) (lf 9396092940) (lf 10000343173) (lf 10000343173)) (lf 34638307581975) (lf 8121032805) (lf 1032216)) (node (node (lf 1140957193) (lf 14496366680) (lf 1140957193) (lf 1140957193)) (lf 48933166964805) (lf 3260675) (lf 94566456573996)) (node (lf 10738679948) (lf 12396644407632502259728) (lf 3293515) (lf 14630764634)) (node (lf 2617548809) (lf 122060489244826) (lf 9060220952) (lf 954875279644983372))) (node (node (node (lf 1368199) (lf 91270202834976) (lf 1368199) (lf 1368199)) (lf 12819284142) (lf 13503516619794991923246) (lf 8053850136)) (node (lf 792721505079361672) (lf 99135754527527676485861384) (lf 3162383) (lf 900819989488533558)) (node (lf 12819112095) (lf 12544200349672429731908) (lf 3244383) (lf 109957605818432)) (node (lf 95668988559498) (lf 53332689952801) (lf 954863185621057590) (lf 116556286394452)))) (node (node (node (node (lf 155659) (lf 1035953267077333092) (lf 155659) (lf 155659)) (lf 4228243495) (lf 13134568226422340206628) (lf 109960223506504)) (node (node (lf 9887797105876965343236) (lf 122056931524646) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 55531042054213) (lf 1859763) (lf 7822320301741961707564)) (node (lf 10256524826167014998022) (lf 51132727140421) (lf 3457321) (lf 786496)) (node (lf 12013838499) (lf 16577716375) (lf 3375481) (lf 8412634141893413404744))) (node (node (node (lf 1597587) (lf 9127460872) (lf 1597587) (lf 1597587)) (lf 11879686289) (lf 135255904018658) (lf 100062001020952)) (node (node (lf 1695889) (lf 122058542137406) (lf 1695889) (lf 1695889)) (lf 117111747289221) (lf 1040507) (lf 981879283209945132)) (node (lf 1270031589404983306) (lf 6375989323) (lf 3547567) (lf 125358016593996)) (node (lf 125355869642914) (lf 66526426767385) (lf 3359103) (lf 1026930674659786824))) (node (node (node (lf 11074117765) (lf 91269397528596) (lf 11074117765) (lf 11074117765)) (lf 100617327796375) (lf 61030076604459) (lf 109958276907032)) (node (node (lf 2214731785) (lf 972881980096708670) (lf 2214731785) (lf 2214731785)) (lf 57729796874311) (lf 3383707) (lf 112162400469046)) (node (lf 2214846491) (lf 1745107) (lf 3178833) (lf 983136)) (node (lf 7046750217) (lf 6241869909) (lf 119855827861528) (lf 981896877409255500))) (node (node (node (lf 110510650499205) (lf 122056528871456) (lf 110510650499205) (lf 110510650499205)) (lf 35738356162593) (lf 131407076245678) (lf 8412535047308448284716)) (node (lf 5570207763) (lf 13490487432) (lf 3293455) (lf 954863183003811894)) (node (lf 14966579355) (lf 12544200349672429617172) (lf 3514795) (lf 112157300195392)) (node (lf 11068532859376786243596) (lf 12986944728738600517664) (lf 1106016) (lf 1035944470984310868)))) (node (node (node (node (lf 1106053) (lf 126452293779558) (lf 1106053) (lf 1106053)) (lf 12819243183) (lf 15369781444) (lf 116557293027412)) (node (node (lf 11611021453) (lf 104465013653546) (lf 11611021453) (lf 11611021453)) (lf 117111478853827) (lf 8523817079) (lf 8043699245025388494892)) (node (lf 12282224791) (lf 100344827939109294114897932) (lf 3391789) (lf 983104)) (node (lf 15235080355) (lf 135254830153878) (lf 3473785) (lf 8486457146985404858440))) (node (node (node (lf 1409359877) (lf 972852292208869384) (lf 1409359877) (lf 1409359877)) (lf 417811) (lf 135255904018598) (lf 13690830872)) (node (node (lf 1302663) (lf 655430) (lf 1302663) (lf 1302663)) (lf 8412634141899923931268) (lf 208915397443676) (lf 94566053838892)) (node (lf 14698111123) (lf 7449862223) (lf 3162439) (lf 14227865684)) (node (lf 6912663591) (lf 52233044189259) (lf 3506559) (lf 109959619362888))) (node (node (node (lf 13221798021) (lf 91269531746326) (lf 13221798021) (lf 13221798021)) (lf 1107989974220161174) (lf 7315742797) (lf 1026932871938015256)) (node (node (lf 5436088337) (lf 972888577166475338) (lf 5436088337) (lf 5436088337)) (lf 57729259986953) (lf 3260681) (lf 126456051843126)) (node (lf 2080595991) (lf 1794259) (lf 3342673) (lf 15301804132)) (node (lf 7046832137) (lf 6241820749) (lf 9060728856) (lf 112158642536524))) (node (node (node (lf 109960357789828) (lf 104464611000356) (lf 109960357789828) (lf 109960357789828)) (lf 1597507) (lf 974947) (lf 112161729380396)) (node (lf 12013707411) (lf 99739700883462732043010058) (lf 3211543) (lf 1035927976699232310)) (node (lf 1318945) (lf 119311307415701) (lf 3539301) (lf 116555346772032)) (node (lf 97318390243469) (lf 7181475939) (lf 109960223064128) (lf 119855223930970)))) (node (node (node (node (lf 1597573) (lf 81372987424776) (lf 1597573) (lf 1597573)) (lf 16040452267) (lf 1892455) (lf 11543085080)) (node (node (lf 13758734477) (lf 104465416306736) (lf 13758734477) (lf 13758734477)) (lf 125908377182403) (lf 8523800631) (lf 918828889097732140)) (node (lf 48929945346069) (lf 112713499443340) (lf 3473717) (lf 125357748158536)) (node (lf 3020202019) (lf 66526963769429) (lf 3219847) (lf 981894677043822664))) (node (node (node (lf 4630618117) (lf 972852293282758664) (lf 4630618117) (lf 4630618117)) (lf 20669939748) (lf 66527500755017) (lf 15301640216)) (node (node (lf 1695903) (lf 118760812511306) (lf 1695903) (lf 1695903)) (lf 12027736546106405347334) (lf 14093884496544902398014) (lf 1035922479409578028)) (node (lf 10403094669) (lf 130856783569098) (lf 3342663) (lf 14630518874)) (node (lf 1035923583015338118) (lf 50033349713947) (lf 100064618266648) (lf 8412670172889455689804))) (node (node (node (lf 319495) (lf 118757322850326) (lf 319495) (lf 319495)) (lf 1564735) (lf 7315497005) (lf 116555346771992)) (node (lf 11879456909) (lf 57730333810761) (lf 3244301) (lf 100062001102902)) (node (lf 6375596055) (lf 14698569875) (lf 3473749) (lf 983146)) (node (lf 10994466657705893576714) (lf 12913288357932668928030) (lf 12214919222) (lf 112158642618444))) (node (node (node (lf 352267) (lf 93469628776486) (lf 352267) (lf 352267)) (lf 13624713411) (lf 1007667) (lf 125355869110316)) (node (lf 7748434236364146507923) (lf 8043708269824413548682) (lf 3195163) (lf 1026920778652483638)) (node (lf 87046201075363972919787536) (lf 117112082825364) (lf 3457387) (lf 7114326080)) (node (lf 96768634421388) (lf 15369789603) (lf 9060728896) (lf 119855224127578))))) (node (node (node (node (node (lf 90117) (lf 8456585312) (lf 90117) (lf 90117)) (lf 3154468903) (lf 59930162520133) (lf 1035937874518523976)) (node (node (lf 1663115) (lf 111061815083046) (lf 1663115) (lf 1663115)) (lf 1017928978064244931) (lf 2023635) (lf 1026915279751872556)) (node (lf 14295408773) (lf 44535388921925) (lf 3244321) (lf 13690830912)) (node (lf 2886000675) (lf 14967054487) (lf 3359091) (lf 126450951569472))) (node (node (node (lf 1335435) (lf 96766150443016) (lf 1335435) (lf 1335435)) (lf 35737416622125) (lf 61029808136231) (lf 12214255640)) (node (node (lf 1187975) (lf 111063425695806) (lf 1187975) (lf 1187975)) (lf 117111478853765) (lf 206716307161192) (lf 8412670155297269645356)) (node (lf 48930482233365) (lf 6376005711) (lf 3408193) (lf 116561923440716)) (node (lf 125905692565667) (lf 66526963769417) (lf 3473789) (lf 8486529204579442917448))) (node (node (node (lf 11074084997) (lf 972854492306014220) (lf 11074084997) (lf 11074084997)) (lf 11437512784544503578662) (lf 7047258185) (lf 109955995140120)) (node (node (lf 2214731789) (lf 130856380121176) (lf 2214731789) (lf 2214731789)) (lf 57729259987013) (lf 3293443) (lf 94566456688684)) (node (lf 10335977612) (lf 1728595) (lf 3342667) (lf 15301640288)) (node (lf 7046750245) (lf 122060489179290) (lf 109960223064088) (lf 981896875395989580))) (node (node (node (lf 1122313) (lf 104464342564896) (lf 1122313) (lf 1122313)) (lf 12819284126) (lf 13503584176538181550126) (lf 8456503320)) (node (lf 1204243) (lf 119310502109321) (lf 3211535) (lf 7822338321638029361206)) (node (lf 14966595743) (lf 12544200349672429731860) (lf 3318163) (lf 1026930672914726976)) (node (lf 1417261) (lf 53332555800657) (lf 13422878792) (lf 116556689047636)))) (node (node (node (node (lf 548875) (lf 125352379498596) (lf 548875) (lf 548875)) (lf 7449600047) (lf 13134550210374361710628) (lf 981896878281670732)) (node (node (lf 81000834017446539126980612) (lf 11140923430) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 97926090784102505085681668) (lf 1728691) (lf 8486403088396713525292)) (node (lf 10256632912558071889926) (lf 59928820162629) (lf 3522857) (lf 15301640256)) (node (lf 15235063971) (lf 135254830153938) (lf 3408249) (lf 918844282260521032))) (node (node (node (lf 1597603) (lf 118756383326216) (lf 1597603) (lf 1597603)) (lf 97318457409680) (lf 1108016365720846502) (lf 1026920777309929496)) (node (node (lf 1302667) (lf 12751536190) (lf 1302667) (lf 1302667)) (lf 125907840311429) (lf 1007723) (lf 981879283881033772)) (node (lf 10404368998033136959498) (lf 7449731147) (lf 3178821) (lf 126457528238156)) (node (lf 125355399856260) (lf 14564368585) (lf 3383707) (lf 1035937873511891016))) (node (node (node (lf 13221601413) (lf 118757188632596) (lf 13221601413) (lf 13221601413)) (lf 135802505322647) (lf 109412288176133265261609034) (lf 109959216431128)) (node (node (lf 3288473609) (lf 118753162035270) (lf 3288473609) (lf 3288473609)) (lf 44535120453641) (lf 3178761) (lf 116560447045686)) (node (lf 2214846487) (lf 14698586323) (lf 3211601) (lf 1032288)) (node (lf 3288637449) (lf 6241869901) (lf 9060483096) (lf 1035940071327137868))) (node (node (node (lf 79174032212100) (lf 10738270240) (lf 79174032212100) (lf 79174032212100)) (lf 175926223028272) (lf 1958065) (lf 819749697295401004)) (node (lf 1812127763) (lf 14497161352) (lf 3326223) (lf 8412670160794827784246)) (node (lf 12819095703) (lf 119311307530437) (lf 3391845) (lf 112158239719488)) (node (lf 97318390292645) (lf 12986944727638820388896) (lf 1138784) (lf 116556689129556)))) (node (node (node (node (lf 1138821) (lf 126452293894246) (lf 1138821) (lf 1138821)) (lf 16040468655) (lf 15369781412) (lf 116557293273172)) (node (node (lf 112711552868493) (lf 118758665027626) (lf 112711552868493) (lf 112711552868493)) (lf 125907571876035) (lf 8121147495) (lf 918828888426643500)) (node (lf 819742003734659206) (lf 112713566560397) (lf 3375413) (lf 1032256)) (node (lf 12013887651) (lf 135254830104726) (lf 3506553) (lf 954873079279550536))) (node (node (node (lf 4630585349) (lf 74773770584072) (lf 4630585349) (lf 4630585349)) (lf 12282388643) (lf 1108016365720846502) (lf 14227767320)) (node (node (lf 1433735) (lf 14496235590) (lf 1433735) (lf 1433735)) (lf 8412670172895966150788) (lf 69826438225983) (lf 94566456492076)) (node (lf 981871590588432522) (lf 14966972619) (lf 3211591) (lf 125358553464916)) (node (lf 127005875298467) (lf 51133398278219) (lf 3539327) (lf 109959619477576))) (node (node (node (lf 1105927) (lf 104463671476246) (lf 1105927) (lf 1105927)) (lf 1107986125593821334) (lf 7315742765) (lf 112157300195352)) (node (node (lf 5436219409) (lf 118754235842640) (lf 5436219409) (lf 5436219409)) (lf 48933703852101) (lf 3326217) (lf 12214681654)) (node (lf 4228112411) (lf 1728707) (lf 3277139) (lf 15301853284)) (node (lf 1333122667527831560) (lf 1826911) (lf 900814492534374444) (lf 1026932872340865100))) (node (node (node (lf 109960827576454) (lf 11006705700) (lf 109960827576454) (lf 109960827576454)) (lf 4765294659) (lf 974931) (lf 116559775957036)) (node (lf 10403111059) (lf 99740291179273090748661770) (lf 3227927) (lf 100062672453686)) (node (lf 53330676293657) (lf 118761551708356) (lf 3359083) (lf 116556286296128)) (node (lf 96768634470564) (lf 7181492323) (lf 126452897726528) (lf 1026940569861783642)))) (node (node (node (node (lf 1204359) (lf 82472499068936) (lf 1204359) (lf 1204359)) (lf 12819226791) (lf 61029942616135) (lf 900814488306286616)) (node (node (lf 7527046280383705464964) (lf 11812012080) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 117111747322053) (lf 2023655) (lf 918828890037256236)) (node (lf 18143619768329) (lf 13758922892) (lf 3522869) (lf 126457259802696)) (node (lf 6778298403) (lf 53332287332377) (lf 3375485) (lf 981894677983346760))) (node (node (node (lf 2483200005) (lf 91268860657676) (lf 2483200005) (lf 2483200005)) (lf 20669939732) (lf 8121032807) (lf 15435874328)) (node (node (lf 1695919) (lf 13556842570) (lf 1695919) (lf 1695919)) (lf 12027736546106338197510) (lf 3195139) (lf 1035922480349102124)) (node (lf 10805747853) (lf 53331750395977) (lf 3457353) (lf 125358956118106)) (node (lf 1035927981061849222) (lf 122610245066907) (lf 1105944) (lf 8486457149184428113996))) (node (node (node (lf 581639) (lf 10067181590) (lf 581639) (lf 581639)) (lf 69823350956087) (lf 1957999) (lf 116556286296088)) (node (lf 10805715081) (lf 48933703852041) (lf 3260685) (lf 100062672191542)) (node (lf 6375858207) (lf 1744981) (lf 3490133) (lf 1032298)) (node (lf 90068884478223274941366282) (lf 14967070879) (lf 100064618348598) (lf 981901273442500692))) (node (node (node (lf 614411) (lf 96768163708966) (lf 614411) (lf 614411)) (lf 14161584323) (lf 811059) (lf 126455380754476)) (node (lf 1220629) (lf 927853687049044106) (lf 3277083) (lf 1026920779055136822)) (node (lf 10805821584) (lf 118761551593620) (lf 3285391) (lf 8053850176)) (node (lf 1433647) (lf 15504007363) (lf 918844284206678088) (lf 125351439925344))))) (node (node (node (node (node (lf 155653) (lf 8456700000) (lf 155653) (lf 155653)) (lf 4228243499) (lf 57731139018789) (lf 109960223342664)) (node (node (lf 1155085) (lf 11140726822) (lf 1155085) (lf 1155085)) (lf 1613893) (lf 2023603) (lf 94565114052652)) (node (lf 116558232961156) (lf 59928820162635) (lf 3277089) (lf 14227767360)) (node (lf 11208532131) (lf 16577667223) (lf 3391859) (lf 126451891093568))) (node (node (node (lf 1597579) (lf 104462731952136) (lf 1597579) (lf 1597579)) (lf 4362477613) (lf 131407143526567) (lf 900819985864507416)) (node (node (lf 1302673) (lf 12751339582) (lf 1302673) (lf 1302673)) (lf 125907571875973) (lf 206716307161176) (lf 954857686116761644)) (node (lf 48929945329673) (lf 7449747535) (lf 3440961) (lf 119860458373196)) (node (lf 125905692565637) (lf 53332287234073) (lf 3506557) (lf 1026930673317609544))) (node (node (node (lf 13221568645) (lf 82473304375316) (lf 13221568645) (lf 13221568645)) (lf 11437512780695877238806) (lf 8121032777) (lf 125351036977176)) (node (node (lf 3288473613) (lf 14899019870) (lf 3288473613) (lf 3288473613)) (lf 40136939708425) (lf 3449251) (lf 12214337590)) (node (lf 10738630796) (lf 6107603027) (lf 3457357) (lf 15435874400)) (node (lf 3288653833) (lf 120410617757850) (lf 109960491499544) (lf 981896876067078220))) (node (node (node (lf 4899151881) (lf 10737991712) (lf 4899151881) (lf 4899151881)) (lf 12819218590) (lf 16040911055) (lf 125352379449368)) (node (lf 1543675923) (lf 14497161412) (lf 3244303) (lf 918834385984782390)) (node (lf 10671579287) (lf 12544182333624451366932) (lf 3408225) (lf 109959216431168)) (node (lf 26941055131661) (lf 53332287299617) (lf 13691347020) (lf 1026937270387376212)))) (node (node (node (node (lf 548883) (lf 125352782151780) (lf 548883) (lf 548883)) (lf 11879702699) (lf 13134568224772871192612) (lf 112159514951756)) (node (node (lf 9887797121270329483274) (lf 130853024677926) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 97926681079912863791333380) (lf 135255098540210) (lf 900814491930394668)) (node (lf 10671546515) (lf 44535388872717) (lf 3309867) (lf 15435874368)) (node (lf 11476983971) (lf 122060287918230) (lf 3424633) (lf 918844283200045128))) (node (node (node (lf 7158066364012550996100) (lf 9127657480) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1466419) (lf 130857387704486) (lf 100062672109592)) (node (node (lf 1433739) (lf 130854635290686) (lf 1433739) (lf 1433739)) (lf 125908377182341) (lf 1007707) (lf 1026915279752134700)) (node (lf 10671579283) (lf 6375989319) (lf 3195205) (lf 13691076684)) (node (lf 1026915284114751620) (lf 14564360392) (lf 3408255) (lf 1035937873914544200))) (node (node (node (lf 11074183301) (lf 9932963860) (lf 11074183301) (lf 11074183301)) (lf 855784546461073558) (lf 109412288167125515646877738) (lf 109959619084312)) (node (node (lf 5435957257) (lf 6979977286) (lf 5435957257) (lf 5435957257)) (lf 57730333745223) (lf 3211529) (lf 12214599734)) (node (lf 4228128799) (lf 14295916739) (lf 3244369) (lf 126459138850916)) (node (lf 7046832165) (lf 6510321749) (lf 125353386082328) (lf 112157300359244))) (node (node (node (lf 900799099506311300) (lf 91270471270436) (lf 900799099506311300) (lf 900799099506311300)) (lf 175926223028256) (lf 1949872) (lf 11543248940)) (node (lf 10134659219) (lf 1663051) (lf 3227925) (lf 954863184614424630)) (node (lf 14966579351) (lf 119311307530389) (lf 3424613) (lf 116554675683392)) (node (lf 97318390292621) (lf 1859683) (lf 1106040) (lf 116556689244244)))) (node (node (node (node (lf 1204357) (lf 8456700010) (lf 1204357) (lf 1204357)) (lf 11745452199) (lf 125909249589412) (lf 119856096346202)) (node (node (lf 11610988677) (lf 11409358890) (lf 11610988677) (lf 11610988677)) (lf 117111747289283) (lf 8121147447) (lf 8412634126500250615852)) (node (lf 18143619768341) (lf 112713499443340) (lf 3391797) (lf 116561655005256)) (node (lf 15235113123) (lf 1777753) (lf 3539321) (lf 954873080219074632))) (node (node (node (lf 1409392645) (lf 972852292208951304) (lf 1409392645) (lf 1409392645)) (lf 12282388627) (lf 66527500755045) (lf 14630469656)) (node (node (lf 1695879) (lf 852038) (lf 1695879) (lf 1695879)) (lf 12027628456416746422278) (lf 14093884496544902529118) (lf 1026915280154820652)) (node (lf 10805797013) (lf 16040714443) (lf 3227975) (lf 14227947604)) (node (lf 127005875364007) (lf 51133398212635) (lf 1105931) (lf 8043735291414593568844))) (node (node (node (lf 73735) (lf 10066903062) (lf 73735) (lf 73735)) (lf 1107989974220062870) (lf 7315693645) (lf 112158239719448)) (node (node (lf 9731940489) (lf 999917871512141912) (lf 9731940489) (lf 9731940489)) (lf 44535120437257) (lf 3178765) (lf 12214796342)) (node (lf 6375596059) (lf 1728659) (lf 3391829) (lf 15436021862)) (node (lf 1400875) (lf 69825498701915) (lf 918828891312324652) (lf 1026932873280389196))) (node (node (node (lf 106507) (lf 130852890460196) (lf 106507) (lf 106507)) (lf 5570601027) (lf 974899) (lf 119858310889516)) (node (lf 12013723795) (lf 99740291233317385788735498) (lf 3277079) (lf 100063611977782)) (node (lf 10625756950164884619280) (lf 118761551708308) (lf 3391851) (lf 125351037239360)) (node (lf 96768634470540) (lf 15504023779) (lf 9329000512) (lf 1035947769519194202)))) (node (node (node (node (lf 1335431) (lf 87970057289736) (lf 1335431) (lf 1335431)) (lf 16040452263) (lf 61029942616103) (lf 954857684640038936)) (node (node (lf 253969) (lf 972874283515314224) (lf 253969) (lf 253969)) (lf 125907840344261) (lf 16577781943) (lf 918828890439909420)) (node (lf 48930482233367) (lf 1695823) (lf 3359031) (lf 13422641224)) (node (lf 368677) (lf 66526426865737) (lf 3391869) (lf 1026930672914923592))) (node (node (node (lf 4630814725) (lf 104463000387596) (lf 4630814725) (lf 4630814725)) (lf 20669825044) (lf 7047274569) (lf 868376)) (node (node (lf 7600842271574581133446) (lf 852048) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 1646665) (lf 3227907) (lf 1035922480751755308)) (node (lf 87971266199692) (lf 101553310987325458780586000) (lf 3195211) (lf 14630600794)) (node (lf 8486322024707295297670) (lf 122610245001371) (lf 1138712) (lf 954875278302806092))) (node (node (node (lf 1122439) (lf 91269800181786) (lf 1122439) (lf 1122439)) (lf 69823216672815) (lf 69826438324327) (lf 116556688949272)) (node (lf 11879456905) (lf 57729796874249) (lf 3293453) (lf 900819987475267638)) (node (lf 10805829787) (lf 51132995625029) (lf 3539285) (lf 1032312)) (node (lf 783720904639398026) (lf 122610177917086) (lf 900819990092513334) (lf 981901275455766612))) (node (node (node (lf 1155211) (lf 104464745218086) (lf 1155211) (lf 1155211)) (lf 15235326147) (lf 679987) (lf 11543593004)) (node (lf 5704458261) (lf 981896882577490058) (lf 3326235) (lf 1035927978309894198)) (node (lf 1335331) (lf 14967054547) (lf 3309935) (lf 125351439925312)) (node (lf 3288719403) (lf 15504007331) (lf 954873081225707592) (lf 125352379449440))))) (node (node (node (node (node (lf 548869) (lf 1035953266674679908) (lf 548869) (lf 548869)) (lf 7449468971) (lf 13134568226422340206660) (lf 109960223457352)) (node (node (lf 9887652990688889487364) (lf 118758396592166) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 46734412161093) (lf 1859795) (lf 7527172396562072010796)) (node (lf 1237015) (lf 44535388921869) (lf 3326241) (lf 14630469696)) (node (lf 11476967587) (lf 14967005335) (lf 3252619) (lf 8053932096))) (node (node (node (lf 1335443) (lf 9127378952) (lf 1335443) (lf 1335443)) (lf 11879702701) (lf 135805726941351) (lf 954863182198259736)) (node (node (lf 1433745) (lf 118760007204926) (lf 1433745) (lf 1433745)) (lf 125908377247941) (lf 206716307046488) (lf 954857687458938924)) (node (lf 48930482233353) (lf 5302214727) (lf 3522881) (lf 13690994764)) (node (lf 94569074278532) (lf 66526963769369) (lf 3539325) (lf 1026930674257133640))) (node (node (node (lf 10000375941) (lf 87970862596116) (lf 10000375941) (lf 10000375941)) (lf 105015642841239) (lf 61030211084363) (lf 109957605818392)) (node (node (lf 5435957261) (lf 15972810856) (lf 5435957261) (lf 5435957261)) (lf 48933703852103) (lf 3514795) (lf 109963377180726)) (node (lf 1302559) (lf 12470404363979179180050) (lf 3490125) (lf 868448)) (node (lf 7046832167) (lf 6510321755) (lf 116557292929048) (lf 981896877006602316))) (node (node (node (lf 79791760533807327459983364) (lf 118757993938976) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 105015575691422) (lf 16040911023) (lf 100067101294636)) (node (lf 1812111379) (lf 118760746287240) (lf 3260687) (lf 8486421108292781178934)) (node (lf 12819095707) (lf 12544200348022960848916) (lf 3490145) (lf 1026932871938015296)) (node (lf 26941055082509) (lf 12986944728738600517712) (lf 14630871130) (lf 1026937271729553492)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125352782266468) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 11879702695) (lf 125909316706469) (lf 112159515033676)) (node (node (lf 9887797121270128132100) (lf 972868785957175334) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 112713432342723) (lf 2023543) (lf 7822338316140471222316)) (node (lf 12282159251) (lf 100344827939109294114947140) (lf 3326251) (lf 868416)) (node (lf 12013854883) (lf 135254427451542) (lf 3449251) (lf 8412670170690432434248))) (node (node (node (lf 872488965) (lf 74772159971336) (lf 872488965) (lf 872488965)) (lf 450611) (lf 135255434215590) (lf 13422362648)) (node (node (lf 1695883) (lf 13154189380) (lf 1695883) (lf 1695883)) (lf 7822338331541218279556) (lf 893021) (lf 94565114314796)) (node (lf 14698143899) (lf 7449731143) (lf 3342661) (lf 13691191372)) (node (lf 125355869642884) (lf 1794139) (lf 3441023) (lf 109959216709704))) (node (node (node (lf 13221666949) (lf 87970996813846) (lf 13221666949) (lf 13221666949)) (lf 1107989974220161190) (lf 7315742821) (lf 981896874993221656)) (node (node (lf 3288604689) (lf 118754235842630) (lf 3288604689) (lf 3288604689)) (lf 48933166964745) (lf 3227913) (lf 125356540198966)) (node (lf 6375612447) (lf 14295916691) (lf 3260753) (lf 15301689444)) (node (lf 7046733833) (lf 6510321741) (lf 9060679704) (lf 112158239883340))) (node (node (node (lf 900799099506311300) (lf 96768029491236) (lf 900799099506311300) (lf 900799099506311300)) (lf 175926222913568) (lf 1007735) (lf 109962706092076)) (node (lf 10403094675) (lf 58829979623499) (lf 3162391) (lf 1026920777310273590)) (node (lf 14966841503) (lf 117112149942421) (lf 3457381) (lf 1026937269984591936)) (node (lf 95119232770189) (lf 6913040483) (lf 1106046) (lf 119854821277786)))) (node (node (node (node (lf 1335429) (lf 11141079078) (lf 1335429) (lf 1335429)) (lf 12819226795) (lf 15369535652) (lf 9329164394)) (node (node (lf 13758472325) (lf 972870984980430890) (lf 13758472325) (lf 13758472325)) (lf 125907840311491) (lf 8523800679) (lf 8486421102795223040044)) (node (lf 13745439023113) (lf 13758972044) (lf 3424565) (lf 13422559304)) (node (lf 1351717) (lf 53332287332425) (lf 3187075) (lf 954873080621727816))) (node (node (node (lf 2483134469) (lf 74773770665992) (lf 2483134469) (lf 2483134469)) (lf 100067571941522) (lf 7047274597) (lf 786456)) (node (node (lf 1433759) (lf 15972810822) (lf 1433759) (lf 1433759)) (lf 98531217785703672605851654) (lf 14093884496544902529086) (lf 1026915281094344748)) (node (lf 10805797005) (lf 16040845519) (lf 3260743) (lf 14228062292)) (node (lf 819750800901554310) (lf 52232909840411) (lf 94567328481304) (lf 954875277631717452))) (node (node (node (lf 188423) (lf 111060741341206) (lf 188423) (lf 188423)) (lf 9076653868811560468630) (lf 7315693613) (lf 1035944469373550616)) (node (node (lf 10805715085) (lf 1071975465952804952) (lf 10805715085) (lf 10805715085)) (lf 57729259970569) (lf 3195149) (lf 12214845494)) (node (lf 4228112407) (lf 14698569923) (lf 3424597) (lf 15436071014)) (node (lf 58826892337187) (lf 12913153249393756454942) (lf 94567328989228) (lf 112158239965260))) (node (node (node (lf 221195) (lf 972867686445547556) (lf 221195) (lf 221195)) (lf 5033746499) (lf 1007715) (lf 11543511084)) (node (lf 14161240211) (lf 120410416455883) (lf 3162395) (lf 1026920777712959542)) (node (lf 10625756967207516225552) (lf 972894631594852500) (lf 3441003) (lf 126450683084864)) (node (lf 95119165653132) (lf 15369789635) (lf 9060679744) (lf 119855224012890)))) (node (node (node (node (lf 1597575) (lf 90169080578056) (lf 1597575) (lf 1597575)) (lf 16040583343) (lf 57731273252903) (lf 1026915279751708696)) (node (node (lf 81605370723245044590002182) (lf 107764890763326) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 112713432342661) (lf 2023607) (lf 8043735273822407524396)) (node (lf 48929945346057) (lf 5436465227) (lf 3424567) (lf 13422755912)) (node (lf 827429) (lf 48933972287513) (lf 3416479) (lf 109959216627784))) (node (node (node (lf 9463472261) (lf 118756651761676) (lf 9463472261) (lf 9463472261)) (lf 1499191) (lf 66527500738633) (lf 983064)) (node (node (lf 1187857) (lf 122060286967896) (lf 1187857) (lf 1187857)) (lf 44535120453701) (lf 3252619) (lf 94566053920812)) (node (lf 10738679956) (lf 12396576851988690042896) (lf 3244363) (lf 14630715482)) (node (lf 3288653861) (lf 122060489244874) (lf 4295163911) (lf 954875279242330188))) (node (node (node (lf 1237127) (lf 104463939911706) (lf 1237127) (lf 1237127)) (lf 105015575691422) (lf 69826438291503) (lf 126450683084824)) (node (lf 11879587985) (lf 57730333745161) (lf 3326221) (lf 900819989085880374)) (node (lf 10805829783) (lf 48933972254741) (lf 3162463) (lf 954873077803057216)) (node (lf 94569476931722) (lf 53332690018385) (lf 918834388602028086) (lf 1035944469373648980))) (node (node (node (lf 1269899) (lf 107763280150566) (lf 1269899) (lf 1269899)) (lf 14161633475) (lf 13651140118577370775602) (lf 11543707692)) (node (lf 10182981044251920580612) (lf 981897982089117834) (lf 3178785) (lf 100064014827574)) (node (lf 2885984291) (lf 14564352151) (lf 3342703) (lf 125352379449408)) (node (lf 4228259887) (lf 1035953273856082082) (lf 981894678989979720) (lf 125352782102624))))))
set_option maxRecDepth 524288 in
private def p16160 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xfdc01649038732240c1b04957844e255a49cc93904d9266612c826c932f12c423784a4932b24c42504993843226460c381dc931f01ec03c898a931b24c4252498b87e211324c4c07d01ae02f24c3c015034d261626b853292a32544033498386a20efa4c0c15f02f525fe4b3813c923301e4102891890af215c451497d86920dca4bdc3230a5125e602f816b017925de01782d5061a019c4bac943011125ce16d806709a615441a0497182da044a4b7c3c7098525b6109822a92bf017c4af412982a604a2478c16f11e124161d583491209254e1f2833c929f09cc15a494d82ea022426b850091e3087c478492389da1362043c02f0182021a48bc30d0111243617180708b5713bc0754523847223fc291826a8b4f0f940ba45a5925213d426045a380560ac22d0c0070569167e06883e50a52245a2ccc04311d9165e0b5891281d70544075892889bb0a742084087810e13740ed427d84fa09ec246458f82aa14a22c3c0db0b07010447645478a8e167212bc49f04ad095624f824e849b0934242825489ab030c26a4581864625322bfc4a91245098e25482628213052c084457d8642254a274c07509d115ee254890c897312a425c42d985b60b62033c05500cd1136255844c889712ac225412980ee04a2045c0750115023e03a808e83b701e40ed412b80ee04aa15bc05b056d021e03a808685e701ec17942b580b60ad215dc05b05750ae602d82b88217015c08542f180f60bc2044c0750111023603a808c85eb01ec17a44b5895212d225bc4a9096d01ae02f806a8a3f163c28f456d8b1e15b22b4c59f0b0514462cf8510897b161c25e44ed8b0e13b2294c597129d149e29485268a3714a428d450b8a52142a2b3c5690acd156e2b4855a8a8f15a42a345798b0215e22a2c5810a8914ee2c0853a8adf16042b7447f8b5611fa2b9c5ab0ae51486290857e8aa314842a8452f8a4214ba2b1c5630af90d1e2bd83468a0b15ec28244bb8b3212ea296c5990a5912c62d384b08b3b169425845838b3a12c22a9c5a30961130e2d084b088ff160c23f43478aa60d1a007c4c3001d1306260800e897b12f400744bb8976003a4b5c21703c124d6030893485f3020c17c409b80fa026a0dbc061036d0bee04182fa85fb020c17e41bd80c206f20ddc061037506e603081b883c302040f041dd810207720efc08103bd044e02f811280e70174039406f80ba01ba475c04511d5238e02f803f11c525a60af891380be244a4b3c03f01aa23b24b2c3dd12c70d441e248579106090442b45438a42150a27bc59709ed25860cf88e692bf057c05e48e9830a06aa273c21908d10ee602e804300dd0ed61dc83b511d1027e273809e92bb010c41749518a62132a270c09f12a213824adc12702e92566299853d8b3214f24abc229017924ae06c892a85ff020c17f472b88ba1caa495c061041e02f20bcc92b02f12556180833e89d300bc0454463813e13a42b1857d08c5254e02a82cb056d25462cb8549067d13ae275809e8213015408d810887230f841c8494f89c2027a2c2c59f0b0a11fa4a6c3e10681252e04c81f69223027c48881788a1b158c286491b8102246a4a2c187128925260c381f48a73148429c44e389c6027a48cc09f123204a21c8c09f06820e442704937810224da4a3c93904dd251604081eb03bd250e26784d8921f01844874941842209920ecc07903b114562cf8514927f0894137493d8aa2148426f44dd8a1a158c26e493b81b207c411549398b1a149249bc18d042a078249ac20f036d24ce25189318962162c2cf859c8a131604284490f841e243a41ac491094516362c7858c8aab167c2aa45a98b5616a441a492f866e0f72496c185034d24ae28184cf8b0e133a494c0570211249e48084a2924b010403645158a2a08e226bc59909ad23a623f84b111d2160a491c4c9106913560a4809f011213842cb84d4924300fc020814289cb139404f45358b0e14d2035c04100d513ce2c384f289df165c27744fb8af613ea48fc21b04a524760b3814089f3166427c491b830e0782298c5970a61246627c859909c5245e27f81749223244427f4915814a08aa25fc09f09ca12fc2798108922703b408945758b5a06be2cf8574835306a400b81ae9223165c270490f830a06da038c05d00e1243624884b71217238425049098056069a483c4b7099316a4264859b8b3612c2471c0db00d504ce03f813284c71244471426184c602dc130490585360dca0c7c18f03221232263c55b094a131c2c94903850a0c6a41ac491106924062c588ff8b3e1452262c58d098a149413548fd831600b225cc499097123ee0b9826c8a3b16ac28e48f387ce15542cf8564906b12a425c45138b5216ac2894517847612c447985168aaf163c2ab48338b1e145a418c01500520aba417c05d01ba01aa166c2cd106a0b2441842cd85b220dc166882e85b30b64163883280db017406d806c91f3001c002800106420b1c15a810911ef14dc27ac57b09e923d60b183dc815f02bc05a802c91e7163c2d0418b8312062c24648f1866e02f2477c0db11db017403548eb81b60174171806c8abf165c2af43918b2e15221c6c39109060e32474c5ab0b35239e251840911cb162c2b5c59f0ad5238e25184b711c3162446fc5ab0b51237624a84a4869f0d341a7802c91b7129446cc4750471) (q (ReplayFast.packedGroup 6 0x29e653c838c933b2a8c25242a98552267255bc8290c112ad641486068be320a42f8493984b624e2302c8290c0927de09989f682cf059c13249038732240c2534ab3853a28e2558c0fd04752abe1c5848714cd262e227898a955b11f411c4aab8932096c25b49038b1615544814aa989360e2a219c49b086506560ca818708252a5e54b85ae954f0a745064a87894a162c47f8555150d0d8e23e8362954b28cc2534a8f89522a3a53ec58b094515de2488a7d0aed2a8e218858a95430d5424642d9875a0e2a166c2cd05b125861aa810f13611e0e22089608db71e1c3c18a010db52a7e00c81aa953b02dc0bd45a98b52129254dc51b047524e649c88dc95330a741744a978b1a20d254ac83304752a4e0ae80bc95230aac18d4a8f8ad2162c41a4a8d883e242a507c4a90ad2162c5074a8b872e0e643d3491b923607e22fec8290bf92a263a2845d0e952a1e4658362943712a4498c4911319246649884a688c30cac230415382a6246216dc0cd05b510d621a8a1a929b030c4a64a21819a2882500c43b1401256e064895a950b037c4c045c3872a170a51bc037146d245e063891692ef031c4bb458181a21602535c16914d52a0e12d84b889d3030427440f782d203da2ebc4590bad2a061d5897c94ff0cdc10c80bc94fb16342514a7b830a06da53cca0b12d129de0c281ba94eb002c15a4a73891210ba41bc48b04a50eee19b816f07b90b7645d88c708922252168c49d07ea10a2166c2d105990b66168883705b220e2168c2d105b903de07b83ba85b70b6c1f2834094e30d2c1e04a6f891a09f4536c3fd0059242e248890b096929ae19983bd07b929a606f817a8a1f006413c850e94cf126c2144a65841e06e2531c2d3061a00e4063832104e60b0429985350a5a1534145839b0679298629a82b49437124c1f78a1b0945297e22a88e68b97172c1cc85ce94bb0f241a2836094af0f241a28a5694b712d447084a4929b00d44a64a59834e105252bc55506c12956281817494a7052c528c0e51251293e0a78174949b056449440ff806a030c07f4a4b86920de2520c061147f126c2174a3783ce022a480c591094d0d962aa83649163017c2438481072520a602e88b1146e290441448b19162017451f48cf920208ea168c2cf05a123362d48834919711f411d42d185960b4446942dd91960b6c16e88ce9197232c16f88cc86d3162c2aa8368801314dc29a84f509ca00244944a4987e2113c2044a4787ea104a522c48709020e3a26ac07709a910c647f823c885b10c4240842c948702c4051817a94830b4445e4a3780ba28dc51fc82705ba22d251ec49b144528ee24884b49473026418d4a3785960b2402e882c946b09dc1784a338a2a162a491c0b1014605ec51240ff8112248c07f4a31879a0fa2512c05f00ba2892517c4cb0a620ad24c2c9850111184607e83688a4708bc29145198a3208e22e1c5c3145a18422e1c5cb0b8628b41cb85c6945702d4058805f14560f72516c05f06920e3a308c611073e0e6c30046118c220e942fe4a2b86a20e3a514c82b023a206a512c847144a206402f805d144f045440d4a2580be211c02e881c908f211c08d81211089211e4238117109d16ce12d84b904d6149c2d948658c02170c0b985f090ab017c02e8855104e046c432486f838a07044374a2380c227fa510c4d10a6e0b2c15a800700cd0b0613982c10569143e1b98104807f00fc287490d808a243250fc3130ac709e417c454181ce04aa1ddc3bb0265118617984610ac61502290c35305021232287c0d500dd076e0ed850f0a42118250ec33505020bea50dc58b0ad6101a50cc459061d285e1a48a15893e1232509c04100e128461f8840693e711cc23a89f28aeb112c2ba84b4941f12442504a0d87ea10424dbc413082201444db43118aa615141884a0b893e0e2a504c09903e9281e14982a50059281641082c590fe0b144404a0390f2220c224888c940306c444549ff87ea10ba4fec8951082079444d43c3810601fc1e149c5938a0fa2307c4590c1d27ee11d851b0b2a12922ebc4510bad14662b7851893f308bc11d49f781f6050a4fac49b071d267e041807d062d16761e683990b3a130c2ad899e8c1f114c30749ef810601fc4f749f386c608ec28d855c93e301f403f814093df0d2c1e249ed80fa02040fb49eb8aa615bc20349e987ea12324f3c013004606aa4b1c08300fe258a4a1c02f00ce250c27449e581f608ea4dac9b506c1278e10a818d0371278610789da93bf012c04d49dd8326065424649db830a06e217ac32704ee0aec4ac82f493b3074444549d782c202f24eac0df02c602f24e9c841006a21322d4c5a90b11274621c88d7111e108c46748e591ca128a4e7c05f0719273649888dc92a3254415a49cb805e0c1c04449c9809a04124e3c211045527162b3859c89db13b407f44bf80ae12fa4e1c05100590ade1fd849d0919097e197841b056d085e0b3821704bd27064198524937f02640a249bd86960dca4ddc09903f126e60258313136f09e415749b58ab616724d9c34b06e9263e227898e9363127c1c949af893e09424d6c2a106ef0d241bb427b890e104c208805104f60aba4d5c34906e915962b283e693530a8420849a787f200b24d2c4910949268e10b82649343162c252499f8b1a0d8c23984a4933b040c1bc499b87f2) (ReplayFast.packedGroup 6 0x1e14113876b0532012c0ca809100fa0d2432d80f9082612041fc88b1005a0ce41c9810d0179196e209848107f228b43f740f987a61dac1a48785044e0a640258099032a00fc03e839506e20e0c1c0841309120fe40dc825304c21e1c43a80f90d92196c58686da8cb7196c36a46c990e2070c43e465b892212942c4859311be159c54186230d921b343638173079e196a1a9c6e115e903e655b802d01f204c435787c906a6215c3af8af7131a111c21d881090eb22340e188748f0f222c41681c110e51e160ca846c8cb70cec1f543a591b6196c1d287e08ef310ec30147778ef211743bb477b906a242c2c985670e562a241e78a9707cd1dae0258099055e0fdc20944c989522c3c3c3877b0f0a1dac56783cf08a21322587c90b0e1e2c3622e870c961720d4466858904b6237c3698acf0da12a265448746952f12a424889950e560cec228871c8e571cac3964a3b8eb211743aa431186760c423e0c3cd079e1f02187c451061d23ce0e581bf104106560ca881388d607ca0cac219032a0782402ca0706ab127c1aa823509191fd6416889b038a222a3f7c34f005a04041ba47738aba1e422adc55b0ebf1ecc21e88128ab71e442ad8a5d08761fd21b4c4a506d21e4237ac80511e61fba12bc3bb07ba05b412b42878e6e1cbc143871e8ddb026418b439d8dea1bb21cbc39d0eca1dcc1cb877a873b1d7c1ce83990ec120163d987ed072e2012479c39d07321e82411c87b10de208a42dc04f02091b5612d86d48f2704444d845af8e6e1cfc397874911e61c7a28fc51f0b5d1bfe05480b902f51bf60b0826483a3074443d81c910451b860b1813e86a71bfc37084390df90a0e1a982828daf15e436b45d98bee10ec2f9424180be22ac445885b04821762344c05f01620994126465986b20f020e8c1c703a2208230eca971475186e30e839d0742186a30ec68907521872324c659073a0e8432446598f260ea432c4b09871e25c41c54ae385d62aec47645d383422b8a226c8290ba507560ea82ed0899112e1f8844a960f12a425587ea960b096c1354435850a10d2262c4c511b9146626b808c87d30f541f44517845e27341ca837501f6145a204c519081129b624d848d10670fec53645a9892216a22b6c56f081110362b68833047a08e407d847b081a0de2565c39513552ac61d589aa92030684355456f8ade24024d0c49513411a9622b844f0d491f7656587e28aaf08bc558439b879a0f1c3ee4363873603f426185170aae0d8a206c28508191a861e686a08a272a0c289857893830f1c2b447d381b6051211dc8fb138208ea34cc7d30d312c0e02381049603104402881a68f2b129447084b6874b0e943ca4ac382e62b0c258457786a612321d8c3b10aed23ce143833b072e23cc52e4aff8096050a57dca07082124260288909055d2ba625484ab10291f6e19982fa8f870f3c54747bd94ce08740db47b58d22286a2acc3a113e515163e187b4861f0d141778397050e0cec1b0830f0a8a1562263c495098e2972347c68f08b21144352468f8f7a114c34747b78d1a10e435e47b58f6e0f3c1e387b48f6f1edc1e587da94af295c34846af89562ba2355c9970a3608e423c847513191a46355845108a61a42349c6af08a2114c34946af8f9a1164357479188761e4246dcafb0cb515761cc839d0742191a2adc55d0ab6146c2c988da8f2311143c84afd87f2069a548c04d0285025e04b8a9095f70e6c1cf879e8fdf1f8c1d187968cbb1f8c1d3865c8deb1bd41cb86de8edb08bc24a824287930f341e487ee8ebf1d7c3b64af9844a09aa3afc3a30ebd1b6636c8a010eed196e330864b072e196a57bc491092a124c37e49f181620f7445840ab814202ac0bd89f08c9f0f3c1e3864e95eb04fc0a180d702f5265e2ca899683bb08340ee4af3854e286613c82fa8a8f151c50c4af195e21144229869c95e31b0422c87d88c9b0e9c1d1864c95df0f3c50d4aed95da1144229869a95db1afc22c87d68d571aac22c87c493cb0d0c23e89e495d7067411c43b1887220d4547858911be0ec456749e593ca0de2574c4a9095a1fda573c19d0af12b362568acc95cb09e417e4a95952a11bc23c89fa95c720d4473c8e70b1611ec28a451988ea1462570caa3094d1f1e3e383cb078e1f3a3e3c7ef079e1f1a3f8c49d07fa12323e4c7f1078e0f3c3e447f18fa20f2c3f84577887215dc35a4adf81f627e254ac98d098611d454a4add89262002537c49b14dd1a0e2278682958b02ec5624adb866a11b256cc051009a0de256bc467036d1ee6228844f0f711a8634f83c70d412b5626284a291cb113c4728a10957f088455f4ad388ae15a246cc51b11b12b46249898c959f117424b84b4959b0d144da49a1845e16144d047c387920f441e687c295970f241e687f093e703f44f9468388a61a0a564c485091210a2563c46d085a0ff449a4ac5815208ac23649a7882e104c15589a6950f116c5434ac38a4e24fa560c489082127a624f89e8946728cc46e4abf82e209ba543c22108d929660d08579845e08e22a9c5530af21ad23e9c44f14b10a06015801905011ad61f9845d08951a6635a845708aa1a6235ac6b508b21f4a52cc45308a21a52140c28104f229624f9c9f3150d2af6228844f0fa9232e14083fe86cf232c1b34abb85ca01141754ab990521802519c22f1465))) (q (q (ReplayFast.packedGroup 6 0xd44537430f8e26065404883170c0e29a4300860301220504535839d075a1daa0cac22b0c0e088404885230b5e0c3c13d819502e21324578826f0a4a149c2c68997094a1f0456e44c9928e26920cac141028a03bc07d8133077e0f4c264819507cf0f9c222869e832b06540ce8ae0899312a43bd83050f221cac2ba8a8908b21672187c523045616bc30380910e2626942c9856704f61a440b8830f077e0f4c18284c90eee28c43c846918e2605040a280ef02660efc1e9839d0991196609886588d170d4450a45af85020bea115c0bb0455156e37a87730ab616ba291ca0d1212291a1cdca6b02790b6616c839b050e1dec2598522850f2bb439b8287159a1cfa30ecab70be22ad4414826304b61772303c0b71229180e35489c68c031e544b6422b815208aa0efc039122d061e0c381de8a47148c2d741898912062458045ff82ca03cc08945fd804e261a2fdc279005916be3498a8e8a47242c1ea8691151d0e6e1cd8693141e1d221cdc52307361cfa2adc3990d1e2a3a291c8cd07aa1ed228bc637073218ca1cdc3d50b5d095e2ba867507aa1872057c27f05f102460488417073607c40d1804904ae0244506807d0822121c1fb8379020202ba1cdc049073510e622e86028783086c0dc439d8e1a10e438042578a46012412b839b8122069c1fc841085b31bd416c430f8a8a0c3a16cc39b0d5e2bc448c875c84af145c1fc8481090e0e7404a8099012201f416c839504ae11841e08a2b0059095e1fc80950132095a16cc51707f20e7404a809900fa0b64230802d156e18142fe8829156a17ec55c8451079a286a057c0af0ebe00b216cc0990a2e0e741fc80950122095e506807d0a4607c417e8481090e156c16c825708d9156e05789f10059148e04884168a2f024420844b7914e22fc25988c288c30d6409883c107bb1f6c1e243c1877e0f0417d8131015d0e76048836b87ee1042097c12f07810c3e38287010e121c1c387830f0e050b3621d868a81f30eb4505409b834e061451f4091813603e404883f5148e012c0d38185059a120c21742cd8096069c0c48027003a01f453740f98122291c025803f00fa02640d181f108da11941b582990fde2bcc5118ab70c0a03e41668483093a12a42ff85fb0c02181c2ee83c708a2145a1b5c091148e02640d183f5009601f4157883104f6007c11bc49b14de0e3c2178249046d026e0488a47009601f41d682a706d6026c4ef80a3034e009c0c48a6e81370eb41b582990122291c02581f1013611b21cbc49d0d62123207bc6d50e21026e52381f108ce0fd40d1803f00fa290424d802d091a08d40db865a812302440f1809b054e277c06c879508d9032e222843b0e3502ce0188066813702440f1804b1372032c11080d9013608ac1808297016602dc05d81fb041a084c107821107ba065c1d689b9009603dc1cb86f50aba1a8436a852307390f7603e8413134e121c24083ad05b22914079896481ef230c4608893116622e413b841b08921182065c09103c611b402589b90f2a026c14b85e301ee0f7406583618aba0e92065c1e30096069c0c281970f2a026c180845b13720a1401f83ad059a1c7c254803f010a124418284a507a6162c2c485110aaa237c25b815b01961e4452e855b0ad20d842298343077e1e622adc4af079a07a411287608197234441c88d3111e227403d831f00aa032c10484e081ef078c02589b90f2a026c14b8285007e1bd41ee8197034e03dc2ad82cd0d3f1e5c3d887ad0f420f34255845315a21eca2adc69f130503de37a855b01ed0f7603e83dc81ef1bd41cd80f708e61fac3f683450ff11fae35784a7131a162c22985550fd629743fb47f582e624fa3c2c785103e21bc43647dd86960efa2aec55d0e620e8c38a47b7936a1aee229875881ef1abc1cd86bb102a03dc3f646bb894e1aec2c5439b87361f7235dc55506c215a422987ea8d53029c05282648bc720a42f146a180fa19be24f86890d62093a07bc45313690246025809101ee036404d82a70cdd1136222844c8cdf00fc33783ad05991a7e1be83810315186e24f8aa081ef024423680f706262874209804b034e061401f865a889b10f435d43e78f6e1b0a07bc091089a11b4025803f00fa1e5404d82a7052e03dc1f38a770cb50f9e23683dd8826269c243848105b2095e1f3833702d204c41ee40f7889a116c025828504ae104c0cb81a7031203dc4c1849f091a0d0c30d86a10ab619fc2488791094a0c142c585550d3e297435446a18d421a0207bc3e701ee127c0c54257809601f4243848909020fdc1fc802d0d920b641f383370262095a36dc57506091afe57b898c8d6308cc36d468980c202cc34445758cf6117433e4497870a0dfc24641958d0206543bd86bf08ba1aea0cac4a912161afc34d86bb06721ac457683f3092e06542ba46a18cfe124418284a10b16155433b869f8d420f541b0869e8f2b029c05484688c37186c1d2478591e6208a3b5c8d7119212cc46a46db846a00b2048c09103e2068c36d475f81661b86234846c8db700fc236865b0d9308740dc465b83a21fd22d8c4910f290f9e19b8965016e11a219cc4b5092e1d52182c49114b506562d8856711be0f3c1f383050b35024604c804b00fa02444dc827915e60bf405a833306960f04098802d021b0fe420940f986960f1409c89b28123) (ReplayFast.packedGroup 6 0x2ac0e8837114821fba0e8c143028a05740bd822908da08dc0fa41a78122026c0438241034e068c0d280ab03a21a2414042879346058448e41d183a2026c0488241034e068c04380ab034a0a061a7837902020dac016424184821a2404d80870156024414c8257055a00b4080814301e60a0405d822703ea139c236428182ce06e412642418136021c055825704c206ec1408ab510521de412042818136024412b828703ea0a040fc428781360a64156809104ae00b4080827b828605140ae8a6884af0fe40d1841283a32adc55a88290ef207420f5c937046e10aa043c09b0122021c52383f5034607ac0fa8237126e10ca11bc46703c107ae04381eb148e026c04880ef050e02e453441eb8136021c52381a3034a0fd4506827b075a20c4157801f004a08da043c09b0122021c12b80ef03461bfc0f582878346069453480b102c61bb451c80f9052e196417f40878136024412b81a301de1bfc04381eb83ea07840c1c0a7153904ce0ae8132810f026c0d2807103c602440f589e108d60c3c04340ef828a050407789c8810f0eb404383a50c921dcc16e4087912622e4443883f1056230c10181830892021a140c94503c208642364257821a032a0e8c8290c3a10e430241a783ee07e420a822707f207820c4c49f0aed032e0fb81f9044e078204dc1d1141a026c52380510bfa069c0c4801d0046032a04dc361013507460e8809b072a095c04d81d1074a0e542ae8257854e25f20e8c09b03a21d74326874a83a3026c1ca825703a226f41b041d189520a0412b809b0aba27bc14c82ad06d21f741e981d1072a0b820e8c071082606240d381850d160a1c58581d1044216cc34f42878db20e8c1d3864284af026c1ca828712fa095a143c09b0122095c1568299072a0b6403f828705c312041fc85c30fdd0b661ca814102860dbc37f88f514f10a1e20985fd026602dc05c86070dc1095e2a2855b04ae19fa098c847103a289c40c40cb869229ba04dc0cb01360244098831b0eba2bc419c828705c20d2c1bc8411082e040c57e42878d3a0b6435983cf123104c6065809b156e0a1415382870eba0a9c57882ad05320b844f7834b06d20f14098802d07f2104c0c5848f094a162c47f849f0b390ce6255875a85c31f240ce86aa850f1b0c34e82d90d661a34253833b0b2214ec17080650c41032e04d80cb141a291c14282a7055a17f40c481a7003a008c143834b14dd0a1e2548287073a19fa143c4a909220a1c166898d062f0aac39c83cb0e4d0b3622c84530e590aae1e383cf0e490a1e33e86710cee114457740cb8136024406582a70635032e25480cb050319fc57687110e921cbc31f83cf1585095e3e384a90eb21cbc39f82ef0671032e04d80cb05020a1c3ee83d3060a12a412b4287868a16ba140c2870136032c1a583790206040407d89ef0bc60b3436d83d30fba0a0401683f9082a065c57042878952026c14282ab0cfe2bb41d8871f0e921cbc19d8317079e0bb42b482870fb90ec6254839d8eb21d24397873f05de0c5a155c09b09520e7406587dd07a60c143bd82cd04af1cac5448459079e24c2065c25701961dec15586930e8e1ce43a283b10e2d0aae15583d50e49095e1668256878711642298768873b026c1b4caf3068b0cd456243178e3e1cbc19d8459079e151a155c4590f850a1e1e98564832b0584354817a8137026c3ae819501362ba455a8317141a291c14282ab0bfa06240d380230cfe13241434317832a026c57480910cfe0c5c18c82ed06890c5e0ce828515d20c5a1a2c7370e920f3419cc75908a6166c2b986b50ea90c5e39b8749079a0c5c55687b6862f146c35d84b0850f1cdc1e487b7068a1cfa0cac09b0eba026c5748aed062e15a42d68523032a09ec14383bf07a628ec19c4287850e0c5e18b87e1079e1efa18bc3cd07a21f3a0cac28105fa16bc3ed822b096d061e3e087e307a21f4207cc0830bf5026e0ca8091013603e42918187062d0b66222868c830f291c2918a0d0556069c01181890bfa2adc0c340f981360f9c0ca809b01221a041d68368813703e45068a4707ea148c155809a830f132430040f9832a11340ca82d9030e0e741a880f9078626942c488df15561a7a25bc27b077e2b6c2d74187832a061c226c3d3060a0f0e22d846c830f0b644c182d90cb20f0c2f1819501220a0422689a7030e27f416c86590bc60f0c140844d134e06240ca80910cda0c6c207846d08b615ec3458574889b0a0425b830e85b312440ca80910c020c5c16c4369913a210c0f381e510ee061c44b42d9832a02442a282d906d202dc05c86e086d30da420b84110bfa0fe40998a91034d0da6142883113ee0da2166c44d059918061408adb05fd15d612d866684af095c33b44b7817602e413283350fb60eb425b430f85f60fdc4db4195845602440ca830f141a291c14b82ab0bfa06240d3801d004615d418b430f832a024418b8691061e12942538493088a1eb2187c69104560a0417f85e30c020c3c0ca822101221654293826f02e2180c4f087570e420eb44e8469184560a0417f85e3061e06541108091134a1654293826f02e2180c0cb86908d3f10ec3684691934a162c47f814501f608f2301c083134e04c40a0459d8d02067436b430f832a02442f8830f062e291c50682ab034e008c0c485fd052e08ac2bac2ff0993)) (q (ReplayFast.packedGroup 6 0xb421abc48d06b20d5c0164433808606ac1fa84328a3314642a542d194ca1b24236421d808606140d5821d00860284476421d85a2087453d818500ba281c364842506a90b46021818500ba1c0c16881b9015a06ac20788048e07061453b80430356103c5334701864a0d02168c2d1008623a237ac049035502060408a7e8b1f01dc2c746e191ba238455546db808a0aca136c8c704da222a36cc07903fa139236bc6a112b202c236ac6d504ae281a36ac4111336069420b46d18da2140a2dac0ad0d6216d2368c4f301d516d624f891f0b691b0e12c82508413122410d42058412081443c46bb803e28b22e1c5c30ea51aa62448485091627740f544b3829212ca305c0d10c1516be06885ae88c3009c23041c5838a2762350c3271469180e19086028a1f126c287469f80fa24aa226c0c108990fae24d83ea8d3b0eac4d642ff80ba0bfa230c01508c11a6e11987f08d2f013447e44b3818605d20d6c04d005a27240d682990761120e025827906260ac2231c483106d056e0ad84b308c51a56081810110651a4624d8aae8d1309540894687889e115c34241e187fa078230ac38f01da2c2210dc25104a6086c30a411b90c2214408d88208cdb0c8419f443980720a2c21c808886c70f341b1465f843e026a002c3210009130e0a5817488ef122411a823315f50a7614e8416880f130c23b84068caf11043d4464d866a287a2efc399132916ee02180708a27115422787c48a1f0fec21442d98a1e144a08cc2d902322114092881a8233047c08c8818891f01842ef437b891e16ea14dc29b06f5192622087fe8c870a541bc46218646056c2944543843e275a27ec05d05c61fba26dc31315c90bc619180c7060e0edc09584fd09f6150c26d82f1000e022230ec0d112f5186e02580f88bbf06142ef43d987c20f62224c44903b5185e0c6890f03ed18560c781b88c1b0114476460b8642052c08e82c70c16002c25f460b823a0b1c0a58008834f10940d345d38aa2174a1c8c14f0721182629a854d0b010f5e1d783d68c0b032409380668013002415a4603857e253a300c0df12bd0b06190854d0a6a0b021c8c323072117ee02e80dd017917c60a681ff0a5117be03c820509c9177e13e89c28bbb058453445d381a60d022e6c32f0571076e10381da8b871c2c12d86ce8b831c3412d86d08aeb19b42ba86808b77219c40e811f109d03de07b875c825f0f6c09745b58d6226ba2d9c02b0322104c15945af86420f9416383408b5b0cd417d45a78182250a2d1c0cd12e516762828a4e8b3724f419f44bf897e00242bdc00d0569073e3c381c3839e07240e1881e839f21b40e788208aef011403740138026008c0d589ec8ae712a42558616878f15cc30683c70c1515ce1e583cf0c2915c61508a808acb121453944b58a7212d22aec441033e2a8c41a4475867223942b884751535156e25784e78882139a28ac51508f6102a085c0e50215151e24a89270af114ee0cf819d0d59102622b84088a5f14c42954523818e02c4183898482af055c52843ef87de27aa084c0cd0211146e3ce8a8b0f1d144e3ef83a70cad143e1cc83a10cbd10260d0840889d7005c2d144b7896e26aa273c19f08110a5e14b802c85c30cdc17040af86a202ba0bbc3e102ed132624884570ba5131e1cc84c6896f013c1b944b5829a0344275421984320782258c19f033a19a2247ca29024e046c42c433386660ef42b1445d875e0ccc2b1444d805e019a176c2ed077d112e00a8029056110e629784de8867010c20881aa842b03442d3418d831a08540db415f95ea057c09f442f81b605ea215c2c712a5109e13c87da848b015c02c82448813109c2388408884f239c25144238d3610ec22084450d2e1a54343841589360fd45068a47054a24b421743eb87f610ba1f3c49308ba12d21eac33305f10ec61a7837284df014407c426d8846107445a41cd957a202c22a87d6816b063c0dd40b1864e09dc15a40a3882a173200fc5e9003e17b41d385c10bd2007c2f683a7072a127c4e783d30ba216e412d85b30a260734466401f8bda006c00883b107a6007c2e085f1139e0eac029c1051245007e1d885e9003e014c2e483d50ba1014e24785e9094a165429380b10146018402e817302f609bc40e81c510c1007e2f4801f02e616ea00fc3b10bd220a400f83cd079e014c24f85df0bc224142ee4053876217a400f83cd10520f4c49c89cf0c120eac309401f891e17a425285950a4e09bc2c9856707d6034c029826d03fe056c191848307a616d41df8829016a007c270830105f50f261e78568876317a42f783c91052028c058817b00c2006c0088855144a041424d83e702e621942f983ab0762221a1f3c8690702219a1e4c5ef0b8216a412d849f0b710ec62118a8c874b12242408252873b0a84506436b93ba07821b4c32114410d1608a8a528633026418c433b889e112a19cc44f14210c6e0628a36861f12a419c427f84fe143a004c0570011042616a803300cd001608d8a21059613d4084800d000a254217fc04311f90106020806e85c3084c4ea42d9909620ac08b8858827b012c027813c854f043c12942978d62186a140c46514cd09061fb829908210746244848104a1069e213848c82df162c52b868e813705bc1324091893a10ba043c09b034e291c0d18087141a0ab414c83f50122) (ReplayFast.packedGroup 6 0xe6e4c6849500be12c4355439788821bea1a8c39515c50c1602f84410dd50bb602f84410ded0ba622c84510d710b661e789cc853f1d0c1e7872884a30d441cb4241810e11142a141b593c606d211bc3c308461144342420f843a28320e8c6b503870f4c17641b58372083c0f94015802a0ab411b82410156104424384810ba103f6080837880bf070c02f80ab05b203f415089a90482121c24085cf06f103f602f81c304a206d40d3813d05b2065c0558403093e07440878443061e03f4578898d11b2265a07ec2e914361a3c07e82cd0c31069e14f843b034d0a7e14f83d108761f2a17fc43b10010ba6248899c85b306d402f81c305b2104c087822a85b302ac20b810d04390a7e21d87de851f10ec3f441b580be070c5068a470156100c0da42838d260e64347425189ba1204243829d154e02ac201821b09ba0fdc2408487021e0bfc54c4249849a285a115c489045508de055841708260ab4170422b89020746129825105a20f020e1c08700bd06d61fa849d015627a41aa848f0bb106ce22882ef0aa5069e1e683cf0f750626148826c82d311541e4405f80be059e220843b0e9904be1a8812e827b10ec16c40ef8882111425f40e186a20f6c3c940698696123202fc06900be0d241d5809b955217cc1a483ab096d025622087e680d3017c24e80ef00d21194252842903120e0c05d809b03a101a611581b3036a03bc1e9805f0156069c245823504922b244fa823708b60e5418280690516059c05281690c0e025447680e0812b025409e81f708660ba20b3c0ab0bf6038628d864080d302ac1e9845b060a07d403480a502c605a42ed824d11da0384174406988b602ac04e83d3060a08d424480ab00d2093408280e105d20a0c4b3842f073503861878285051e061c34c816708e626d435389010fcd01a6187806905d20a14025829f01c2061c34c816702e211cc4e289b50fc5069e11580ef093a070c21481a7036a10920d3c387034d070e077822b036a017c0e18425893a026c128422b81de127402f80910aca094c0e1c0ab021e0e0c55d83b082cf061c0b34189884a0bac55d882f08d9059e1878699131903be055896102ce0a0423286ff08da0ff41d8822b012a03bc0654167893a070c0b3848b04920e4a0b3c1c30366017c2d48425036a02ac2e581a706fe06244d786fd02ce176e09e892105d1172e0558abb031116a60e181b3036a017c4b0849d0156143c533802d090e17dc3c9809d00d211b417486010d3e216c0a241c380be25842b2849d015610b4048824f04a6119c1d8897900d20ba402881c28a370ba442d8130871711043c040618a3601843d24365890e10dc1ba425988aa1d0a0fac1f30dea07d202fc36506920e2c24e805f08b6178c18283d304b20e4c12481a684b3017c22d838b0bc616c412c85e880bf178c56483650716127402f83d30bda16a41c186c280bf0d94287842d03660d240558961005a0aa408183790096017c0a287dd0dfe0bea1b2c38b0bc612442f085db0b960d943a145f7890e0e4a28dc06108a21e221c5c3950a360e2c2f685f388ce0d242f9842513ea0444124868b125d17ce04d85e88bdb0d2425bc42d13ea06cc28783490156043c25b802c8717146c1a48395093a0e2a28dc4450882146a2f4c49d0aca093a2f1c4450cad1786399843f0e29176e317843f0c71176624380908ba3118c1bc44a588ca10b21b2c0fd094a26744fd858b080a11f41b245cf8202118a2e5c3cd13e51726080802c8023040400845c7879a15622ddc45b0b6116e6255874e8b6b025415845858e3e150e39087190e3a0fc422784910f05131e0cf8a32897f10ec3d1405f80be050a1bbc28506ed0a5e2bc89f9032e03ec14b4477850a27944d04297937e2afc4dd415f8bfe057a008c011052d0206008808086af00441ab418980220622231c0110d2d110e00886d4887b00442da443780221a520d6c0110359100e0088476876300444194397802229b21bdc0110c3509be008826e868700442a142f780220e5a170c01113350a5600883b08517004417040f9802203e2136c0110fdd093600886b0843b004450341338022275208cc01112ad02f6008898881470044478409d802202f2016c0110059018622a844f0f15017e099814480bb0a541b94053802202644dd8227045226fc0a1821d0dda0bdc06580270265007e139828a803b0c8415a401b813a019a008c0110036171c2f183ab0d75006e008801d003e17a42e785cb00a60f4c00d84910ba1006e252858911be006c2e84053879a017c1368393116216e41a18351092a08bc51988dd0b92065c2c584ad098e15a42c282850806028a00dc06100be16a45418259049a16e2008c01b002201741ad805280bb17b42f1801d00be017408c8a4307560dea08cc06100be017400d8011020a184c08c813109220e540b884a5127216542f0852713320932136c06100be118c4d8426386e2216a00ec2630be609b4008801d147a06aa136c06100ba073a131c4190bb2098c030826c84c7017c030826304b209342ed8a010bed098e22d84370bee098c2fc4437883217621acc04f15fd0d3e1a7880708861eaa1a7c43d086e1e9a168c3f9030a104a10ec07f1525002e10e85ba801312fc005800881170c7c183833d127a022a14bc34f06f106260c48296843b08740c28433030a)))) (q (q (q (ReplayFast.packedGroup 6 0xb920dfc4af0d6a070c56741b78946162c2c6856b080d069e1f888e5036e29220cdc443010d04b6228867081fb27bc1e340e9819a019a05ac3cf0e45019604c825080230d2c1ee8a70801f003c03280110c5a0e9c37940658022003c096801100ca003c05a85710c4a0e8c31440b5802201940078395012a18ac1a489ab016a0dca032c00f002204b40078011075201942b886c680cb003c00883a9074e019205ac0fb050a11d2032c6ef0dba113c1358a81086a1bc2008c0650022145c0074065801e00441d383a10e6100460078095092a128c2c588ff072a2b7c4d5400f801e1b4c007863d0022025424a84a10b1623fc0078ae70cf9004604a84950942162c47f8579032e0194008800f012a1254250858b11fe162428e80b501d2096c4064011812a1254250858b11fe003c0088ae70d09004600785f5012a1254250858b11fe131c3be80110aae1dc2074c19f0af1003e007862301d2003c3628095094e165429385910a12199c112893f033a074c0908ae081d303f400780ab0022066c0748451028e156437140e9801e03f404a80ab002203a40cdc397028f2acc04340fd812a003c36783f1089e067c2b640b5892a15e456a81bf0ed900f6039803f14261f4a007c09501fa003c52380950826121c24080b5007903f60cb854680cb291c01e825703750046043811908860a8412b81a5002100f64608417121a073a007c03d001e019404a849509421654293858b11fe15e407e853b0c72171c39940fd89560a5c07e89cd08a21ee42ab8650807b00f4032400f812a1254250858b0ad6292419c81af089e162428e88ff0956263452c8147001d03a6255891880cb02540cd80e90ede01943b38451034d01961a48645120a0aa43b1807100ca20b20d3c19b0eea12ac16c419b892a0fc42278782828f113c46e8589095612541178147131903a604a84950942162c47f85570c8900f604a849509421654293803d0c721d0c2e188fa807b02540d3400f807a263c1f884ab092a08bc4fc819b1342091413a80e9001e1304286834707660cec4c5820703b106de0cb8285036d0a3e166867c81df03bc1a7428181a61c020e3c323038d005e0c28016838303440e0417781a205da002c0c9000900a6014846084ff0d343214251879a240a120c02904fd08de1e685de844f011427e40cf819e17c20eac14f0c39071e0a783d8802f005c2d941c1864210aa0bbc14f02ed06de4a581d50631069e253858b11fe15ac25583f108ee0ce20c6c8af116a0afc45e4187812a1abc2a2891882cf0864216414787e223941ae847e827b258c128412d846e0e641d3862681770fd43de83da812b090404a85710176059a08cc2a1082d02ee02f824104d6025605d8241012a2acc04c830100be098418281e3057a229441e80c7011a137c2a8833f0642228205dc09503c6090415e805f015606340e3844304ae00a40dd846105fa046405d80b9063a099c096813d12760a3c45288a3107a0c1c0638519067d04f602f80bb0172099c20b813d00be0a3c453887d10e20b8c0e08824825b02540c68187038d046602f8095031a071c12080ab088600a423082fd04ae06ec0718261036e089c08c846b027a051c09681a7050224ec0a08163051e229445188a910be0bc441e4281812a017c0c68241038e095c0dd841705c6073a0dbc095030f017c12b81bb00be098421d8187036d071e0b3818d80be02540c68257038e24d41ed41c7812a095c02f846d08ce0bfa0c6c095048206341148351031a0884140845b060a16c417684c5071506361408467012a017c0c6830504c206de44c81c710f906360c681b7030a07ca140c09500be11b41138281085a11b404a82270832078c02f818d036e00ac0be82fb060a098445288a3115a2244192844885ff06dc1ed4281894a06dc1fe8280851f10ec0c341a784c2221c45388c3083a061e2e0875681fb1ccc1e88728812b090417f8571034e0e6c5788187061e025402f828f0d7d00564d482a1002a121c07e82e0834f025409e81a6846f18a41d086e8834f0e6c04a81a7046d0e6e17f824106630a7404b8afd09b90bfe04a816685d312ac583839910050b963f48399100108de04a805f143608dc198843b05d21b9a147c2ff07320a3a04ac05f04820254135c49b07560d2430a8ab0812b02541208a0d05262a9c13580ab0a8a1184172821c812b025413581a900be098418288a510e20f8c29d4397872e1b941e886e8872f0f3c1e686e2812b09ac04a830500be16ec1cb40958c920f3404a4397958e299a176c05f072d09ae120841504d50b9616883da84d709ac34c830f0482017c1cd839505ca0bac36d802b0a1e2b5c1f5426b80be090455382ed07860e2c13586488787017c1208aa7061e0f0c212842308660e64217845308ae1fea135c095073209aa219c3310866286a198c8dd0b2a149c3708a87160909ae24a830f131a23742c5858911be09ac110846d08b62aac3a98ad3089e1b02135c8dd0b2a149c2c5830f160a09ac3a98ad30ae9056e198815a886710cc334844f0cd510ce22984570ded0f0e18283c3143615fc22d839507a61a42212c6870d061df21e1c491120e0c1602f84410b850bb602f82ed07860c142298441084910be22086ac884b1bec37783991435108e35286a308a61f921edc49b13fd0f0e02f84410cd1) (ReplayFast.packedGroup 6 0x21ec0f2883b110a220404580bf01520114171822106020c1c441827901ce0abc42e83710292212404f81ef111908860e280dd10f6079441d888511020c8411380bf044221b42cd831a84430714045822705c60e041be848d081e16120e2c881011602a405380a1104208844308133038908ee44280bf068e153429a8602845b0c1c441830d084e21fa110c821038e22120fac85d03cf0ccc44141e5910a022c44080d51042035c43081c78706001442840af8a62180a045c8851112022c1f0886101b6037c118409383c6079c0f2822d10d9022e4448881012620ec0e3886101b6037c057808b110502be06d882101be21ec05788850646089c05f8221067a152c3c284d709d2078c0f281f4844322140548301061a286443f41c780ea016c4428227055a02bc4428323044e071c41080dd10f607f443c823b0a9a152c29a84d7044202c44414221910a02fc05381ef063621b44c881e3011907be180830d0b5a09e443f41c7829e22141918227017e02a40e3854d0ac20cf41808307061a220c43f83d70ac5071e017806302e2089c4428535099e1134302811b0242221c42480ed0c060566131887e815f2234057887b01be218402d8227110a05642c0854d0a9207bc2af845f038d07be11385350b9905664308075110a089c15640af80ea016c4428323044e02fc05480a50442080414082ad0a96152443084d70a5218842c780db0f0a056443e885d1042022c428802f110603cc0448301061a044c43f824b015e062c1374093910222240498889110609dc06b8861029e036443d805b110a0c8c11380bf03de21e453086d883df036406a80a70f0a07bc4c84093910a0c8c11380bf0682035c430805b110a0c8c113854d0a9214d40498a7503a9024e06c887b015208040fe888d10f2024c17d802b0431024e06c887b03fa21e4100888d01aa024c4c987848477089c44280bf068108c60e2882081172084017887b110a089c053808b03c607943c2822d932221e2113c88511020b24445422585be222a0fac99310f107a61318a0483b70e0c08d41c5838a21ea0e9c8611042046c0908913109106762a482da816b02d411f800f03e902d611380b500be07d205ac0b503a6078c0ce8331010d06760ed81f50812074a07fc225033a12bc2c585950a2223fc07f81e8844f1b2c1e686cc8437017c20441db85e21cca0e9c0b503ea074c2ad81470e860f340ed41f58e6e0f343a441db828e1cca05ac0b505da1c9a05ac3cd0169074e33983cd0ced074625781d107cd03fe575823d04620894293850b15f224fc0e98121029a03fc1e6894c8397003c07b41c38062168a073c3bd07a9027e01a80e700ee016c1978201013e138c27d84d7025602241d7830105f106de0cf819d0d6d069624c82430a3e12e20d1c22f04b608ea0b9c05f0991059e0d281a30059038602d807b064e1392038c095001e017624e805c80a3014402580ca80bb01740e181cb050a01c45658173075e003c253858b0ad60ce4200834915621a6c070841902ce22d40fa82f514d222ec241814482e7129c2c5856b0672164c2b3855b036e115428987690f9a194c3ec817307d1072e0388a4a8387100402e821a81f306dc0e1891880e30404081800f080208b41b780710d3606ac07c800f083221cc0e586a9051d072e46388bb0656225416e817f0812076a038c401001e08b41b781030d3611ac0d5807110e6226c0e5882c80e3040c47680710142089a116c97d001e100411682cd033e21ca116c36d0156040c21b82f680bb017424383ed01560d9421b8379050a0e542b7819f081501764cf83490552003c34d805d072a123417b822d04fe03ec46784a683670f2c0d9434d870e0e240c54347857e19b2196c4ef0a620cb42bd8a4c867f015402d88268527249c11e421d91020cb444441b9854a0a4c0dc821c830f121c1fb849f049a061c01641b9821e0a9c21e81b8854f127c15341ad82320d2434e83ab0bfa062c0d6433b80de073a153c235054d0bf629082fc83130eac1518188863b040c1ac83788547040c1518378860b12ac31e4295873e18420f0c52f003d02460f0893701210a3e4b58937049d02e605b80b908d106260c4829484db0a3c32e405d80ba09b216cc463059b00ac54f42cb89d6112c1bd41b7836e11c423789ea80bb0d3402e41b3895606ca0adc20b02b50ab60688390844f0a44113421b8d32139a104c19f0a8d070e1ca837682df12d415a410d948e021c08689ed0886104c0078481041104360438571082e021c1528285012a104c08684890902086c2a281c302dd086e01489630609061e087821a82df129c0b781868117031c0454209821e0822141c73508a21c8a0e1c1c305060b644994209890e0822122c2ad05320912115c22b08250a5e45088a505962092147c399052d04b614782cd025906460c882e1015a06e2182c2e106ad0bbe39782ef0e7d00962c382ea8047008c01283fe85a30b440dd42ff89d609f41ff42f1879a1d0a176c3d10e610ba63d7878d05de1e6a0b3c93702cd0b9630785d70ba90b6625482e8852f0e84331425184a2208208fc887023e214213ac275083a107c45b42759102106c446426b917a22bc186884084a3220416588848187030c48842498782094a122c2e1049100461a5801104f20f120ecc2b707620bda0e1c4930922)) (q (ReplayFast.packedGroup 6 0xd8201cc135099616ac42e4037842a221200fc8810116007c443888506b6000c1638349014a03b404683e507be21844448925027625a41c488211076171401c802f006e21fc039888300ee018a052c349003e221c44282c7011621441c6838f07a6127c0528821124a21841f2860b0f421b7412e822f034902960018369000a13d443080eb013f04d442e408d803e221c44282c70116000c32340398c0600e418681e08117007c17580a51501007e1d5801e8067160c410401f910a022c442837110fe02341ad800300020104410803302121334296801f1101023615f888081170dc443f839501f6000c184830d061620ec01f882105aa2a543254037859e09dc1938a2f0899000e442803700062184000813b1092022c410811713022142045c967006d015e44080b10572220c3268274806f20ec0018861011a058c444808b10a2058443e803700ae031c03a888b08d6027a052c0010c19027e446827502b5023601b800314d22182045c03700062a144304077809e177433740738482220c291888080c7020c110405593ce0b6201bc001006e21fc306865a808f03b41314043818e166c0444037800200dc15e82d500e6208201bc83b061a0a1402180470006218401b830d018e166c0ef404781060c542f24043846220ec023804310da222c2028881061a00e4139828d015e14aa01bc325064622341458888800700040018821006e214408a85831091011e00088ec808b0c3421c40379116000c4108045006e2212022c00310420004443812300d6212201bc90d0706220443f888905861824301400992ce20ea001c06302e2049c44381db02360114001816b016e22240a780c900c621f442e821d00aa0dfc1c2836b0011000e0318171024e221c0ed80030242212408d80ed0002074c24f837f092e00dc41d807d008e0b8458183ab05b20cea01bc21d006d01160318171024e221c0ed821d0242212408d8139107600de44080ed04c601dc43f894f038a14ca001c06302e2049c44381db0242212408d80ed000620ec022824700ee220410e8889029e032401b407781da098c1624045800620ec0318171024e221c0ed8889029e0484424811b01da03242cb8881043a07a401bc15910fa01d402a8037129d000e0318171024e221c0ed8889029e0484424811b01da032402a800302d6059442e821d110201dc43e804700fa00240c9802d04e2094415a80378a6a13940ff820b10f611ac4464009910221e40a985ef001a14d412882b48007011c03e81db023603b40e98247046619bc43e8139020a09c4440821d10ba0dc403b8a05056a14d42f784e510f2082c10c888c8003000441d80d910f6000c444804510c222141f08323044e00242e985068013000441d800901b221ec06a800311120114430814f110a0f8404580bf014a05dc0ba826910fa091c0e94001800622240228861110a0f841918227017e01d40f3833d0a9615242a784d70a0a05dc0448001006e00bc0ea886d1042257443d82230119011606d80df0cb5002644280031112035c43083e101aa02fc428811b0986140c267804480072214004887f0006027c4108109099602a629886031101000e001809f9102002443f80d5107600e4442830d0c0614cc26b81ee8007002443f808b110a2204190809f01ea0e0c4b88887048e298c43e80031075027e004887f110a220405480a5014e046c05e883b061a08ea004c8850012024e1908880808b2084113844d1076036432d4009910a01140498887070621440048821019e06544304009813e220411380bf014a037406d887b10c2052c00481fd134621e204fc90d0116208408b884901e2098a049c045072a022c242848b071e022c242848b048e03d458440458152029c050804510c2036c0998230808b21f40498821008a027c061c90d110d027e049882101ba21ec13481ff029a000c41d80750116089c44280a501420f9404f8123023a212442889131102093402d827102dd027e03a85bf0185024e0a680031076089c442802f019e221c1f2860509a214144ad4003844e221405f80d501b2035c410887b10c209a40a680cf110e027c0018092819f071c440409f87ca049c0bc86048117022c41d80d90382196a049c055019e0672045c09f110e221408f887f0116298c440408b83ce0284054808b014e0794430813310f6070441082270125047e0f380a10152022c05381e510c204cc43d81c11042089c08f80938126169a08fc0a10152022c05381e510c204cc0e08821013e221c08f8125109203b41c4838704fa0886231878483cf022c4428301045907960e08821005e027c443808b044e22141f28605024e133426884d70a0a12cc42e822110fe0794180830703cd08860e08821013e221c01782270c0a13340e2c4d703be22120e0c88101aa20ec04f8887011622140e2887f03820c04183842711050706442832101b6218404f8887044e07042a6854b0a6a135c2d081ef81aa20ec0f2c0bf0111071606d886101aa20ec442830d0582070204fc08b1102079441d81c5013e21fc06e846d00b62214190830d044221f40f783ba8443036c43080dd10f601d41138885017e07fc0a684e083df2214186832100b6089c1d781ef10ba0ef436b888283df00e4442830d01b6218406e887b09aa07fc32f887c813f071406d886101ba) (ReplayFast.packedGroup 6 0x2172017c00710c20014424807f026e0a2c41d887b006a0314044401b800e21840b1800510920394094887d043e0992000c8810012220c13b832710a2007401782bb004a13c429e82f307e61a8405882bd0036001442480e500b601ec0008817111a108422383b910da00ec25d818100620ed442e403180b60024441807b000a21240728277007612ec00288490076135c0038861026e20ec0cc808e804b0024441888110a2007401780b1057a09dc193801b000a2124072805b00f6000c000810b149a03ac0ab823f1112217443e83b910da00ec01282f30a7e12f40bf821710f10096000807f01460024012402f800a21240728009110609dc1938003000214cc29b853d09ea0bcc0858a4d01d6055c11f888910ba21f403f80a3004b085c501401b90a222040048883000a212400188210062094400d80b0803b214400e8884803714dc29c84f509a6006c528401d8602001442480e50012220c440827700b6001c430807b000600041838303107621fc4ef813710ba054400e80cd01a6208443d88eb03da07c4443887910da23e40bf85a4803b0544002884901ca220400388610012220c00e84f109e613e4070812b03f60edc4448163017a0cdc4468201040e21ec0f68878803b0544002884900062942003c003004a053c44280d107c205d42818007001a20ec440801d007e094200ec009110609dc29a801d1109001e44082bd004a22140a780091106000c13b802f10fe001c443801d0a6e141410a402f8012220c13b8025110a0f84068832906060cf42a685350039001e15e8025110a0f84068814f00060b8c0038a54804b00244418025063e2212012c02f110e00941128821001a00cc41d4025911201144468001007221f40218047006e0814040816d10a200bc4438003110a0f940128880808f016c4404037807221f40178887029a0024441807b0a5213fc0018036808b00e443e820b005e221c440805b110a0534004888300f6000c2cf404381a2221201cc02f110e00144248003110a0f9401c81c3104100e60178887110a0004444800d107601f4051888d00662204004888304ee222c12f85350a9a16ba019c2bd007d00be4448033005e0034128803f107500be44488810012220c002802f109100ce44080091106001442482bd005f0e0c058885111ee0d12004c885005e21fc0018033099604240048820806700bc054887e80130034004402f801a00cc41d400d910a031c0028849006a000c0178887007221fc169835f03be011426c800d09d900e60178887110a0014424803511020b1c190804306020c1c44182790fb622144408321110e000c000888907be168c3068820805f22140028849006a00bc4408039121a21fa01cc321061a0afc021402f910a00144248035000620844bb887f04a2007c183802f110500ce019800513560004025831304f20acc04189df0072136c32c816705c2104a01cc313084d00ce1898033010e0b2a019c88100960c4c00089df04f200144248003057a0b8c1d58821110a222c1598031019a0c8412b8067000e0dec265854d01c614c4023805710a20e0c32c402f84f2020c001800100ea00cc15e82e31102208419f8885111603342268321000e132c2a68531056a0ae40068275008e0cd44288383111200bc430806b12bd00ce442803300722082019c0c7006622041908005109200d413c800306d2019c27d84cb099a134c29884d70aa20ad4006804710a20e0c444802f10c2018c42e81550a8202241d7830115c900be1f0802e80c709e44408033018e000c0028849006a019c26985510642132c29882b5001a011c42881650706222402d8075010600040318335013a01ae1a181fb0c4221f2031c8810642000c0028849006a031c03384cb0a620ae413a888a808f000c1b484f5064203ac526885d111225540734039800215da019c881058e030c128402f8182000c226802f09a2167444440258296130c02384fe803f11340608974800b00144438063110a007c1f2802510c1007e019887f110a007c0358851012600e2035c04f01da041201cc039110201ac0a8809e80d70014443888500c60af400188f9008e132c03580e9104101ae2c38039800a221c4428063057a000c0008861007201ac44088510642052c02385490b5d011e29884ef056a00344944039904222144308039111200cc43f8063057a00bc023883a805f0344001802f089a133426884d70a0a02244e584b3060207d2023c821000a221c4428003027221740a482150a0a0da44404039803e00e442880ed0066216c43f4039800a041c1e9838c806700cc43085870002018c0028285006621840238851110a000c4108039021100ce142800500c600040198851008f01ac17340338296221400288870006085428084d703be20ec09c86d110b9001e4458821000614d4267844d00ce20ec003865b039e15f413a821312750016442800100e600cc001800510fe0424268850510c203444bb883b027221740a4817507c2033c444400590c200140238850800b018c44082e3000a2082039c88500c60af4039887f05c6221441080cd1102000c09d813510762174017844d0996133427b84d70112272c180888304c6011c071885102a20cb4095845d111101ce0398587104101ce001813b12ee20ea031c063003e0eb2031c887003e))) (q (q (ReplayFast.packedGroup 6 0xde40098143013200443578005050a04fc004800f15ea060c3aa87c70172008427581cd037a007a00cc34900460014009831d003203ec004800f003a098407b88a7104a0b7c4554023801209841b8800500260d2418e80190012021c2c281cb113e209416b88aa803b18bc3b287b30f3e068c36f4019924a01bc06a81408027006409c8101000a00241a480130452185c0208087001e073c02a849b01de098407b88aa8027006409c81f90206040403f8013005a001404382cc8033002400280190042007404c89bf04f6060c48d8a0880430014043401d86920de400282b1006a2b6413d81f88033003c574834906f20a142ff801904fe0a640e6801d028a060c0ae806d04ce00842c2401f84ea0fbc00f401d810a04dc01f81310c5e195433083cf0621004e4a481f8800b001454082a1075600241a4837501f6003c3bf86650df21ff40d1880e800b2a04004890500260074572826101ee0014451401d875626cc0098a8100122414080812f0226004409a826101ee218c42988a7023a0072009c00f0013127c0048349031600c456c81aa801300c4017849f0692002400980230919004e0158a8105220d241518ab10202127c016818f005e127c129802b15020d24151829115620404016802f093e04444ee849f049e25040f9400980560d2434d80090062004a015c02b06920de4019802f00620d2401b81f900960adc4dd82b0806f00dc0198031009600bc1a482b701320ac201bc03303ee083404840358b6a0de2019c02b006200bc24f8349006609fc50b803507fd00ce015834906f200c4017849f05fe285a015c10313da127c1a4802b0066063c2e44033806600bc1d28a16805700bc50b8033074a00bc50b83fb005606d2019c9ed006200bc24f8349021e00cc027827d056200b401ac9dd129500ce08789ed006200bc1a4837302060e0c019803503b20c64077818d1176018438c84e705d100d6017849f006a026417e4035893e0d240fb81f9041a0daa019c103021e00c4017849f069201a409e83bf14e2232c09c89dd03ed00c62b88086805f00c40178ac0806300bc540802f046a08cc244849f06920de401e8055006500be0178233046a00c403e802d048a0b34148803f0912127c019c033036a073a019c1eb102610a2018c0310466032c01781aa806308d40558244805f08cc0284027821e08d4013849f049226ba010c0f7052d007e3ea87f3101606cc40740078c8218fc31e80070001007600e844f0c790076273863e802b017c2514007800e113c00e80150042007c30c402188a218c2003c01d035e00842b58491012a00bc0d38006805f007400a86188043007400a84ab004216dc30f800d004b02d42b44021803e008400e84ab010e00943278568804b00a405584428043007c00e84ab0792194200fc1470c710076248809514f900560d7845309220254255800f002a162446f85bd003a08dc2b48633069606fc006863b00ba18e200ec453060a270431a401b81fa02d200bc44f034d005602f8834801b0054043400986920622000c00900021d2400d8743001a0e74398400d80021d2400d8743141a0fd40048aa7001a0d6c05d8017147d006e00686cd08820822000c00d00021d12006c74900be00343a18409004a19dc2c5856b11fe1d2c248801f032e08e423d801a801b007402f800d016a002455387270e960084547401d80be003405a8745092600bc33b801d126612ac3a3402f80be1d1424984a30b1623fc2b5800d016a1d2c547801f032e08e423d801b0e86051c393802188a21d1a00fc00d016a017c5478731003e155447f8053147203ec1428366803f1c9c0868258801b1d2400f80210e860034012c05f106a1d2a010c0090e92017c1ce81190e8a065c2498292803f00242f5801f002a1d0a00fc7490ab600243a4805f01f60eac004829b13661c9c39c8455095a03e200ec4530e8d006e2058a5f050a28e43934009810e002431b400d8b16002e0cf843080131d2c38b87430e920ea421f84a70b161554004856b033e157455280fb08f6102c1428a4a80131cc405a8289052900063a4843b0d9a06c420c85470002067c1688742800f0c140b48630800b0bbc3ac4003800a001c00083db00be1d5420f80030392209a002c007000a000c32d89450012044400380030cb620b41ed80050156000402c82a7093e0af444a80790406100c2218689035a08442ee89c9127621ac42688bd1082274c09082ad003e2314135834d0371002600380ab093e100c12940078156001c1fa8005030a02ec1aa820e800f001453b89db015a06140dc8411000a29dc4ed80ad030a061c024804d016e029c0bd8144800b000c20b8413148e0a9400281cf0456043c0c8400588260fe452380030376073a001c005082e104c15282e3148a23bc00182e101da03cc4bf4003800a00840014005800a002c1ed87950b3100164ae846c8007105c20982a50c1a02841704001844e001c430800d107622140008003019a006a001c00911062204058853909a6001c430800d107600040028849000602cc00dc8e31041000600e80051092214407280091106220413b832700b6001c430807b004a13c429e84d70d420bcc0008889076e217409b883b006a0224062808f097621ec0f1817d03ae077443c400190a2007401284f109ae13e4000802f0036) (ReplayFast.packedGroup 4 0x2c00780150b1623fc11c847d0046007a010c00b0041009600780150b16002c010800f002e02644a580cb126e0a1c1198254804300943a7872908a20082012c00b053d007e0028732802f003c00a858b0016007c18080170e9e114c33c40178b16002c2dc80950ad2002c00b8678803f002c2dc8699053e15a200bc00b01fe1c2a008c4dd0bfa025c170400b89ce113c22a872d001e00542c5856b00be00440058053032e28e414285148017003c00a858b01f6002a008c0110056007c1878025002d007e0088071001e00542c488df0b1a005c01580290026007c000402b889e19f2014c34b061e06bc2b486810cfa074433d40178b16005400740138e821cfc007873f002e05cc39e801708a61cfc00e85e700261cea00bc73d0e7e19d400b873b0002051c1558028802f1cf439f80150b1615ac02f844f092206bc33a8017062e0072014c095151e1144392402380be0192010c5b90ad100660a38018803f12b44b7401d802a162c02f8569151e12b43a04015802a000c0434015803a002402f84a7072a0054249883500420e8c011801f0d7a004440440238e32004434640218ffe0044359401f8692026a00ec05f094e20d413640198052066a009c00d0169004610d800e800b00241a480130032001424d815f06a60e4a002c3490032)) (q (ReplayFast.packedGroup 3 0xc01881cb04c2005c43840038012021c00180098002002c00484570692001c0d0840d0a4a1fd400a40098012004200dc4510019005e00280168033114c006400b80161d4200bc00b036d005600587108027002c3974011801619fa007c00b0e6d00363ac800b8016021c00b800f001a051c0188282801b0cc4172800d0d1d003e0058087002e02ac007812d00220a72007c00b0156021c00780150b16155400c8443002600041cc8a5d050a28340134017801e002c043801b002a162c47f8095003a15a454785730032005a00dc0b5001a241400d401788f212ac57586c08017000400780150b16005c01281970042) (ReplayFast.packedGroup 1 0xc007800500020c3c1b18006800b001400d8012800b0014005844f001900160a380190021000e00280310352)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16160 : (runProg 6 (evenMask 217) (s16160,get4 s16160 0) p16160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h29 h30 h64 h76 h78 h84 h90 h93 h99 h104 h107 h116 h117 h118 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u92 := (R (R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96) u124 124)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s16160 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5846 u112 112) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u7 Z1139 7),Z2560,(R Z4486 u112 112)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z7590 u28 28) u92 92) u99 99),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u65 Z1704 65),(R u121 Z2955 121),(R (R (R Z5234 u29 29) u93 93) u127 127)⟩,⟨(R u78 Z473 78),Z1924,Z3470,(R (R (R Z5509 u29 29) u93 93) u96 96)⟩,⟨(R u1 Z819 1),(R u107 Z2221 107),Z3830,(R (R Z5642 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z6808 u28 28) u92 92),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1182,Z2630,(R (R Z4783 u76 76) u127 127)⟩,⟨⟨(R u71 Z318 71),(R (R (R Z7734 u28 28) u92 92) u99 99),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1752,(R (R Z3092 u58 58) u64 64),(R Z5270 u112 112)⟩,⟨Z557,(R u7 Z1984 7),Z3613,(R (R (R Z5531 u29 29) u93 93) u127 127)⟩,⟨(R u26 Z882 26),Z2258,Z3876,(R (R Z5692 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z6999 u28 28) u92 92) u116 116),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1358,(R u20 Z2681 20),(R (R (R (R Z4825 u29 29) u76 76) u93 93) u127 127)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z7764 u28 28) u92 92) u116 116),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1820,Z3323,(R (R Z5309 u117 117) u127 127)⟩,⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R Z2055 u56 56),Z3668,(R (R (R Z5565 u29 29) u93 93) u127 127)⟩,⟨(R u20 Z973 20),(R (R Z2344 u110 110) u125 125),(R (R Z3998 u76 76) u96 96),(R Z5716 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z7413 u28 28) u92 92),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z2848 u56 56),(R (R (R Z4887 u76 76) u112 112) u124 124)⟩,⟨(R Z386 u104 104),Z1844,Z3382,(R Z5453 u127 127)⟩,⟨(R u71 Z739 71),(R Z2157 u58 58),Z3753,(R (R Z5591 u96 96) u112 112)⟩,⟨(R (R Z1075 u93 93) u117 117),Z2463,Z4330,(R (R Z5772 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5856 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u7 Z1146 7),(R Z2582 u58 58),(R Z4510 u127 127)⟩,⟨⟨(R Z269 u14 14),(R (R Z7594 u28 28) u92 92),(R Z269 u14 14),(R Z269 u14 14)⟩,Z1726,(R u121 Z2962 121),Z5248⟩,⟨(R Z515 u43 43),Z1935,Z3512,(R (R (R (R Z5514 u29 29) u93 93) u96 96) u112 112)⟩,⟨(R u65 Z845 65),(R u107 Z2234 107),Z3858,Z5657⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z6843 u28 28) u92 92) u104 104),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u120 Z1224 120),(R (R Z2660 u99 99) u116 116),(R (R Z4806 u76 76) u112 112)⟩,⟨⟨(R u71 Z322 71),(R (R Z7738 u28 28) u92 92),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1756,(R u62 (R u57 Z3125 57) 62),(R Z5285 u112 112)⟩,⟨(R (R Z620 u14 14) u29 29),(R u7 Z1992 7),Z3620,(R (R Z5536 u29 29) u93 93)⟩,⟨(R (R Z912 u84 84) u90 90),Z2262,Z3880,(R Z5697 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7097 u28 28) u92 92),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1381,Z2735,(R (R Z4845 u76 76) u117 117)⟩,⟨⟨(R u7 Z339 7),(R Z7792 u116 116),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1824,Z3341,(R (R Z5420 u29 29) u93 93)⟩,⟨(R u7 Z707 7),(R u121 (R u107 Z2112 107) 121),Z3689,(R (R (R (R Z5570 u29 29) u93 93) u112 112) u124 124)⟩,⟨(R u20 Z980 20),(R u62 Z2354 62),(R Z4018 u76 76),(R Z5731 u127 127)⟩⟩,⟨⟨⟨Z180,(R (R Z7450 u28 28) u92 92),Z180,Z180⟩,Z1614,(R (R Z2877 u117 117) u127 127),Z5216⟩,⟨(R u1 Z396 1),(R (R (R Z1867 u99 99) u104 104) u116 116),Z3388,(R Z5466 u112 112)⟩,⟨(R u71 Z746 71),(R Z2162 u58 58),Z3763,(R (R Z5604 u96 96) u117 117)⟩,⟨(R Z1102 u30 30),(R Z2477 u64 64),(R (R (R Z4394 u29 29) u93 93) u112 112),(R Z5782 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5865 u117 117) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1163 71),(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z4562 u112 112)⟩,⟨⟨(R u78 Z287 78),(R (R Z7643 u28 28) u92 92),(R u78 Z287 78),(R u78 Z287 78)⟩,Z1740,(R u57 Z3019 57),Z5260⟩,⟨(R u107 Z538 107),Z1950,Z3528,(R (R (R (R Z5519 u29 29) u93 93) u96 96) u124 124)⟩,⟨(R u65 Z853 65),(R u107 (R Z2240 u99 99) 107),Z3862,Z5667⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6865 u99 99),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u57 (R u26 Z1245 26) 57),(R (R Z2664 u99 99) u116 116),(R (R (R Z4815 u29 29) u76 76) u93 93)⟩,⟨⟨(R u71 Z327 71),(R (R (R (R Z7749 u28 28) u92 92) u99 99) u104 104),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1761,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z5296 u112 112) u124 124)⟩,⟨(R u78 Z632 78),(R u7 Z1997 7),Z3642,(R (R (R Z5544 u29 29) u93 93) u112 112)⟩,⟨(R u20 Z926 20),Z2297,Z3885,(R (R Z5704 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7217 u28 28) u92 92),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1390 u92 92),(R u62 Z2780 62),(R Z4853 u76 76)⟩,⟨⟨(R u7 Z343 7),(R Z7838 u116 116),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1828,Z3355,(R (R Z5426 u29 29) u93 93)⟩,⟨(R u7 Z716 7),(R u121 (R u107 Z2121 107) 121),Z3696,(R (R (R Z5575 u29 29) u93 93) u124 124)⟩,⟨(R u20 Z989 20),(R u62 Z2365 62),(R (R Z4046 u76 76) u127 127),(R (R Z5737 u112 112) u127 127)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z7522 u28 28) u92 92),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,Z1659,(R u57 Z2939 57),(R (R Z5224 u29 29) u93 93)⟩,⟨(R u65 Z421 65),Z1893,Z3424,(R Z5489 u112 112)⟩,⟨Z758,Z2177,Z3783,(R (R Z5613 u96 96) u117 117)⟩,⟨Z1114,(R u57 Z2512 57),(R Z4422 u96 96),(R (R Z5822 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6738 u28 28) u92 92),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1171 71),Z2613,(R (R (R Z4770 u29 29) u76 76) u93 93)⟩,⟨⟨(R u78 Z293 78),(R (R Z7688 u28 28) u92 92),(R u78 Z293 78),(R u78 Z293 78)⟩,Z1746,(R u57 Z3031 57),(R Z5264 u117 117)⟩,⟨Z550,(R (R Z1975 u110 110) u118 118),Z3568,(R (R Z5526 u29 29) u93 93)⟩,⟨(R u26 Z869 26),Z2254,Z3868,(R Z5683 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6879 u116 116),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2674,(R (R (R Z4820 u29 29) u76 76) u93 93)⟩,⟨⟨(R u71 Z331 71),(R (R Z7755 u28 28) u92 92),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1790 u43 43),(R Z3234 u64 64),(R Z5303 u117 117)⟩,⟨(R u78 Z683 78),(R (R Z2024 u99 99) u104 104),Z3651,(R (R (R Z5559 u29 29) u93 93) u112 112)⟩,⟨(R Z966 u84 84),Z2313,(R Z3990 u76 76),Z5711⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z7253 u28 28) u92 92),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1553,(R u62 Z2792 62),(R (R Z4864 u76 76) u117 117)⟩,⟨(R u71 Z363 71),Z1835,Z3375,(R (R Z5436 u96 96) u112 112)⟩,⟨(R u7 Z723 7),(R u121 Z2128 121),Z3712,(R (R (R (R Z5582 u29 29) u93 93) u117 117) u124 124)⟩,⟨(R Z1044 u29 29),(R Z2426 u43 43),(R (R Z4314 u29 29) u93 93),(R (R Z5749 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z7568 u28 28) u92 92),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u65 Z1692 65),(R u57 Z2944 57),(R (R Z5229 u29 29) u93 93)⟩,⟨Z436,Z1919,Z3443,(R Z5497 u124 124)⟩,⟨Z783,(R (R Z2187 u110 110) u122 122),Z3806,(R (R (R Z5634 u96 96) u112 112) u117 117)⟩,⟨(R (R Z1128 u94 94) u118 118),(R u121 Z2542 121),(R (R Z4466 u96 96) u127 127),(R (R Z5837 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5849 u112 112) u117 117) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u7 Z1141 7),Z2566,Z4494⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z7591 u28 28) u92 92),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R Z1706 u99 99),(R u121 Z2956 121),(R Z5241 u96 96)⟩,⟨(R u78 Z484 78),Z1925,Z3471,(R (R (R Z5510 u29 29) u93 93) u96 96)⟩,⟨(R u1 Z823 1),(R u107 Z2222 107),Z3833,(R (R Z5643 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z6829 u28 28) u92 92),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1184,Z2632,(R (R (R Z4799 u29 29) u76 76) u93 93)⟩,⟨⟨(R u71 Z319 71),(R (R Z7735 u28 28) u92 92),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1753,(R (R (R Z3093 u28 28) u58 58) u64 64),Z5271⟩,⟨Z559,(R u7 Z1986 7),Z3615,(R (R Z5532 u29 29) u93 93)⟩,⟨Z897,Z2259,Z3877,Z5693⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7032 u116 116),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1363 u28 28),(R u20 Z2682 20),(R (R Z4826 u76 76) u96 96)⟩,⟨⟨(R u7 Z336 7),(R (R Z7765 u28 28) u92 92),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1821,Z3325,(R (R Z5312 u124 124) u127 127)⟩,⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z2083,Z3670,(R (R (R Z5566 u29 29) u93 93) u112 112)⟩,⟨(R u20 Z974 20),(R (R Z2345 u110 110) u125 125),(R Z4002 u76 76),(R Z5725 u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z7444 u28 28) u92 92),Z141,Z141⟩,(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z2850 u56 56),(R (R (R Z4888 u76 76) u112 112) u127 127)⟩,⟨Z387,Z1859,Z3384,Z5454⟩,⟨(R u71 Z740 71),(R Z2159 u58 58),Z3756,(R Z5592 u96 96)⟩,⟨Z1076,Z2465,(R (R Z4374 u29 29) u93 93),(R (R Z5773 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5858 u117 117) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u7 Z1149 7),(R Z2584 u58 58),Z4524⟩,⟨⟨Z270,(R (R (R Z7595 u28 28) u92 92) u116 116),Z270,Z270⟩,Z1734,(R u121 Z2963 121),Z5253⟩,⟨(R Z517 u43 43),Z1936,Z3515,(R (R (R Z5515 u29 29) u93 93) u96 96)⟩,⟨(R u65 Z847 65),(R u107 (R Z2236 u99 99) 107),Z3859,(R Z5659 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z6844 u28 28) u92 92),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1229 u84 84) u96 96),(R Z2661 u116 116),(R Z4807 u76 76)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z7739 u28 28) u92 92) u116 116),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1757,(R u62 (R u57 Z3129 57) 62),(R Z5288 u117 117)⟩,⟨(R Z625 u29 29),(R u7 Z1993 7),Z3632,(R (R Z5537 u29 29) u93 93)⟩,⟨(R (R Z914 u84 84) u90 90),(R u107 Z2270 107),Z3881,(R Z5700 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7133 u28 28) u92 92),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1386,Z2740,(R (R Z4847 u76 76) u124 124)⟩,⟨⟨(R u7 Z340 7),(R (R Z7823 u99 99) u104 104),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1825,Z3351,(R (R Z5421 u29 29) u93 93)⟩,⟨(R u7 Z710 7),(R u121 Z2115 121),Z3690,(R (R (R (R Z5571 u29 29) u93 93) u112 112) u127 127)⟩,⟨(R u20 Z982 20),(R u62 Z2356 62),(R (R Z4022 u76 76) u112 112),(R Z5733 u112 112)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z7451 u28 28) u92 92) u116 116),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u128 (R u120 Z2913 120) 128),(R Z5218 u117 117)⟩,⟨(R u1 Z398 1),(R (R (R Z1869 u99 99) u104 104) u116 116),Z3390,Z5467⟩,⟨(R u71 Z748 71),Z2164,Z3776,(R (R Z5606 u96 96) u124 124)⟩,⟨Z1103,(R Z2480 u64 64),(R (R (R Z4396 u29 29) u93 93) u112 112),(R (R Z5785 u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5868 u124 124) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u71 Z1165 71),(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z4586 u127 127)⟩,⟨⟨Z289,(R (R Z7648 u28 28) u92 92),Z289,Z289⟩,Z1741,(R u57 Z3020 57),(R Z5261 u112 112)⟩,⟨(R Z540 u76 76),Z1957,Z3563,(R (R (R (R Z5520 u29 29) u93 93) u96 96) u127 127)⟩,⟨(R u65 Z854 65),(R u107 (R Z2241 u99 99) 107),Z3863,(R Z5668 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6867 u99 99) u116 116),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1276 121),(R Z2665 u99 99),(R (R (R Z4816 u29 29) u76 76) u93 93)⟩,⟨⟨(R u71 Z328 71),(R (R (R Z7750 u28 28) u92 92) u99 99),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1763,Z3231,(R (R Z5297 u112 112) u127 127)⟩,⟨(R Z651 u93 93),(R u71 Z2018 71),Z3644,(R (R Z5545 u29 29) u93 93)⟩,⟨Z958,Z2300,Z3886,(R (R Z5707 u124 124) u127 127)⟩⟩,⟨⟨⟨Z88,(R (R Z7248 u28 28) u92 92),Z88,Z88⟩,(R Z1391 u92 92),(R u62 Z2781 62),(R (R Z4855 u76 76) u117 117)⟩,⟨⟨(R u7 Z344 7),(R (R Z7844 u104 104) u116 116),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1829,Z3359,(R (R (R Z5427 u29 29) u93 93) u117 117)⟩,⟨(R u7 Z719 7),(R u121 (R u107 Z2123 107) 121),Z3703,(R (R (R Z5576 u29 29) u93 93) u127 127)⟩,⟨(R (R u20 Z996 20) u28 28),Z2401,Z4206,(R Z5739 u117 117)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z7529 u28 28) u92 92) u116 116),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,(R u1 Z1663 1),(R u57 Z2940 57),(R (R Z5225 u29 29) u93 93)⟩,⟨(R u65 Z424 65),Z1894,Z3425,(R (R Z5490 u112 112) u117 117)⟩,⟨Z777,(R (R Z2183 u110 110) u122 122),Z3801,(R (R Z5615 u96 96) u124 124)⟩,⟨(R (R Z1124 u94 94) u118 118),(R u57 Z2518 57),(R Z4450 u96 96),(R Z5826 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6754 u28 28) u92 92),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1172 71),Z2619,(R Z4772 u76 76)⟩,⟨⟨Z296,(R (R (R Z7695 u28 28) u92 92) u116 116),Z296,Z296⟩,Z1749,(R u121 (R u107 Z3058 107) 121),(R Z5266 u124 124)⟩,⟨Z551,(R (R (R Z1976 u104 104) u110 110) u118 118),Z3570,(R (R Z5527 u29 29) u93 93)⟩,⟨(R u26 Z873 26),Z2255,Z3873,(R Z5685 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6961 u28 28) u92 92),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R u20 Z2675 20),(R (R (R Z4821 u29 29) u76 76) u93 93)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z7757 u28 28) u92 92) u116 116),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1791 u43 43),Z3319,(R Z5305 u124 124)⟩,⟨(R u78 Z689 78),Z2041,Z3656,(R (R Z5560 u29 29) u93 93)⟩,⟨(R Z967 u84 84),Z2334,(R (R (R Z3994 u29 29) u76 76) u93 93),Z5712⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z7255 u28 28) u92 92) u116 116),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1560,Z2825,(R (R Z4866 u76 76) u124 124)⟩,⟨(R u71 Z365 71),Z1836,Z3376,(R (R Z5439 u96 96) u117 117)⟩,⟨(R u7 Z725 7),Z2136,Z3713,(R (R (R (R Z5583 u29 29) u93 93) u117 117) u127 127)⟩,⟨Z1046,(R u107 Z2440 107),(R Z4318 u96 96),(R Z5761 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z7578 u28 28) u92 92),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u65 Z1694 65),(R u57 Z2946 57),(R (R Z5230 u29 29) u93 93)⟩,⟨Z440,(R Z1920 u117 117),Z3446,(R Z5498 u127 127)⟩,⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R (R Z2188 u110 110) u122 122),Z3823,(R (R (R Z5636 u96 96) u112 112) u124 124)⟩,⟨Z1129,(R u121 Z2547 121),Z4470,(R (R Z5839 u112 112) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5852 u112 112) u124 124) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1143 7),Z2576,(R Z4498 u117 117)⟩,⟨⟨Z247,(R (R (R Z7592 u28 28) u92 92) u104 104),Z247,Z247⟩,Z1712,(R u121 Z2957 121),(R (R Z5243 u96 96) u117 117)⟩,⟨(R (R Z490 u76 76) u90 90),Z1927,Z3472,(R (R (R Z5511 u29 29) u93 93) u96 96)⟩,⟨(R u65 Z840 65),(R u107 Z2225 107),Z3835,(R (R Z5645 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z6839 u28 28) u92 92),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u20 Z1193 20),Z2652,(R Z4801 u76 76)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z7736 u28 28) u92 92) u104 104),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1754,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5273 u117 117)⟩,⟨Z561,(R u7 Z1987 7),Z3616,(R (R Z5534 u29 29) u93 93)⟩,⟨Z909,Z2260,Z3878,(R Z5694 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7043 u28 28) u92 92),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1365 u28 28),(R u20 Z2686 20),(R (R Z4832 u76 76) u96 96)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z7766 u28 28) u92 92) u116 116),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1822,Z3333,(R (R (R Z5418 u29 29) u93 93) u96 96)⟩,⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R u57 Z2089 57),Z3675,(R (R (R Z5567 u29 29) u93 93) u112 112)⟩,⟨(R u20 Z976 20),(R (R Z2346 u110 110) u125 125),(R Z4004 u76 76),(R Z5728 u117 117)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R Z7446 u28 28) u92 92) u99 99),(R u20 Z161 20),(R u20 Z161 20)⟩,(R (R (R Z1603 u93 93) u96 96) u127 127),(R u120 Z2857 120),(R (R Z4892 u76 76) u124 124)⟩,⟨(R u1 Z389 1),(R (R (R Z1865 u99 99) u104 104) u116 116),Z3385,(R Z5457 u112 112)⟩,⟨(R u71 Z742 71),(R Z2160 u58 58),Z3759,(R (R Z5596 u96 96) u124 124)⟩,⟨Z1079,Z2472,(R (R Z4380 u29 29) u93 93),(R Z5775 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5859 u117 117) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1158 71),(R Z2585 u58 58),(R Z4528 u112 112)⟩,⟨⟨(R Z271 u14 14),(R (R Z7596 u28 28) u92 92),(R Z271 u14 14),(R Z271 u14 14)⟩,Z1735,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5257 u127 127)⟩,⟨(R u107 Z532 107),Z1937,Z3524,(R (R (R Z5516 u29 29) u93 93) u96 96)⟩,⟨(R u65 Z849 65),(R u107 (R Z2237 u99 99) 107),Z3860,(R Z5661 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z6846 u28 28) u92 92) u116 116),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1235,(R (R Z2662 u99 99) u116 116),(R (R Z4809 u76 76) u117 117)⟩,⟨⟨(R u71 Z325 71),(R (R Z7740 u28 28) u92 92),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1758,(R u62 (R u57 Z3130 57) 62),(R Z5292 u112 112)⟩,⟨(R u78 Z626 78),(R u7 Z1995 7),Z3633,(R (R (R Z5538 u29 29) u93 93) u117 117)⟩,⟨(R Z915 u90 90),(R (R (R Z2294 u76 76) u112 112) u124 124),Z3882,(R Z5701 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z7135 u28 28) u92 92) u116 116),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1388 u92 92),Z2744,(R (R Z4848 u76 76) u127 127)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z7825 u99 99) u104 104) u116 116),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1826,Z3352,(R (R (R Z5424 u29 29) u93 93) u112 112)⟩,⟨(R u7 Z713 7),(R u121 Z2117 121),Z3691,(R (R Z5572 u29 29) u93 93)⟩,⟨(R u20 Z983 20),(R u62 Z2360 62),(R Z4026 u76 76),(R (R Z5734 u112 112) u117 117)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z7491 u28 28) u92 92),(R Z189 u76 76),(R Z189 u76 76)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R (R (R Z5222 u29 29) u93 93) u96 96)⟩,⟨(R u65 Z415 65),Z1871,Z3415,(R Z5471 u124 124)⟩,⟨(R u71 Z749 71),Z2166,Z3778,(R (R Z5610 u96 96) u112 112)⟩,⟨Z1105,Z2507,(R (R (R Z4414 u29 29) u93 93) u124 124),(R (R Z5788 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5871 u117 117) u124 124) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1167 71),(R (R Z2611 u118 118) u122 122),(R Z4624 u112 112)⟩,⟨⟨(R u78 Z290 78),(R (R (R Z7650 u28 28) u92 92) u116 116),(R u78 Z290 78),(R u78 Z290 78)⟩,Z1743,(R u57 Z3022 57),Z5262⟩,⟨Z547,(R (R Z1973 u104 104) u118 118),Z3564,(R (R Z5522 u29 29) u93 93)⟩,⟨(R u65 Z856 65),Z2242,Z3864,(R Z5670 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6874 u104 104),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u121 Z1277 121),Z2668,(R (R (R Z4818 u29 29) u76 76) u93 93)⟩,⟨⟨(R u71 Z329 71),(R (R (R (R Z7752 u28 28) u92 92) u99 99) u116 116),(R u71 Z329 71),(R u71 Z329 71)⟩,(R Z1787 u43 43),(R Z3232 u64 64),(R Z5299 u117 117)⟩,⟨(R u78 Z679 78),(R u71 Z2019 71),Z3645,(R (R (R Z5547 u29 29) u93 93) u117 117)⟩,⟨Z961,Z2304,(R (R Z3919 u29 29) u93 93),Z5709⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z7250 u28 28) u92 92) u99 99),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1392 u92 92),(R u62 Z2789 62),(R (R Z4857 u76 76) u124 124)⟩,⟨⟨(R u71 Z361 71),(R Z7849 u116 116),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1831,Z3372,(R (R (R Z5429 u29 29) u93 93) u124 124)⟩,⟨(R u7 Z720 7),(R u121 (R u107 Z2125 107) 121),Z3708,(R (R (R Z5579 u29 29) u93 93) u124 124)⟩,⟨Z1023,Z2404,Z4212,(R Z5741 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z7530 u28 28) u92 92),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u1 Z1668 1),(R u57 Z2941 57),(R (R Z5227 u29 29) u93 93)⟩,⟨(R u65 Z427 65),Z1897,Z3427,(R (R Z5492 u112 112) u124 124)⟩,⟨(R Z780 u14 14),(R (R Z2185 u110 110) u122 122),Z3803,(R (R Z5632 u96 96) u112 112)⟩,⟨(R (R Z1126 u94 94) u118 118),(R u121 Z2535 121),(R (R Z4456 u96 96) u117 117),(R Z5831 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6783 u28 28) u92 92),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1174 71),Z2620,(R Z4774 u76 76)⟩,⟨⟨(R u7 Z304 7),(R Z7728 u116 116),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1750,(R u121 Z3059 121),(R Z5267 u127 127)⟩,⟨Z553,Z1977,Z3572,(R (R (R Z5528 u29 29) u93 93) u117 117)⟩,⟨(R u26 (R u20 Z875 20) 26),Z2256,Z3874,(R Z5687 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6992 u28 28) u92 92),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u20 Z2676 20),(R (R (R (R Z4822 u29 29) u76 76) u93 93) u117 117)⟩,⟨⟨(R u71 Z333 71),(R (R (R (R Z7761 u28 28) u92 92) u104 104) u116 116),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1818,Z3321,(R Z5306 u127 127)⟩,⟨(R (R u78 Z700 78) u110 110),Z2052,Z3663,(R (R (R Z5562 u29 29) u93 93) u117 117)⟩,⟨Z969,Z2336,(R (R (R Z3996 u29 29) u76 76) u93 93),(R Z5713 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z7322 u28 28) u92 92),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1571,Z2836,(R (R Z4867 u76 76) u127 127)⟩,⟨(R u71 Z366 71),Z1837,Z3378,(R Z5447 u112 112)⟩,⟨(R u71 Z733 71),Z2141,Z3715,(R (R (R (R Z5586 u29 29) u93 93) u124 124) u127 127)⟩,⟨(R Z1072 u117 117),(R (R Z2451 u112 112) u127 127),Z4322,(R Z5767 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z7588 u28 28) u92 92),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u65 Z1695 65),(R u57 Z2947 57),(R (R (R Z5231 u29 29) u93 93) u117 117)⟩,⟨(R u26 Z456 26),(R Z1922 u117 117),Z3449,(R Z5502 u127 127)⟩,⟨Z811,(R u107 Z2216 107),Z3824,(R (R Z5639 u96 96) u117 117)⟩,⟨(R u7 Z1132 7),(R u121 Z2548 121),Z4474,(R (R Z5841 u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5855 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u7 Z1145 7),(R Z2581 u58 58),(R Z4506 u124 124)⟩,⟨⟨(R Z268 u14 14),(R (R Z7593 u28 28) u92 92),(R Z268 u14 14),(R Z268 u14 14)⟩,Z1723,(R u121 Z2961 121),Z5247⟩,⟨Z493,Z1928,Z3475,(R (R (R Z5513 u29 29) u93 93) u96 96)⟩,⟨(R u65 Z843 65),(R u107 Z2228 107),Z3854,(R (R (R Z5648 u96 96) u117 117) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z6841 u28 28) u92 92) u99 99),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u120 Z1212 120),Z2657,(R Z4803 u76 76)⟩,⟨⟨(R u71 Z321 71),(R (R Z7737 u28 28) u92 92),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1755,(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z5276 u127 127)⟩,⟨Z564,(R u7 Z1990 7),Z3619,(R (R (R Z5535 u29 29) u93 93) u112 112)⟩,⟨(R (R Z911 u84 84) u90 90),Z2261,Z3879,(R Z5696 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7072 u28 28) u92 92),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1379,Z2722,(R (R Z4842 u76 76) u112 112)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z7768 u28 28) u92 92) u116 116),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1823,Z3337,(R (R Z5419 u29 29) u93 93)⟩,⟨Z705,(R Z2105 u43 43),Z3677,(R (R (R (R Z5568 u29 29) u93 93) u112 112) u117 117)⟩,⟨(R u20 Z977 20),(R u62 Z2351 62),(R Z4010 u76 76),(R Z5730 u124 124)⟩⟩,⟨⟨⟨Z163,(R (R Z7449 u28 28) u92 92),Z163,Z163⟩,(R (R Z1604 u96 96) u127 127),(R u120 Z2858 120),(R (R Z5208 u29 29) u93 93)⟩,⟨(R u1 Z392 1),(R (R Z1866 u99 99) u104 104),Z3386,Z5459⟩,⟨(R u71 Z745 71),(R Z2161 u58 58),Z3762,(R Z5602 u96 96)⟩,⟨Z1088,(R Z2475 u64 64),(R (R Z4392 u29 29) u93 93),(R Z5778 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5862 u124 124) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u71 Z1161 71),Z2596,(R Z4540 u117 117)⟩,⟨⟨(R Z272 u14 14),(R Z7628 u116 116),(R Z272 u14 14),(R Z272 u14 14)⟩,Z1739,Z3018,Z5258⟩,⟨(R u107 Z535 107),Z1945,Z3525,(R (R (R (R Z5517 u29 29) u93 93) u96 96) u117 117)⟩,⟨(R u65 Z851 65),(R u107 (R Z2239 u99 99) 107),Z3861,Z5666⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z6864 u99 99) u104 104),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u57 (R u26 Z1239 26) 57),(R (R Z2663 u99 99) u116 116),(R (R (R Z4814 u29 29) u76 76) u93 93)⟩,⟨⟨(R u71 Z326 71),(R (R (R Z7746 u28 28) u92 92) u116 116),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1760,(R u62 Z3191 62),(R (R Z5294 u112 112) u117 117)⟩,⟨(R u78 Z629 78),(R u7 Z1996 7),Z3641,(R (R (R Z5540 u29 29) u93 93) u124 124)⟩,⟨(R (R Z916 u84 84) u90 90),Z2295,Z3883,(R (R Z5703 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7192 u28 28) u92 92),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1389 u92 92),(R u62 Z2777 62),(R Z4851 u76 76)⟩,⟨⟨(R u7 Z342 7),(R (R Z7828 u99 99) u116 116),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1827,Z3353,(R (R Z5425 u29 29) u93 93)⟩,⟨(R u7 Z714 7),(R u121 Z2119 121),Z3692,(R (R (R Z5573 u29 29) u93 93) u117 117)⟩,⟨(R u20 Z986 20),(R u62 Z2362 62),(R (R Z4042 u76 76) u124 124),(R (R Z5736 u112 112) u124 124)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z7512 u28 28) u92 92),(R Z190 u84 84),(R Z190 u84 84)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z2938 57),(R (R Z5223 u29 29) u93 93)⟩,⟨(R u65 Z418 65),Z1879,Z3422,(R Z5488 u112 112)⟩,⟨(R u71 Z751 71),Z2171,Z3780,(R Z5611 u96 96)⟩,⟨Z1108,(R u57 Z2509 57),(R (R (R Z4418 u29 29) u93 93) u127 127),(R (R Z5821 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6411 u28 28) u92 92),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1169 71),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z4720 u117 117) u127 127)⟩,⟨⟨(R u78 Z291 78),(R Z7683 u116 116),(R u78 Z291 78),(R u78 Z291 78)⟩,Z1744,(R u57 Z3029 57),Z5263⟩,⟨Z548,(R (R (R Z1974 u104 104) u110 110) u118 118),Z3566,(R (R (R Z5525 u29 29) u93 93) u112 112)⟩,⟨Z864,Z2253,Z3866,(R Z5671 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6876 u104 104) u116 116),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1282 u90 90) u93 93),(R u20 Z2670 20),(R (R (R (R Z4819 u29 29) u76 76) u93 93) u112 112)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z7753 u28 28) u92 92) u99 99),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1788,(R Z3233 u64 64),(R Z5301 u124 124)⟩,⟨(R u78 Z680 78),(R u71 Z2023 71),Z3647,(R (R (R Z5549 u29 29) u93 93) u124 124)⟩,⟨(R Z964 u84 84),Z2310,(R Z3984 u76 76),(R Z5710 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z7251 u28 28) u92 92),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1393,(R u62 Z2790 62),(R Z4863 u76 76)⟩,⟨⟨(R u71 Z362 71),(R Z7851 u116 116),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1834,Z3373,(R (R (R Z5430 u29 29) u93 93) u127 127)⟩,⟨(R u7 Z722 7),(R u121 Z2126 121),Z3710,(R (R (R Z5580 u29 29) u93 93) u127 127)⟩,⟨Z1030,(R Z2423 u43 43),(R Z4240 u117 117),(R (R Z5748 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7562 u116 116),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u1 Z1672 1),(R u57 Z2942 57),(R (R (R Z5228 u29 29) u93 93) u112 112)⟩,⟨(R u65 Z431 65),Z1899,Z3441,(R Z5495 u117 117)⟩,⟨(R Z782 u14 14),(R Z2186 u122 122),Z3805,(R (R Z5633 u96 96) u112 112)⟩,⟨(R (R Z1127 u94 94) u118 118),(R u121 Z2541 121),(R (R Z4462 u96 96) u124 124),(R (R Z5834 u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6796 u28 28) u92 92),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1175 71),Z2623,(R Z4778 u76 76)⟩,⟨⟨(R u7 Z317 7),(R (R Z7733 u28 28) u92 92),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1751,(R u121 (R u107 Z3060 107) 121),Z5269⟩,⟨Z555,(R u7 Z1981 7),Z3575,(R (R (R Z5530 u29 29) u93 93) u124 124)⟩,⟨(R u26 (R u20 Z879 20) 26),Z2257,Z3875,(R (R Z5691 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6997 u28 28) u92 92),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1341,Z2680,(R (R (R (R Z4824 u29 29) u76 76) u93 93) u124 124)⟩,⟨⟨Z334,(R (R Z7763 u28 28) u92 92),Z334,Z334⟩,Z1819,Z3322,(R (R Z5308 u117 117) u124 124)⟩,⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R Z2053 u56 56),Z3665,(R (R (R Z5564 u29 29) u93 93) u124 124)⟩,⟨(R u20 Z971 20),(R (R Z2342 u110 110) u125 125),(R (R Z3997 u76 76) u96 96),(R Z5715 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z7353 u28 28) u92 92),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1600 u93 93) u96 96),Z2843,(R (R Z4884 u76 76) u112 112)⟩,⟨(R u71 Z368 71),Z1838,Z3380,(R Z5452 u124 124)⟩,⟨(R u71 Z736 71),Z2151,Z3750,(R Z5588 u96 96)⟩,⟨(R (R Z1074 u93 93) u117 117),Z2459,Z4326,(R Z5769 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z7589 u28 28) u92 92),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u65 Z1703 65),(R (R u57 Z2948 57) u58 58),(R (R (R Z5233 u29 29) u93 93) u124 124)⟩,⟨(R Z462 u14 14),(R Z1923 u117 117),Z3469,(R (R Z5508 u124 124) u127 127)⟩,⟨(R u1 Z817 1),(R u107 Z2219 107),Z3825,(R (R Z5641 u96 96) u124 124)⟩,⟨(R u7 Z1137 7),(R Z2556 u117 117),Z4482,(R (R Z5842 u112 112) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16160 ok16160)
