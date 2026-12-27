import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s35282 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1053942377423388726) (lf 155653) (lf 155653)) (node (lf 123708011454617) (lf 981890277923356712) (lf 123708011454617) (lf 123708011454617)) (node (lf 113812943986883) (lf 8486511196778003169364) (lf 113812943986883) (lf 113812943986883)) (node (lf 802884) (lf 7305658338692754096160) (lf 802884) (lf 802884))) (node (node (lf 352267) (lf 1053968763756265483) (lf 352267) (lf 352267)) (node (lf 6862972516324592599178) (lf 7822320301741961707564) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082885) (lf 7305631303900850290696) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194347) (lf 111062083518506) (lf 16175194347) (lf 16175194347))) (node (node (lf 1812111379) (lf 7379562404179991855128) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607889) (lf 8486511180285328752694) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085524113) (lf 7453232280287582666764) (lf 123709085524113) (lf 123709085524113)) (lf 3195149)) (node (node (lf 6862900449933387776138) (lf 1116992773615435804) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1532063) (lf 1117012567240949824) (lf 1532063) (lf 1532063)) (node (lf 122610245001371) (lf 87970996813846) (lf 122610245001371) (lf 122610245001371)) (lf 9060024331))) (node (node (node (lf 1597603) (lf 900825487919087680) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 963882476215304232) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 1117024663613866074) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143297191) (lf 7674737335355692335136) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112710479093893) (lf 7379400274593406222360) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739125925) (lf 8634031084182186917932) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117504253868195217548) (lf 93467615510536) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584202800) (lf 127556503666756) (lf 7584202800) (lf 7584202800))) (node (node (lf 47830433718291) (lf 8043699234030272217112) (lf 47830433718291) (lf 47830433718291)) (node (lf 12550824099) (lf 8265042167208377647162) (lf 12550824099) (lf 12550824099)) (node (lf 102157552558725185994768402) (lf 1044942875085275148) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3227927)) (node (node (lf 121506840682637) (lf 7896107269240841109532) (lf 121506840682637) (lf 121506840682637)) (node (lf 1597507) (lf 8633995070778330677320) (lf 1597507) (lf 1597507)) (node (lf 14832738461) (lf 7453277321781414592534) (lf 14832738461) (lf 14832738461)) (lf 954846692946640920))) (node (node (node (lf 11074117765) (lf 1080973871060746312) (lf 11074117765) (lf 11074117765)) (node (lf 30239321546787) (lf 1080981565829988392) (lf 30239321546787) (lf 30239321546787)) (node (lf 8560226109437932765320) (lf 6493884492663606050824) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925227) (lf 127555698196516) (lf 1925227) (lf 1925227))) (node (node (lf 1695883) (lf 981868287690604568) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 7379535399074901999670) (lf 7449468971) (lf 7449468971)) (node (lf 14966989007) (lf 8191291192222633558024) (lf 14966989007) (lf 14966989007)) (node (lf 1085497268139327664) (lf 15570862148) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 7896026205551489900678) (lf 8634085116382599184408) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639143) (lf 1117019163908161594) (lf 12416639143) (lf 12416639143)) (node (lf 5704810516) (lf 891800691847462932) (lf 5704810516) (lf 5704810516)) (lf 3195179)) (node (node (lf 10671579287) (lf 8634085118581622439964) (lf 10671579287) (lf 10671579287)) (node (lf 42336097181763) (lf 8486484168583169130568) (lf 42336097181763) (lf 42336097181763)) (node (lf 122610245099679) (lf 15570485270) (lf 122610245099679) (lf 122610245099679)) (lf 954848891969896476))) (node (node (node (lf 40134926082057) (lf 136353669611527) (lf 40134926082057) (lf 40134926082057)) (node (lf 26391030824968) (lf 8633895976193365557292) (lf 26391030824968) (lf 26391030824968)) (node (lf 120410416439491) (lf 5682272789415183171592) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906726093) (lf 7674737338654227218470) (lf 15906726093) (lf 15906726093))) (node (node (lf 3288604689) (lf 7379517368183718068248) (lf 3288604689) (lf 3288604689)) (node (lf 62125695672361) (lf 8486403093894271664182) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750363153) (lf 7453160222693544607756) (lf 53331750363153) (lf 53331750363153)) (lf 2039992)) (node (node (lf 101165808427144) (lf 136349911154716) (lf 101165808427144) (lf 101165808427144)) (node (lf 3959832618) (lf 8633995066380284166208) (lf 3959832618) (lf 3959832618)) (node (lf 122060220809366) (lf 936856480001851412) (lf 122060220809366) (lf 122060220809366)) (lf 3342667)) (node (node (lf 87045020344130017658339344) (lf 864791188308672552) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 117111478853765) (lf 1117009269511323724) (lf 117111478853765) (lf 117111478853765)) (node (lf 123709958095056) (lf 6494019610548032061466) (lf 123709958095056) (lf 123709958095056)) (lf 128651921014824)))) (node (node (node (node (lf 1138821) (lf 136351656796214) (lf 1138821) (lf 1138821)) (node (lf 8265006124671624773784) (lf 1080969471201902632) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 127007486189767) (lf 1117019165652992084) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892455) (lf 7305676353091263610912) (lf 1892455) (lf 1892455))) (node (node (lf 1400971) (lf 136354878021734) (lf 1400971) (lf 1400971)) (node (lf 8633913991695749628042) (lf 8486403088396713525292) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121509793849541) (lf 8781370829800298774536) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192058063) (lf 107763951239216) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013723795) (lf 8265006119719660945432) (lf 12013723795) (lf 12013723795)) (node (lf 1080969475564880016) (lf 8855473083357955145782) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 8265082710607389065360) (lf 7453250294686092181516) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3162383)) (node (node (lf 8043618172539877081226) (lf 7379562406379015110684) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1581121) (lf 1117015865775882304) (lf 1581121) (lf 1581121)) (node (lf 999920078253801626) (lf 6493992586751244533782) (lf 999920078253801626) (lf 999920078253801626)) (lf 702645114081869848))) (node (node (node (lf 1409359877) (lf 1053947875249963072) (lf 1409359877) (lf 1409359877)) (node (lf 12013887651) (lf 1053954470104891432) (lf 12013887651) (lf 12013887651)) (node (lf 114912455614661) (lf 8855491120846208843872) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071984270166769830) (lf 122056528871456) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 7526974222789667537028) (lf 8486204919017992585240) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577741) (lf 8634058105779951190060) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898083468) (lf 8781442887394336833544) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192107217) (lf 13557497930) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 47832447049751) (lf 8855355973274968883224) (lf 47832447049751) (lf 47832447049751)) (node (lf 1507506) (lf 1117002671233499194) (lf 1507506) (lf 1507506)) (node (lf 14295916691) (lf 15570403340) (lf 14295916691) (lf 14295916691)) (lf 3244315)) (node (node (lf 120956816408716) (lf 8633977032190565351452) (lf 120956816408716) (lf 120956816408716)) (node (lf 5033746499) (lf 8043735289215570313288) (lf 5033746499) (lf 5033746499)) (node (lf 53332690001999) (lf 127555698081814) (lf 53332690001999) (lf 53332690001999)) (lf 1008889888743620632))) (node (node (node (lf 1105927) (lf 981896878013235276) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 136354072313896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 76974940848136) (lf 1663051) (lf 1663051)) (node (lf 58830449360938) (lf 15570599972) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1433759) (lf 1080947480969150488) (lf 1433759) (lf 1433759)) (node (lf 1450159) (lf 1116994974383554614) (lf 1450159) (lf 1450159)) (node (lf 16040714443) (lf 130851011411976) (lf 16040714443) (lf 16040714443)) (node (lf 811059) (lf 1044949476047454278) (lf 811059) (lf 811059))) (node (node (lf 13745439023113) (lf 1117019161626460184) (lf 13745439023113) (lf 13745439023113)) (node (lf 12282388631) (lf 7822320312737077985344) (lf 12282388631) (lf 12282388631)) (node (lf 14295908548) (lf 765702099425329172) (lf 14295908548) (lf 14295908548)) (lf 3178801)) (node (node (lf 14966579351) (lf 1117021360918183964) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 8486511190180933402696) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038111) (lf 828750302701420570) (lf 14967038111) (lf 14967038111)) (lf 136349911965724))) (node (node (node (lf 84122371432581) (lf 1035945571099918422) (lf 84122371432581) (lf 84122371432581)) (node (lf 58827831877675) (lf 8264979109117012951084) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634004080183119200394) (lf 828744803935240200) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906480301) (lf 1044949473899970598) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715085) (lf 1116992773347000344) (lf 10805715085) (lf 10805715085)) (node (lf 62125695639569) (lf 8265060179407863906358) (lf 62125695639569) (lf 62125695639569)) (node (lf 123709085573325) (lf 7231817308207136849932) (lf 123709085573325) (lf 123709085573325)) (lf 1958111)) (node (node (lf 50029725442067) (lf 7527046286976412385308) (lf 50029725442067) (lf 50029725442067)) (node (lf 12550824107) (lf 8043735284817523802176) (lf 12550824107) (lf 12550824107)) (node (lf 1794139) (lf 936859778536783892) (lf 1794139) (lf 1794139)) (lf 3211615)) (node (node (lf 123705863954589) (lf 1053942375476805672) (lf 123705863954589) (lf 123705863954589)) (node (lf 918844288368394372) (lf 8486511192379956658252) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709823778976) (lf 936849887898239002) (lf 123709823778976) (lf 123709823778976)) (lf 16644137000)))) (node (node (node (node (lf 1204359) (lf 918836587893719098) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 963880277192015912) (lf 1335331) (lf 1335331)) (node (lf 127008023109831) (lf 1117015867252277334) (lf 127008023109831) (lf 127008023109831)) (node (lf 531481387455791142) (lf 1044931881311010848) (lf 531481387455791142) (lf 531481387455791142))) (node (node (lf 80999653353768227677749252) (lf 136355146457194) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 7822338316140471222316) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301381) (lf 1044925282630533128) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943823) (lf 7674755358550294872112) (lf 16040943823) (lf 16040943823))) (node (node (lf 945853788618670227) (lf 1116998270905221144) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 3691405347) (lf 1117024661197946934) (lf 3691405347) (lf 3691405347)) (node (lf 8855446076609772716176) (lf 96766418878476) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3293455)) (node (node (lf 15944730714125) (lf 8043645193033766928412) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362469408) (lf 8855491103254022799424) (lf 4362469408) (lf 4362469408)) (node (lf 14832853205) (lf 6494001593950499291158) (lf 14832853205) (lf 14832853205)) (lf 774702707851493400))) (node (node (node (lf 2483134469) (lf 918844280247222283) (lf 2483134469) (lf 2483134469)) (node (lf 2751766563) (lf 981901273039798312) (lf 2751766563) (lf 2751766563)) (node (lf 114912455614601) (lf 1117024664419172454) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835915977) (lf 91270471270436) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81605370723245044590002182) (lf 774702701744554008) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693907596) (lf 8634085127377715462188) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449747535) (lf 7674728314962298044424) (lf 7449747535) (lf 7449747535)) (node (lf 132507057856721) (lf 108864805060676) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 87421443301523) (lf 8486457120597125791768) (lf 87421443301523) (lf 87421443301523)) (node (lf 1499191) (lf 1117009268303364154) (lf 1499191) (lf 1499191)) (node (lf 14698569923) (lf 10066509844) (lf 14698569923) (lf 14698569923)) (lf 3277089)) (node (node (lf 6375612447) (lf 8855355975473992138780) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 8855392028460266979400) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195735) (lf 107762206408726) (lf 123710025195735) (lf 123710025195735)) (lf 1080947482513244184))) (node (node (node (lf 581639) (lf 136353133158476) (lf 581639) (lf 581639)) (node (lf 1035927981061849222) (lf 136354475016232) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979639883) (lf 747672307484491784) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411962027) (lf 1044931881713664038) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1187857) (lf 7084324427007554584600) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 8633941017687197483062) (lf 16040452267) (lf 16040452267)) (node (lf 8781650092566125297862) (lf 936825693675880460) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859763) (lf 15570911306) (lf 1859763) (lf 1859763))) (node (node (lf 101715631349911) (lf 774704900767809564) (lf 101715631349911) (lf 101715631349911)) (node (lf 16711622839) (lf 8486403099391829803072) (lf 16711622839) (lf 16711622839)) (node (lf 52232641470487) (lf 11140382740) (lf 52232641470487) (lf 52232641470487)) (lf 3350935)) (node (node (lf 53328528793625) (lf 900814488306286632) (lf 53328528793625) (lf 53328528793625)) (node (lf 5167947781) (lf 8634112164368642523208) (lf 5167947781) (lf 5167947781)) (node (lf 6510329936) (lf 87971265249306) (lf 6510329936) (lf 6510329936)) (lf 105562176487464))) (node (node (node (lf 684626317392527492) (lf 136353804247126) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102816082665643) (lf 7527136367765052981292) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679437) (lf 1044917586049024008) (lf 1679437) (lf 1679437)) (node (lf 62129856929871) (lf 7305703380186586021930) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11879456905) (lf 7822257240352062128152) (lf 11879456905) (lf 11879456905)) (node (lf 91882494649641645491191824) (lf 8634031089679745056822) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 132506252353743) (lf 84671790792716) (lf 132506252353743) (lf 132506252353743)) (lf 3227907)) (node (node (lf 85231410240267290920763402) (lf 8633850931400998748188) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953542831) (lf 1117009268706017344) (lf 12953542831) (lf 12953542831)) (node (lf 51683154018330) (lf 1900564) (lf 51683154018330) (lf 51683154018330)) (lf 3285391)) (node (node (lf 88521223381137) (lf 900822184887795752) (lf 88521223381137) (lf 88521223381137)) (node (lf 1630279) (lf 8634112166567665778764) (lf 1630279) (lf 1630279)) (node (lf 811043) (lf 107762474844186) (lf 811043) (lf 811043)) (lf 1080958477629521964)))) (node (node (node (node (lf 1335435) (lf 1053944576715079738) (lf 1335435) (lf 1335435)) (node (lf 2886000675) (lf 1053952271081603112) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489772093574) (lf 1117015867520712794) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407277777095) (lf 7305793446681575456800) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 95118293082253) (lf 6346382606463792283672) (lf 95118293082253) (lf 95118293082253)) (node (lf 26391299260428) (lf 1117004869317263404) (lf 26391299260428) (lf 26391299260428)) (node (lf 130306155323533) (lf 91268592222216) (lf 130306155323533) (lf 130306155323533)) (node (lf 8855513644349823500462) (lf 15570698288) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182728842672787832836) (lf 8633977029991542095896) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1466531) (lf 7527172404258653405242) (lf 1466531) (lf 1466531)) (node (lf 6107619411) (lf 936849886958714892) (lf 6107619411) (lf 6107619411)) (lf 3227925)) (node (node (lf 17594132365324) (lf 8855301932278463594524) (lf 17594132365324) (lf 17594132365324)) (node (lf 12953526433) (lf 7896125307828606435400) (lf 12953526433) (lf 12953526433)) (node (lf 15101305037) (lf 6494019608349008805910) (lf 15101305037) (lf 15101305037)) (lf 837753102903230488))) (node (node (node (lf 4630814725) (lf 954873081494143048) (lf 4630814725) (lf 4630814725)) (node (lf 10773096719422698307588) (lf 136353669611560) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 128106595131529) (lf 5903588682303826657288) (lf 128106595131529) (lf 128106595131529)) (node (lf 131957033582792) (lf 96768029491236) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 1433745) (lf 900803493189976088) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 1117019162968637484) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 1044943974328483848) (lf 6375989319) (lf 6375989319)) (node (lf 1085498367919587536) (lf 1044946177378304068) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 118209782145171) (lf 1117010365533306904) (lf 118209782145171) (lf 118209782145171)) (node (lf 531454995955236886) (lf 8486511182484352008250) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 46734814781461) (lf 936833390257324052) (lf 46734814781461) (lf 46734814781461)) (lf 3227943)) (node (node (lf 10805829787) (lf 1117010365801742364) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 8634040106774604464200) (lf 14161633475) (lf 14161633475)) (node (lf 15101321423) (lf 7674755344256643710998) (lf 15101321423) (lf 15101321423)) (lf 837755301926486044))) (node (node (node (lf 1630343) (lf 981901276059746388) (lf 1630343) (lf 1630343)) (node (lf 26940786663433) (lf 1080992560946429992) (lf 26940786663433) (lf 26940786663433)) (node (lf 129206509478091) (lf 891787497707831304) (lf 129206509478091) (lf 129206509478091)) (node (lf 1071986469458493610) (lf 12349390886) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5435957261) (lf 8855211858086892765208) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 7822320307239519846454) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 6124994649384040972300) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986798647) (lf 15973810286) (lf 7986798647) (lf 7986798647))) (node (node (lf 87971199107208) (lf 954848888546983964) (lf 87971199107208) (lf 87971199107208)) (node (lf 16711688377) (lf 7822338327135587500096) (lf 16711688377) (lf 16711688377)) (node (lf 122609976631495) (lf 11811553300) (lf 122609976631495) (lf 122609976631495)) (lf 3227975)) (node (node (lf 53330676293661) (lf 1008900880973791272) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111478853827) (lf 1117024662405906504) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025212113) (lf 7231871359099246788634) (lf 123710025212113) (lf 123710025212113)) (lf 112155286634507))) (node (node (node (lf 900803498022609030) (lf 1035951068658057312) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 129205167038635) (lf 8486367059599694495788) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388872717) (lf 84671522357256) (lf 44535388872717) (lf 44535388872717)) (node (lf 110620845065368920025317422) (lf 999900283755282474) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14027202705) (lf 8486340027006813945880) (lf 14027202705) (lf 14027202705)) (node (lf 132504104607919) (lf 1117010367546572854) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353741) (lf 87970325725196) (lf 132506252353741) (lf 132506252353741)) (lf 3178761)) (node (node (lf 120407060603027) (lf 7379517370382741323804) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581231) (lf 1117010368217661504) (lf 1581231) (lf 1581231)) (node (lf 122610379350171) (lf 1044919786011836438) (lf 122610379350171) (lf 122610379350171)) (lf 3187075)) (node (node (lf 123705863938193) (lf 900825483422728232) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630687948871) (lf 1117024662674341964) (lf 56630687948871) (lf 56630687948871)) (node (lf 15504007331) (lf 15570518042) (lf 15504007331) (lf 15504007331)) (lf 900819985864507399))))) (node (node (node (node (node (lf 286725) (lf 1053942375476805643) (lf 286725) (lf 286725)) (node (lf 123708011454609) (lf 1008911876090232872) (lf 123708011454609) (lf 123708011454609)) (node (lf 118210990497987) (lf 8855446078252865290324) (lf 118210990497987) (lf 118210990497987)) (node (lf 802852) (lf 7453232291282698944544) (lf 802852) (lf 802852))) (node (node (lf 614411) (lf 1080990363466727526) (lf 614411) (lf 614411)) (node (lf 8633859947400709554314) (lf 7896107278036934131756) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510062301387) (lf 7453205256490795139080) (lf 121510062301387) (lf 121510062301387)) (node (lf 132507192090831) (lf 15570649130) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1812127763) (lf 7527136356769936703512) (lf 1812127763) (lf 1812127763)) (node (lf 864788446912544912) (lf 8855446061760190873654) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 132505178546321) (lf 91268860657676) (lf 132505178546321) (lf 132505178546321)) (lf 3244301)) (node (node (lf 8043492070650799079562) (lf 7379535384781250838556) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1499311) (lf 8486511185782886891584) (lf 1499311) (lf 1499311)) (node (lf 120410684874907) (lf 1044923084546768918) (lf 120410684874907) (lf 120410684874907)) (lf 117656804573195))) (node (node (node (lf 7158066364012550996100) (lf 963875882433953856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 981896874993221672) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 8634112177562782056544) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071984270166999238) (lf 108862389141536) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 112711552835717) (lf 7526974227183351070744) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125901) (lf 8855392013067104190508) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707800064226900869260) (lf 96766150443016) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129789599792) (lf 13289062470) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 47830836387863) (lf 8265060162915189489688) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550824083) (lf 8486403096093294919738) (lf 12550824083) (lf 12550824083)) (node (lf 14430150867) (lf 7674737324360576057356) (lf 14430150867) (lf 14430150867)) (lf 3277079)) (node (node (lf 87971467575436) (lf 8043681221830785957916) (lf 87971467575436) (lf 87971467575436)) (node (lf 4765294659) (lf 8855355999663247949896) (lf 4765294659) (lf 4765294659)) (node (lf 8265136760400524181660) (lf 96767089967126) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 963853892201398296))) (node (node (node (lf 13221601413) (lf 136352864723016) (lf 13221601413) (lf 13221601413)) (node (lf 56628540153895) (lf 136353803845672) (lf 56628540153895) (lf 56628540153895)) (node (lf 1044945627757707400) (lf 7231754255613330292744) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 61030076604459) (lf 107763145932836) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302663) (lf 1008889885857480728) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 8264979114614571089974) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 1044949471886704648) (lf 16040730831) (lf 16040730831)) (node (lf 974947) (lf 130855037943876) (lf 974947) (lf 974947))) (node (node (lf 7896026205551422750854) (lf 8855446045267516456984) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639127) (lf 1117021362931449914) (lf 12416639127) (lf 12416639127)) (node (lf 121510330785989) (lf 936836688792256532) (lf 121510330785989) (lf 121510330785989)) (lf 3244331)) (node (node (lf 1302683) (lf 8855446047466539712540) (lf 1302683) (lf 1302683)) (node (lf 46734143692867) (lf 8634058121173113978952) (lf 46734143692867) (lf 46734143692867)) (node (lf 14967070927) (lf 130851950936086) (lf 14967070927) (lf 14967070927)) (lf 963856091224653852))) (node (node (node (lf 79790579942186610048679940) (lf 136353670029396) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 8855256905078282829868) (lf 1400875) (lf 1400875)) (node (lf 129207314800843) (lf 5903633718300100444168) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726061) (lf 108862791794726) (lf 15906726061) (lf 15906726061))) (node (node (lf 5436088337) (lf 8264961083723387158552) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446957) (lf 8633977046484216512566) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192721) (lf 7674521151578461880332) (lf 62128917192721) (lf 62128917192721)) (lf 16712007864)) (node (node (lf 1269787) (lf 6715389547731715719196) (lf 1269787) (lf 1269787)) (node (lf 3959832602) (lf 8855355995265201438784) (lf 3959832602) (lf 3959832602)) (node (lf 118211594469526) (lf 13153894420) (lf 118211594469526) (lf 118211594469526)) (lf 3178833)) (node (node (lf 87046200935750735069642768) (lf 900819985864507432) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117111747289221) (lf 1117010369022967884) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709958095008) (lf 828755800259641370) (lf 123709958095008) (lf 123709958095008)) (lf 131950455947304)))) (node (node (node (node (lf 1204357) (lf 900822184887795719) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624773776) (lf 136352327270440) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127008023060679) (lf 1117021364676280404) (lf 127008023060679) (lf 127008023060679)) (node (lf 61029808136231) (lf 93469226123296) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1663115) (lf 1080992562489983082) (lf 1663115) (lf 1663115)) (node (lf 1417261) (lf 8633977040986658373676) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 6272631650169745866760) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194319) (lf 7674737344151785357360) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161207443) (lf 8486367048604578218008) (lf 14161207443) (lf 14161207443)) (node (lf 1080969475564863632) (lf 1117019163639726134) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8855378520966094717072) (lf 93467883945996) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3211535)) (node (node (lf 1286173) (lf 7527136358968959959068) (lf 1286173) (lf 1286173)) (node (lf 4362469408) (lf 8634112159970596012096) (lf 4362469408) (lf 4362469408)) (node (lf 990912328639266970) (lf 90170020102166) (lf 990912328639266970) (lf 990912328639266970)) (lf 83565568262151))) (node (node (node (lf 2483101701) (lf 136352327852096) (lf 2483101701) (lf 2483101701)) (node (lf 15235113123) (lf 1080976068271767592) (lf 15235113123) (lf 15235113123)) (node (lf 128106595147973) (lf 1117021365481586784) (lf 128106595147973) (lf 128106595147973)) (node (lf 1071983720075411622) (lf 15570567200) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7527046280383705464964) (lf 8633778871607937433624) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 8855419034664868462636) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465227) (lf 12349145096) (lf 5436465227) (lf 5436465227)) (node (lf 132507192074449) (lf 13960151120) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84022336846697872777953286) (lf 1117004867975086104) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12349489316) (lf 8265060181606887161914) (lf 12349489316) (lf 12349489316)) (node (lf 14698602707) (lf 130851279847436) (lf 14698602707) (lf 14698602707)) (lf 3277083)) (node (node (lf 120957017759884) (lf 8855337961075482624028) (lf 120957017759884) (lf 120957017759884)) (node (lf 13356277955) (lf 8265096218100487585864) (lf 13356277955) (lf 13356277955)) (node (lf 53332690001951) (lf 7305793441184017317910) (lf 53332690001951) (lf 53332690001951)) (lf 1035911486239457304))) (node (node (node (lf 73735) (lf 1008918475777507404) (lf 73735) (lf 73735)) (node (lf 127005875298467) (lf 1035951066443415592) (lf 127005875298467) (lf 127005875298467)) (node (lf 50033081294923) (lf 1044912088490803208) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407546245323) (lf 1044928583178731558) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1695903) (lf 136349642719256) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 7379562420672666271798) (lf 16040468655) (lf 16040468655)) (node (lf 14966972615) (lf 882782497342128140) (lf 14966972615) (lf 14966972615)) (node (lf 679987) (lf 122059079008326) (lf 679987) (lf 679987))) (node (node (lf 18143619768329) (lf 8855491081263790243864) (lf 18143619768329) (lf 18143619768329)) (node (lf 828762948696850582) (lf 7896107289032050409536) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 120960574963908) (lf 792723697592205332) (lf 120960574963908) (lf 120960574963908)) (lf 3211569)) (node (node (lf 1826975) (lf 1117024659453116444) (lf 1826975) (lf 1826975)) (node (lf 5167980613) (lf 8634085142770878251080) (lf 5167980613) (lf 5167980613)) (node (lf 8265145767599913156766) (lf 7231844337501482516506) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 94567060045864))) (node (node (node (lf 110510650499205) (lf 1035945568885194763) (lf 110510650499205) (lf 110510650499205)) (node (lf 58827831861283) (lf 8855274919476792344620) (lf 58827831861283) (lf 58827831861283)) (node (lf 8634058124478226456714) (lf 7305586267904576503816) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1080994218401956012) (lf 122056931524646) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 11879456909) (lf 7084387477402337886232) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446929) (lf 8633995060882726027318) (lf 62126769446929) (lf 62126769446929)) (node (lf 132505178595533) (lf 7305604284502109274124) (lf 132505178595533) (lf 132505178595533)) (lf 1949918)) (node (node (lf 50031738724379) (lf 7822194192156302082076) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550824091) (lf 8265096213702441074752) (lf 12550824091) (lf 12550824091)) (node (lf 52232909840411) (lf 13556596756) (lf 52232909840411) (lf 52232909840411)) (lf 3318163)) (node (node (lf 106113677910169) (lf 1080963973643681832) (lf 106113677910169) (lf 106113677910169)) (node (lf 954873085387358340) (lf 8634085144969901506636) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1859683) (lf 12349292570) (lf 1859683) (lf 1859683)) (lf 900814492534374444)))) (node (node (node (node (lf 1335431) (lf 981886982677020730) (lf 1335431) (lf 1335431)) (node (lf 2617548835) (lf 981894675969933352) (lf 2617548835) (lf 2617548835)) (node (lf 7896134315035445444742) (lf 1117019165787209814) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407277777123) (lf 891813892027105312) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 81000833945388945089052676) (lf 136355549077616) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 8043699245025388494892) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 6272640657369000624136) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943791) (lf 111062486171696) (lf 16040943791) (lf 16040943791))) (node (node (lf 46730922074131) (lf 7527172385566955733016) (lf 46730922074131) (lf 46730922074131)) (node (lf 3691405331) (lf 7379562422871689527354) (lf 3691405331) (lf 3691405331)) (node (lf 1728595) (lf 1044931879968833548) (lf 1728595) (lf 1728595)) (lf 3326223)) (node (node (lf 18143888187405) (lf 8265006121918684200988) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362469408) (lf 1117021363334103104) (lf 4362469408) (lf 4362469408)) (node (lf 14832853197) (lf 7453232285785140805654) (lf 14832853197) (lf 14832853197)) (lf 819738704125280280))) (node (node (node (lf 4630618117) (lf 918844284475113544) (lf 4630618117) (lf 4630618117)) (node (lf 3020202019) (lf 1008922871206674472) (lf 3020202019) (lf 3020202019)) (node (lf 128106595147913) (lf 1117024664687607914) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803273) (lf 1044926384021225508) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1187979) (lf 819738698689347608) (lf 1187979) (lf 1187979)) (node (lf 1062944631225090188) (lf 8855446056262632734764) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302214727) (lf 107761266884616) (lf 5302214727) (lf 5302214727)) (node (lf 132507057856689) (lf 1044943978355015748) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118207768879251) (lf 8634031073187070640152) (lf 118207768879251) (lf 118207768879251)) (node (lf 30239925518358) (lf 8265105217603160948794) (lf 30239925518358) (lf 30239925518358)) (node (lf 14698569875) (lf 127553415331860) (lf 14698569875) (lf 14698569875)) (lf 3195173)) (node (node (lf 2080595991) (lf 1117004868243521564) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 1117009269242888264) (lf 13624729795) (lf 13624729795)) (node (lf 15101321435) (lf 108861718052886) (lf 15101321435) (lf 15101321435)) (lf 136349643497496))) (node (node (node (lf 1122439) (lf 136353132675083) (lf 1122439) (lf 1122439)) (node (lf 1035927981531652230) (lf 1053968763756265512) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99739700883462732043010058) (lf 792708304429285384) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 129207851638955) (lf 8781442903887011250214) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1140957193) (lf 7379472332187444281368) (lf 1140957193) (lf 1140957193)) (node (lf 1433767) (lf 8855301946572114755638) (lf 1433767) (lf 1433767)) (node (lf 1712209) (lf 9395404812) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 122059750096976) (lf 1728691) (lf 1728691))) (node (node (lf 101715094462601) (lf 864776894657396764) (lf 101715094462601) (lf 101715094462601)) (node (lf 136902151184567) (lf 8633977051981774651456) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232641372183) (lf 127554489204756) (lf 52232641372183) (lf 52232641372183)) (lf 3178821)) (node (node (lf 53330676293663) (lf 918828887084204072) (lf 53330676293663) (lf 53330676293663)) (node (lf 5704818693) (lf 1117019164847685704) (lf 5704818693) (lf 5704818693)) (node (lf 6510329888) (lf 1044923084815204378) (lf 6510329888) (lf 6510329888)) (lf 109960223064104))) (node (node (node (lf 7379382255801213173892) (lf 136353804279894) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129204361732267) (lf 7822284272944942678060) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921925) (lf 8781325793804024987656) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929839) (lf 96768432144426) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14026940553) (lf 7896044216647034552344) (lf 14026940553) (lf 14026940553)) (node (lf 91882494649641645491159056) (lf 8855392018564662329398) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 123709085556937) (lf 7231844329804901122060) (lf 123709085556937) (lf 123709085556937)) (lf 3318163)) (node (node (lf 102815008792731) (lf 8855211860285916020764) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953542815) (lf 8043744292016778559552) (lf 12953542815) (lf 12953542815)) (node (lf 50033282596890) (lf 15972810772) (lf 50033282596890) (lf 50033282596890)) (lf 3309935)) (node (node (lf 106113677893785) (lf 1008908577555300392) (lf 106113677893785) (lf 106113677893785)) (node (lf 47834058006599) (lf 8855473095452583051340) (lf 47834058006599) (lf 47834058006599)) (node (lf 7181492323) (lf 1044942876024799258) (lf 7181492323) (lf 7181492323)) (lf 136350985674796)))) (node (node (node (node (lf 1597579) (lf 136351924568071) (lf 1597579) (lf 1597579)) (node (lf 11208532131) (lf 1080973869248479272) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 1117019166055645274) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777063) (lf 7674728328156437577760) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112710479126669) (lf 6715317487938654404632) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292645) (lf 8043735273822407524396) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 1044926382142177288) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 909834889216999492) (lf 1974385) (lf 1974385))) (node (node (lf 83418980732527781374738436) (lf 8855337958876459368472) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466515) (lf 7822320309438543102010) (lf 1466515) (lf 1466515)) (node (lf 5839151123) (lf 12349177868) (lf 5839151123) (lf 5839151123)) (lf 3277077)) (node (node (lf 88521223397517) (lf 1116998271173656604) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953460897) (lf 8043699260418551283784) (lf 12953460897) (lf 12953460897)) (node (lf 15101304989) (lf 93468555034646) (lf 15101304989) (lf 15101304989)) (lf 864774700399067160))) (node (node (node (lf 9463472261) (lf 1008916276754251848) (lf 9463472261) (lf 9463472261)) (node (lf 11611185315) (lf 981902372551442472) (lf 11611185315) (lf 11611185315)) (node (lf 128107132035209) (lf 6051162634893771505672) (lf 128107132035209) (lf 128107132035209)) (node (lf 136355080093896) (lf 1044931881579446308) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1695889) (lf 918817891967893528) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 8855491092258906521644) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 7674755336560062316552) (lf 7449731143) (lf 7449731143)) (node (lf 1085498367919587504) (lf 114362363281476) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 6715326495144419672198) (lf 8634058094784834912280) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 64874877337622) (lf 8634085135074296856634) (lf 64874877337622) (lf 64874877337622)) (node (lf 5704925252) (lf 10334978068) (lf 5704925252) (lf 5704925252)) (lf 3309863)) (node (node (lf 10805829783) (lf 8855419025868775440412) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 8855401035659521736776) (lf 15235375299) (lf 15235375299)) (node (lf 15101321375) (lf 111060741341206) (lf 15101321375) (lf 15101321375)) (lf 900805692213133319))) (node (node (node (lf 1122313) (lf 1008922874092453972) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 136355146186792) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410282221763) (lf 9126969352) (lf 120410282221763) (lf 120410282221763)) (node (lf 1062978719843958954) (lf 127555698212902) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 2214731785) (lf 1116987275788779544) (lf 2214731785) (lf 2214731785)) (node (lf 62125695688745) (lf 7896107283534492270646) (lf 62125695688745) (lf 62125695688745)) (node (lf 44535388905489) (lf 6272568601973985820684) (lf 44535388905489) (lf 44535388905489)) (lf 7986667575)) (node (node (lf 101165808427158) (lf 1008892084880736284) (lf 101165808427158) (lf 101165808427158)) (node (lf 16711622809) (lf 8043699256020504772672) (lf 16711622809) (lf 16711622809)) (node (lf 118211661586583) (lf 127555160375316) (lf 118211661586583) (lf 118211661586583)) (lf 3342663)) (node (node (lf 35736342700049) (lf 1035922479140667432) (lf 35736342700049) (lf 35736342700049)) (node (lf 117111747289283) (lf 7896161338824648720460) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025212065) (lf 7453232287984164061210) (lf 123710025212065) (lf 123710025212065)) (lf 117656804573224))) (node (node (node (lf 1138699) (lf 1035951066443415563) (lf 1138699) (lf 1138699)) (node (lf 129204361715875) (lf 8633941012189639344172) (lf 129204361715875) (lf 129204361715875)) (node (lf 43985633099844) (lf 6272613635771236352008) (lf 43985633099844) (lf 43985633099844)) (node (lf 13503521126143398363182) (lf 107763548586026) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7674638256168252833928) (lf 8633913979596758794264) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106114751766673) (lf 8634058111277509328950) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556881) (lf 90169349013516) (lf 123709085556881) (lf 123709085556881)) (lf 3211529)) (node (node (lf 120409073885339) (lf 8264961085922410414108) (lf 120409073885339) (lf 120409073885339)) (node (lf 1581215) (lf 8265123235300205346880) (lf 1581215) (lf 1581215)) (node (lf 121510733373595) (lf 6125039690877872898070) (lf 121510733373595) (lf 121510733373595)) (lf 3219847)) (node (node (lf 123708011454621) (lf 918839882200645672) (lf 123708011454621) (lf 123708011454621)) (node (lf 98530627489893313900199942) (lf 8634040113371674230868) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772442819) (lf 7305649331493499338784) (lf 15772442819) (lf 15772442819)) (lf 963870384875814966))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1053942377691824182) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7084274890716363292816) (lf 1035933474257109032) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 127007083520195) (lf 1117015867118059604) (lf 127007083520195) (lf 127007083520195)) (node (lf 6577225764) (lf 91270202834976) (lf 6577225764) (lf 6577225764))) (node (node (lf 1155211) (lf 1080990361923141643) (lf 1155211) (lf 1155211)) (node (lf 8633913991695816810634) (lf 8043681230626878980140) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 130306155323595) (lf 87970057289736) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507192090799) (lf 12349472816) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3422773267) (lf 7822284261949826400280) (lf 3422773267) (lf 3422773267)) (node (lf 1080969475564880044) (lf 1117015865104793654) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 132506252353681) (lf 1044926382410612748) (lf 132506252353681) (lf 132506252353681)) (lf 3260685)) (node (node (lf 8043618172539944263818) (lf 8264979100320919928860) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1499295) (lf 8634085138372831739968) (lf 1499295) (lf 1499295)) (node (lf 999920078253867210) (lf 6125057705276382412822) (lf 999920078253867210) (lf 999920078253867210)) (lf 126452897726475))) (node (node (node (lf 1089541) (lf 1035933476472012864) (lf 1089541) (lf 1089541)) (node (lf 12013854883) (lf 1008918473160097832) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 8855473106447699329120) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071984270166999206) (lf 1044943975939096608) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 112711552966797) (lf 7822122132363240767512) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390243469) (lf 1117009267363840044) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 8191147077034557440008) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7583957040) (lf 127556637884486) (lf 7583957040) (lf 7583957040))) (node (node (lf 47832447000599) (lf 8486421091800106762264) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416606373) (lf 8633977048683239768122) (lf 12416606373) (lf 12416606373)) (node (lf 14698586323) (lf 108861046964236) (lf 14698586323) (lf 14698586323)) (lf 3326231)) (node (node (lf 120957017759898) (lf 8265042150715703230492) (lf 120957017759898) (lf 120957017759898)) (node (lf 5033730115) (lf 1117004871196311624) (lf 5033730115) (lf 5033730115)) (node (lf 1826911) (lf 1044931880639922198) (lf 1826911) (lf 1826911)) (lf 981868290710913048))) (node (node (node (lf 13221798021) (lf 136352864755784) (lf 13221798021) (lf 13221798021)) (node (lf 56628540137507) (lf 1053962166686400552) (lf 56628540137507) (lf 56628540137507)) (node (lf 1044949476249747592) (lf 7453115184498247565320) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 60480320979018) (lf 7674737337554715590692) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1433735) (lf 1035911484024356888) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 8633913996089433210934) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 122054918258696) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 1044957172494745668) (lf 974899) (lf 974899))) (node (node (lf 1253401) (lf 1117015863091527704) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 1117024661466382394) (lf 101717107859607) (lf 101717107859607)) (node (lf 120960574963908) (lf 10737680404) (lf 120960574963908) (lf 120960574963908)) (lf 3309867)) (node (node (lf 14966579355) (lf 1117015863359963164) (lf 14966579355) (lf 14966579355)) (node (lf 5167947843) (lf 8855419050058031251528) (lf 5167947843) (lf 5167947843)) (node (lf 14967070879) (lf 1044957169407737878) (lf 14967070879) (lf 14967070879)) (lf 1035913683047514123))) (node (node (node (lf 79791760533807327459983364) (lf 136353670062164) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 32438747504683) (lf 1116992774689177644) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314768067) (lf 6272568599774962565128) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175177933) (lf 7674755353052736733222) (lf 16175177933) (lf 16175177933))) (node (node (lf 5436219409) (lf 8633895965198249279512) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672337) (lf 8855337975369133785142) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553310987325458780586000) (lf 82472767504396) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1941725)) (node (node (lf 32437673631771) (lf 7084324429206577840156) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959767066) (lf 1117004870659440704) (lf 3959767066) (lf 3959767066)) (node (lf 122060220711062) (lf 127556502716436) (lf 122060220711062) (lf 122060220711062)) (lf 3244369)) (node (node (lf 88521357631641) (lf 918834384642424872) (lf 88521357631641) (lf 88521357631641)) (node (lf 954875284611965122) (lf 8634058123372137234508) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1013431976714698912) (lf 7453250302382673575962) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 131950724382760)))) (node (node (node (node (lf 1335429) (lf 900822184887795723) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624741008) (lf 918844280247222312) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 127007486173379) (lf 1117024663211212884) (lf 127007486173379) (lf 127007486173379)) (node (lf 531485236082262086) (lf 7305703374689027883040) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 1155085) (lf 136355146186759) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 8855337969871575646252) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 6493992579054663139336) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194287) (lf 108863462883376) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013756563) (lf 8633941001194523066392) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 8855491097756464660534) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966672) (lf 1044928581433901068) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3244303)) (node (node (lf 18143888236565) (lf 7822284264148849655836) (lf 18143888236565) (lf 18143888236565)) (node (lf 532528) (lf 8855473088855513284672) (lf 532528) (lf 532528)) (node (lf 999919527894007962) (lf 1044925283570057238) (lf 999919527894007962) (lf 999919527894007962)) (lf 83571943735320))) (node (node (node (lf 4630585349) (lf 136352327884864) (lf 4630585349) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 136353132675112) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 110514274869385) (lf 1117024664016519264) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803303) (lf 130852622024736) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7527046286980976582794) (lf 8855139800492854706200) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 792728653582860428) (lf 1117012565898772524) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465223) (lf 127555697967112) (lf 5436465223) (lf 5436465223)) (node (lf 132507192074417) (lf 127557308973136) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 84023517438318590189256710) (lf 8043735262827291246616) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1458340) (lf 1117004870256787514) (lf 1458340) (lf 1458340)) (node (lf 14430134467) (lf 747680004065902612) (lf 14430134467) (lf 14430134467)) (lf 3211553)) (node (node (lf 2214846491) (lf 1117002669220233244) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 8486457146985404858440) (lf 13624713411) (lf 13624713411)) (node (lf 105784551419033653416149022) (lf 7453367393773962166294) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 1035911486507892760))) (node (node (node (lf 188423) (lf 1035940071326973963) (lf 188423) (lf 188423)) (node (lf 819750800901554310) (lf 1053965465221333032) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50032947060803) (lf 693629111150739464) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407546245291) (lf 7305703377987562766374) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1695919) (lf 6715389545532692463640) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 7527136373262611120182) (lf 11745452199) (lf 11745452199)) (node (lf 16040714439) (lf 891789696731086860) (lf 16040714439) (lf 16040714439)) (node (lf 64877763379250) (lf 15570878534) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 18143619751945) (lf 1117021360649748504) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526455) (lf 8043681241621995257920) (lf 12953526455) (lf 12953526455)) (node (lf 14765695172) (lf 11006148628) (lf 14765695172) (lf 14765695172)) (lf 3244337)) (node (node (lf 1318945) (lf 819749693805658152) (lf 1318945) (lf 1318945)) (node (lf 5704851525) (lf 8855446071655795523656) (lf 5704851525) (lf 5704851525)) (node (lf 1843297) (lf 7305631313796454940698) (lf 1843297) (lf 1843297)) (lf 94567328481320))) (node (node (node (lf 110511187370117) (lf 1080981567373705302) (lf 110511187370117) (lf 110511187370117)) (node (lf 90067113590792198824411146) (lf 1116994973712465964) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058123378647646346) (lf 7453160220494521352200) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1957999) (lf 15570616358) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 7379535382582227583000) (lf 14026940557) (lf 14026940557)) (node (lf 91880723694654925561987088) (lf 1117004869988352054) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709085573321) (lf 7453178237092054122508) (lf 123709085573321) (lf 123709085573321)) (lf 3162371)) (node (node (lf 50031738740763) (lf 8264916049926136627228) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550758555) (lf 8634031095177303195712) (lf 12550758555) (lf 12550758555)) (node (lf 51683154083914) (lf 13959299092) (lf 51683154083914) (lf 51683154083914)) (lf 3342687)) (node (node (lf 123705863954585) (lf 136351656099880) (lf 123705863954585) (lf 123705863954585)) (node (lf 954875284410613892) (lf 8855446073854818779212) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 843875) (lf 127555698114586) (lf 843875) (lf 843875)) (lf 954857688062918700)))) (node (node (node (node (lf 1597575) (lf 1008908580441292858) (lf 1597575) (lf 1597575)) (node (lf 2885984291) (lf 1008916274136809512) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 1117021364810498134) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608643271) (lf 909828290536620064) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 81000834017446539126980612) (lf 136355549110384) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26391299309604) (lf 8633995055385167888428) (lf 26391299309604) (lf 26391299309604)) (node (lf 114912724033677) (lf 7231871349203642138632) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911055) (lf 114361021104176) (lf 16040911055) (lf 16040911055))) (node (node (lf 46731190542357) (lf 7822320290746845429784) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499315) (lf 8265006138411358617658) (lf 1499315) (lf 1499315)) (node (lf 5839167571) (lf 882806691430170636) (lf 5839167571) (lf 5839167571)) (lf 3178773)) (node (node (lf 17594132414484) (lf 8486367050803601473564) (lf 17594132414484) (lf 17594132414484)) (node (lf 4362469408) (lf 1117024661869035584) (lf 4362469408) (lf 4362469408)) (node (lf 14832853149) (lf 91269531746326) (lf 14832853149) (lf 14832853149)) (lf 837753097467133959))) (node (node (node (lf 2483200005) (lf 954873077803057159) (lf 2483200005) (lf 2483200005)) (node (lf 3020234789) (lf 1053958868151468072) (lf 3020234789) (lf 3020234789)) (node (lf 128107132035269) (lf 630578715964833800) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117024664621465800) (lf 93469494558756) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1187975) (lf 837753097467265048) (lf 1187975) (lf 1187975)) (node (lf 1062946280693858444) (lf 1117015864433705004) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989323) (lf 1044942874816839688) (lf 6375989323) (lf 6375989323)) (node (lf 132507057660081) (lf 7674755369545411149892) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118208171548823) (lf 8855392002071987912728) (lf 118208171548823) (lf 118208171548823)) (node (lf 64874877435942) (lf 1117010367815008314) (lf 64874877435942) (lf 64874877435942)) (node (lf 8043744303020015894674) (lf 882790193923571732) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3162407)) (node (node (lf 6375596059) (lf 8855392004271011168284) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 8265105225299742343240) (lf 14161600707) (lf 14161600707)) (node (lf 123710025162959) (lf 8191246163922941165590) (lf 123710025162959) (lf 123710025162959)) (lf 136349643530264))) (node (node (node (lf 1237127) (lf 136353133191244) (lf 1237127) (lf 1237127)) (node (lf 26940786663461) (lf 1080990361923141672) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291179273090748661770) (lf 101164196724744) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071986469458690250) (lf 882806693175001126) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 2214731789) (lf 8264916047727113371672) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 1116998272918487094) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192783) (lf 5682272791614206427148) (lf 62128917192783) (lf 62128917192783)) (node (lf 15168323762) (lf 15570960464) (lf 15168323762) (lf 15168323762))) (node (node (lf 101715631349897) (lf 900805692213231644) (lf 101715631349897) (lf 101715631349897)) (node (lf 136901614297241) (lf 8855337980866691924032) (lf 136901614297241) (lf 136901614297241)) (node (lf 531476438915366982) (lf 792726996127137812) (lf 531476438915366982) (lf 531476438915366982)) (lf 3227973)) (node (node (lf 35736342732825) (lf 954857684640038952) (lf 35736342732825) (lf 35736342732825)) (node (lf 97926090784102505085681668) (lf 8855491107652069310536) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332622835744) (lf 90170288537626) (lf 53332622835744) (lf 53332622835744)) (lf 112155286634503))) (node (node (node (lf 900799099506311300) (lf 1035947767908483083) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102815948431523) (lf 8043645201829859950636) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921869) (lf 5903651732698609958920) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856897103) (lf 1044931881982099498) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 11879587985) (lf 8043618169236979400728) (lf 11879587985) (lf 11879587985)) (node (lf 106114751783085) (lf 1117009268034928694) (lf 106114751783085) (lf 106114751783085)) (node (lf 132505178579145) (lf 7305631306099873546252) (lf 132505178579145) (lf 132505178579145)) (lf 3326211)) (node (node (lf 120407194837147) (lf 1116987276057215004) (lf 120407194837147) (lf 120407194837147)) (node (lf 1581243) (lf 8634040102376557953088) (lf 1581243) (lf 1581243)) (node (lf 122610379350227) (lf 6272586621870053474326) (lf 122610379350227) (lf 122610379350227)) (lf 3342703)) (node (node (lf 123705863938201) (lf 1080966172666970152) (lf 123705863938201) (lf 123705863938201)) (node (lf 56630687899719) (lf 1117019165116121164) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772475619) (lf 7674737332057157451802) (lf 15772475619) (lf 15772475619)) (lf 136350985707564)))) (node (node (node (node (lf 1335443) (lf 136351925231674) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 136352864206888) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 8855491117547673960538) (lf 1646665) (lf 1646665)) (node (lf 128108608413863) (lf 107762877497376) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112711552868493) (lf 6862891440528599253016) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292621) (lf 8265096202707324796972) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 8781397851398063046664) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856716849) (lf 936856486981271620) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10182981044251920580612) (lf 1117002668951797784) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12282388643) (lf 7896107285733515526202) (lf 12282388643) (lf 12282388643)) (node (lf 6107586627) (lf 7305793435686459179020) (lf 6107586627) (lf 6107586627)) (lf 3162391)) (node (node (lf 121506840682651) (lf 7527172387765978988572) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115288670369) (lf 8265060189303468556360) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832804045) (lf 1044928582104989718) (lf 14832804045) (lf 14832804045)) (lf 900803497418096664))) (node (node (node (lf 11074084997) (lf 1008916277022687304) (lf 11074084997) (lf 11074084997)) (node (lf 11611185285) (lf 1035945568885194792) (lf 11611185285) (lf 11611185285)) (node (lf 1044949476249747652) (lf 6124949611188743929864) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1117024664621465800) (lf 882806693040783396) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1302667) (lf 954846689523728408) (lf 1302667) (lf 1302667)) (node (lf 7449485359) (lf 1117021361991925804) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 111059801817096) (lf 14027448523) (lf 14027448523)) (node (lf 1085498367919390896) (lf 1044949475913236548) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7895918115861830975622) (lf 1117012564556595224) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107957927) (lf 8855446063959214129210) (lf 101717107957927) (lf 101717107957927)) (node (lf 5704925204) (lf 101165807435796) (lf 5704925204) (lf 5704925204)) (lf 3326247)) (node (node (lf 1319071) (lf 1117012564825030684) (lf 1319071) (lf 1319071)) (node (lf 8338874188302428700867) (lf 1117010368754532424) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610245099727) (lf 114359276273686) (lf 122610245099727) (lf 122610245099727)) (lf 900805696441352220))) (node (node (node (lf 22541666230281) (lf 1035944469373550603) (lf 22541666230281) (lf 22541666230281)) (node (lf 26391030841380) (lf 136355548889128) (lf 26391030841380) (lf 26391030841380)) (node (lf 129206375243971) (lf 127552475791368) (lf 129206375243971) (lf 129206375243971)) (node (lf 1071985919098699946) (lf 107763280150566) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3288473609) (lf 6863008534118911098904) (lf 3288473609) (lf 3288473609)) (node (lf 35737416605737) (lf 8043681236124437119030) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192781) (lf 6493929530858903093260) (lf 62128917192781) (lf 62128917192781)) (lf 2040040)) (node (node (lf 101165338640520) (lf 1035913683047612444) (lf 101165338640520) (lf 101165338640520)) (node (lf 1116998273120780440) (lf 8265060184905422045248) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 122609976533143) (lf 1507348) (lf 122609976533143) (lf 122609976533143)) (lf 3195211)) (node (node (lf 53330676293657) (lf 1053936877918584872) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111747322053) (lf 8486457149184428113996) (lf 117111747322053) (lf 117111747322053)) (node (lf 123710025113761) (lf 91269800181786) (lf 123710025113761) (lf 123710025113761)) (lf 123154362794024))) (node (node (node (lf 106507) (lf 136354475335776) (lf 106507) (lf 106507)) (node (lf 129205167055019) (lf 1116998272247398444) (lf 129205167055019) (lf 129205167055019)) (node (lf 43985633099788) (lf 6493974564656153624584) (lf 43985633099788) (lf 43985633099788)) (node (lf 13503516619794991923246) (lf 7674737340853250474026) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1204243) (lf 8855274908481676066840) (lf 1204243) (lf 1204243)) (node (lf 132504104607917) (lf 8855419040162426601526) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178579089) (lf 1044925282898968588) (lf 132505178579089) (lf 132505178579089)) (lf 3227913)) (node (node (lf 102815008776339) (lf 8633895967397272535068) (lf 102815008776339) (lf 102815008776339)) (node (lf 1532087) (lf 8634058116775067467840) (lf 1532087) (lf 1532087)) (node (lf 122610245066955) (lf 828750302432985110) (lf 122610245066955) (lf 122610245066955)) (lf 83571943604235)) (node (node (lf 106113677861009) (lf 954868679756480552) (lf 106113677861009) (lf 106113677861009)) (node (lf 98531217785703672605851654) (lf 1117010369559838804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772442787) (lf 90170691190816) (lf 15772442787) (lf 15772442787)) (lf 1008906381149601846))))) (node (node (node (node (node (lf 1106053) (lf 136351656763446) (lf 1106053) (lf 1106053)) (node (lf 8264866511433774596240) (lf 1053947873035026472) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 118211393167559) (lf 8634112170965712289876) (lf 118211393167559) (lf 118211393167559)) (node (lf 557092) (lf 1044926383752790048) (lf 557092) (lf 557092))) (node (node (lf 1269899) (lf 136354877988966) (lf 1269899) (lf 1269899)) (node (lf 8633913990596238000266) (lf 8265042159511796252716) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724082829) (lf 1044923083607244808) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194343) (lf 127555698294832) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403111059) (lf 7896071238244798824472) (lf 10403111059) (lf 10403111059)) (node (lf 1080961229026328720) (lf 8634112154473037873206) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8855446076609906966728) (lf 828755799320117260) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3293453)) (node (node (lf 8043618171440365453450) (lf 1116994972638724124) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 864793395251757214) (lf 8855446067257749012544) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 999920078253867162) (lf 6272631657866327261206) (lf 999920078253867162) (lf 999920078253867162)) (lf 702645113813434392))) (node (node (node (lf 872488965) (lf 1035933474257109003) (lf 872488965) (lf 872488965)) (node (lf 15235080355) (lf 1035940071326973992) (lf 15235080355) (lf 15235080355)) (node (lf 43985364615176) (lf 1117019166458298464) (lf 43985364615176) (lf 43985364615176)) (node (lf 1044962122311188646) (lf 114359947362336) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 6346382602072256233604) (lf 7895909108658213191704) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 1117010366875484204) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 1044931879700398088) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192107241) (lf 936859785516154954) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47832446984211) (lf 8633995044390051610648) (lf 47832446984211) (lf 47832446984211)) (node (lf 12349489316) (lf 8855337977568157040698) (lf 12349489316) (lf 12349489316)) (node (lf 14295916739) (lf 1044943974596919308) (lf 14295916739) (lf 14295916739)) (lf 3162395)) (node (node (lf 990879889489084556) (lf 8486403079600620503068) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5570601027) (lf 7896161336625625464904) (lf 5570601027) (lf 5570601027)) (node (lf 53332690034775) (lf 12349259798) (lf 53332690034775) (lf 53332690034775)) (lf 1008889888475185176))) (node (node (node (lf 882795696314450053) (lf 954875280248963148) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 88858040197222780681601030) (lf 1080983764853276712) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1044949476249731208) (lf 7674476113383164837896) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 60480320978986) (lf 114360215797796) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1695879) (lf 1053925882802274328) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 8855274924974350483510) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 15570370568) (lf 14966972619) (lf 14966972619)) (node (lf 811091) (lf 114362497499206) (lf 811091) (lf 811091))) (node (node (lf 18143619768341) (lf 8855473066865280729112) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282388647) (lf 7527172407557188288576) (lf 12282388647) (lf 12282388647)) (node (lf 14765695186) (lf 127554086502420) (lf 14765695186) (lf 14765695186)) (lf 3326251)) (node (node (lf 1302679) (lf 1117019161894895644) (lf 1302679) (lf 1302679)) (node (lf 5704818755) (lf 1117012567777820744) (lf 5704818755) (lf 5704818755)) (node (lf 14967038159) (lf 6125039693076896153626) (lf 14967038159) (lf 14967038159)) (lf 136349911932956))) (node (node (node (lf 79791760605864921497911300) (lf 981902375571374166) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 32438613270563) (lf 7379535393577343860780) (lf 32438613270563) (lf 32438613270563)) (node (lf 8043708269824413548682) (lf 6493929528659879837704) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175177901) (lf 114360350015526) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731940489) (lf 8855256894083166552088) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446953) (lf 1117002670965063734) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912858317001) (lf 828747003226963980) (lf 114912858317001) (lf 114912858317001)) (lf 1933532)) (node (node (lf 32437539397651) (lf 7379472334386467536924) (lf 32437539397651) (lf 32437539397651)) (node (lf 32438948806682) (lf 7896161332227578953792) (lf 32438948806682) (lf 32438948806682)) (node (lf 999917328870719638) (lf 13288128532) (lf 999917328870719638) (lf 999917328870719638)) (lf 3195219)) (node (node (lf 106113677910173) (lf 1008906378532012072) (lf 106113677910173) (lf 106113677910173)) (node (lf 7822338331541218279556) (lf 1117012568046256204) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123709957996704) (lf 1044931880908357658) (lf 123709957996704) (lf 123709957996704)) (lf 16644104232)))) (node (node (node (node (lf 1597573) (lf 900822189384204346) (lf 1597573) (lf 1597573)) (node (lf 8265006124671490523280) (lf 954873077803057192) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 127008023044291) (lf 1117012568717344854) (lf 127008023044291) (lf 127008023044291)) (node (lf 531485236082262054) (lf 96767761055776) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 42334217805837) (lf 136355146186763) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131661) (lf 1117002670293975084) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871693) (lf 90169080578056) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943847) (lf 1044943977012838448) (lf 16040943847) (lf 16040943847))) (node (node (lf 14161240211) (lf 8855301930079440338968) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 1117021362663014454) (lf 3959873587) (lf 3959873587)) (node (lf 8855446076609906933904) (lf 7305703363693911605260) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3260687)) (node (node (lf 18143888236557) (lf 7896071240443822080028) (lf 18143888236557) (lf 18143888236557)) (node (lf 532512) (lf 1117019164310814784) (lf 532512) (lf 532512)) (node (lf 15101305051) (lf 6272640665065582018582) (lf 15101305051) (lf 15101305051)) (lf 83572212170776))) (node (node (node (lf 1409392645) (lf 918844284206678088) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 963886874261880872) (lf 1351717) (lf 1351717)) (node (lf 128107132035271) (lf 1117021365884239974) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404873) (lf 7453232293481722200100) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7527046286980775231620) (lf 1116978479695626264) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062946280693907620) (lf 8486511174787770613804) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6376005711) (lf 7453367386077380771848) (lf 6376005711) (lf 6376005711)) (node (lf 132507191877809) (lf 1900728) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84023517546408279781031942) (lf 8265096191712208519192) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1507492) (lf 8265096210403906191418) (lf 1507492) (lf 1507492)) (node (lf 14430134419) (lf 101165136265236) (lf 14430134419) (lf 14430134419)) (lf 3244321)) (node (node (lf 2214846487) (lf 8633995046589074866204) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 8634031099575349706824) (lf 14161584323) (lf 14161584323)) (node (lf 12913148743045081579550) (lf 7674728322658879438870) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 1053925884748972056))) (node (node (node (lf 319495) (lf 136353132675079) (lf 319495) (lf 319495)) (node (lf 1035923583015338118) (lf 1080987063388209192) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979623499) (lf 720650709317615624) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962059) (lf 96768163708966) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7600842271574581133446) (lf 6862963498122637312024) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1433771) (lf 8265006136212335362102) (lf 1433771) (lf 1433771)) (node (lf 16040845519) (lf 909804095509004300) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 1044949476315889738) (lf 1859795) (lf 1859795))) (node (node (lf 17593863946260) (lf 1117024659184680984) (lf 17593863946260) (lf 17593863946260)) (node (lf 12416639129) (lf 8265042170506912530496) (lf 12416639129) (lf 12416639129)) (node (lf 1761367) (lf 882796790993436692) (lf 1761367) (lf 1761367)) (lf 3309873)) (node (node (lf 35736342749209) (lf 837764092583575592) (lf 35736342749209) (lf 35736342749209)) (node (lf 5704884293) (lf 1117015866312753224) (lf 5704884293) (lf 5704884293)) (node (lf 53332689952801) (lf 7674566195271317061658) (lf 53332689952801) (lf 53332689952801)) (lf 100064618266664))) (node (node (node (lf 110511187435657) (lf 136353803845639) (lf 110511187435657) (lf 110511187435657)) (node (lf 90068884478223274941366282) (lf 7379562415175108132908) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478159274122) (lf 82472499068936) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856929895) (lf 828759099868315690) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10805715081) (lf 7527109335172172431384) (lf 10805715081) (lf 10805715081)) (node (lf 91882494582086001678942224) (lf 8265096208204882935862) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132505178595529) (lf 7674539165976971395084) (lf 132505178595529) (lf 132505178595529)) (lf 3195139)) (node (node (lf 50031738707987) (lf 8486276978811053899804) (lf 50031738707987) (lf 50031738707987)) (node (lf 102816283967642) (lf 8855392024062220468288) (lf 102816283967642) (lf 102816283967642)) (node (lf 51683154083866) (lf 14898937876) (lf 51683154083866) (lf 51683154083866)) (lf 3211631)) (node (node (lf 123708011454623) (lf 864793387331960872) (lf 123708011454623) (lf 123708011454623)) (node (lf 954875284611965060) (lf 1117015866581188684) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 876643) (lf 7305793443383040573466) (lf 876643) (lf 876643)) (lf 963864887317676076)))) (node (node (node (node (lf 1204363) (lf 1035930175722176523) (lf 1204363) (lf 1204363)) (node (lf 3422855203) (lf 1035937872303685672) (lf 3422855203) (lf 3422855203)) (node (lf 8486466154191170060422) (lf 1117024663345430614) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608643239) (lf 12349341728) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 95117487743109) (lf 702645107438092312) (lf 95117487743109) (lf 95117487743109)) (node (lf 26391299309580) (lf 8855355984270085161004) (lf 26391299309580) (lf 26391299309580)) (node (lf 121510062301325) (lf 7453232278088559411208) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911023) (lf 122057602613296) (lf 16040911023) (lf 16040911023))) (node (node (lf 46730922074117) (lf 8265042148516679974936) (lf 46730922074117) (lf 46730922074117)) (node (lf 1532083) (lf 1116998273186922554) (lf 1532083) (lf 1532083)) (node (lf 6107603027) (lf 909828289194442764) (lf 6107603027) (lf 6107603027)) (lf 3195157)) (node (node (lf 17594132414476) (lf 8633941003393546321948) (lf 17594132414476) (lf 17594132414476)) (node (lf 12953526449) (lf 7822338331533634011208) (lf 12953526449) (lf 12953526449)) (node (lf 15101305045) (lf 1044926383081701398) (lf 15101305045) (lf 15101305045)) (lf 837753097467133963))) (node (node (node (lf 4630683653) (lf 954873077803057163) (lf 4630683653) (lf 4630683653)) (node (lf 2751766533) (lf 1080980466318344232) (lf 2751766533) (lf 2751766533)) (node (lf 114912455598217) (lf 5682227753418909384712) (lf 114912455598217) (lf 114912455598217)) (node (lf 136355549880550) (lf 1044928583044513828) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1302673) (lf 864774695634141208) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 8855473077860397006892) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 108860778528776) (lf 7449731147) (lf 7449731147)) (node (lf 132506789224625) (lf 111063828348996) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 118208171532435) (lf 1117009266021662744) (lf 118208171532435) (lf 118208171532435)) (node (lf 64874877435926) (lf 1117012566838296634) (lf 64874877435926) (lf 64874877435926)) (node (lf 1744981) (lf 891797393312530452) (lf 1744981) (lf 1744981)) (lf 3211559)) (node (node (lf 6375596055) (lf 1117009266290098204) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 8486466154184659615816) (lf 15235342531) (lf 15235342531)) (node (lf 15101321431) (lf 1044943975268007958) (lf 15101321431) (lf 15101321431)) (lf 85770966990876))) (node (node (node (lf 1368199) (lf 963886877550231636) (lf 1368199) (lf 1368199)) (node (lf 22542605918217) (lf 136354877718568) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416455883) (lf 882780298318872584) (lf 120410416455883) (lf 120410416455883)) (node (lf 1071986469458690218) (lf 909828290939273254) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 3288473613) (lf 8486276976612030644248) (lf 3288473613) (lf 3288473613)) (node (lf 1958063) (lf 7527172402059630149686) (lf 1958063) (lf 1958063)) (node (lf 53331750395977) (lf 6051207673089068548108) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798679) (lf 15571075166) (lf 7986798679) (lf 7986798679))) (node (node (lf 828750302635278472) (lf 918820090991149084) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953526425) (lf 1117002671636152384) (lf 12953526425) (lf 12953526425)) (node (lf 531476438915366934) (lf 11408850964) (lf 531476438915366934) (lf 531476438915366934)) (lf 3211591)) (node (node (lf 53328528777241) (lf 963864884028997672) (lf 53328528777241) (lf 53328528777241)) (node (lf 112713432342723) (lf 1117021363870974024) (lf 112713432342723) (lf 112713432342723)) (node (lf 6510215200) (lf 6494001596149522546714) (lf 6510215200) (lf 6510215200)) (lf 112159246352424))) (node (node (node (lf 900803497552822404) (lf 136354072715354) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 129204227498147) (lf 8265006130714777223212) (lf 129204227498147) (lf 129204227498147)) (node (lf 42336231399437) (lf 6493947543058389352456) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076833839) (lf 909828291207708714) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14027071633) (lf 8264979098121896673304) (lf 14027071633) (lf 14027071633)) (node (lf 132503030849709) (lf 8634040096878999814198) (lf 132503030849709) (lf 132503030849709)) (node (lf 114912724066449) (lf 7674566187574735667212) (lf 114912724066449) (lf 114912724066449)) (lf 3350935)) (node (node (lf 102814874558611) (lf 7084369465202851627036) (lf 102814874558611) (lf 102814874558611)) (node (lf 1581239) (lf 8855401031261475225664) (lf 1581239) (lf 1581239)) (node (lf 122610379350219) (lf 7305604289999667413014) (lf 122610379350219) (lf 122610379350219)) (lf 3252619)) (node (node (lf 106113677893777) (lf 136351924568104) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630687883331) (lf 1117021364139409484) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504007363) (lf 1044949473094664218) (lf 15504007363) (lf 15504007363)) (lf 864791193073483830)))) (node (node (node (node (lf 1597587) (lf 900825487650652224) (lf 1597587) (lf 1597587)) (node (lf 12013838499) (lf 954875276826345512) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 1117021365078933594) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526599) (lf 1044942876427452448) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 95118293049477) (lf 7084252369413516525592) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119232770189) (lf 8486457131592242069548) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 6494019600652427411464) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584202832) (lf 13154844740) (lf 7584202832) (lf 7584202832))) (node (node (lf 30238247673875) (lf 7822338305145354944536) (lf 30238247673875) (lf 30238247673875)) (node (lf 12282388627) (lf 8043681238323460374586) (lf 12282388627) (lf 12282388627)) (node (lf 6107586579) (lf 107761535320076) (lf 6107586579) (lf 6107586579)) (lf 3211543)) (node (node (lf 121506572230797) (lf 7822320292945868685340) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115221553312) (lf 8486421118188385828936) (lf 106115221553312) (lf 106115221553312)) (node (lf 14832803997) (lf 7305703369191469744150) (lf 14832803997) (lf 14832803997)) (lf 918817895927611416))) (node (node (node (lf 13221568645) (lf 1080973870792310856) (lf 13221568645) (lf 13221568645)) (node (lf 94569074278532) (lf 1053959967663112232) (lf 94569074278532) (lf 94569074278532)) (node (lf 936859236700815496) (lf 6272523563778688778248) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136355549880520) (lf 12349374500) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 1433739) (lf 963853888912687128) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 1117024660526858284) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 114358336749576) (lf 14027448519) (lf 14027448519)) (node (lf 1085498367650955440) (lf 122058944790596) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7896026202252887867526) (lf 8486511163792654336024) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107957911) (lf 1117015865373229114) (lf 101717107957911) (lf 101717107957911)) (node (lf 46734747664404) (lf 882793492458504212) (lf 46734747664404) (lf 46734747664404)) (lf 3162411)) (node (node (lf 14966595743) (lf 8486511165991677591580) (lf 14966595743) (lf 14966595743)) (node (lf 1613893) (lf 8265123239698251857992) (lf 1613893) (lf 1613893)) (node (lf 14967070935) (lf 122055857782806) (lf 14967070935) (lf 14967070935)) (lf 900805692213133323))) (node (node (node (lf 40133852274697) (lf 1053958870097805396) (lf 40133852274697) (lf 40133852274697)) (node (lf 22542538801160) (lf 7379517379178834346028) (lf 22542538801160) (lf 22542538801160)) (node (lf 129207314784459) (lf 1071931485487005704) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175177963) (lf 1044942876830105638) (lf 16175177963) (lf 16175177963))) (node (node (lf 5435957257) (lf 7084369463003828371480) (lf 5435957257) (lf 5435957257)) (node (lf 26941055115281) (lf 8265042165009354391606) (lf 26941055115281) (lf 26941055115281)) (node (lf 62128917192777) (lf 7231799293808627335180) (lf 62128917192777) (lf 62128917192777)) (lf 16712007864)) (node (node (lf 828750302635278472) (lf 1080949679992406044) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1531963) (lf 8486421113790339317824) (lf 1531963) (lf 1531963)) (node (lf 122060220809414) (lf 909834881834975252) (lf 122060220809414) (lf 122060220809414)) (lf 3244363)) (node (node (lf 53330676293649) (lf 136350984929320) (lf 53330676293649) (lf 53330676293649)) (node (lf 112713432342661) (lf 8855392030659290234956) (lf 112713432342661) (lf 112713432342661)) (node (lf 123709890896033) (lf 1044926383350136858) (lf 123709890896033) (lf 123709890896033)) (lf 126452897726504))) (node (node (node (lf 221195) (lf 136354475368544) (lf 221195) (lf 221195)) (node (lf 129205167022243) (lf 7527172396562072010796) (lf 129205167022243) (lf 129205167022243)) (node (lf 42336164282380) (lf 828750301493461000) (lf 42336164282380) (lf 42336164282380)) (node (lf 132507192090855) (lf 108863060230186) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1543675923) (lf 1116994972370288664) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833297) (lf 1117012566569861174) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353737) (lf 7231871351402665394188) (lf 132506252353737) (lf 132506252353737)) (lf 3178765)) (node (node (lf 120409073868947) (lf 8855256896282189807644) (lf 120409073868947) (lf 120409073868947)) (node (lf 1532079) (lf 8855419045659984740416) (lf 1532079) (lf 1532079)) (node (lf 122610245066907) (lf 7305631311597431685142) (lf 122610245066907) (lf 122610245066907)) (lf 85770966892555)) (node (node (lf 123705863905425) (lf 963875879145439272) (lf 123705863905425) (lf 123705863905425)) (node (lf 98531217821735768159698950) (lf 1117012568583127124) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1053968771877191842) (lf 828753601639006240) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 1053942375476805639))))))
set_option maxRecDepth 524288 in
private def p35282 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dd23b3c7510ed91cce3b587728e631dc439845218ef61482377c77b0ddd1bd63bd87328a431d9c29040058dea0012378c6f100091bbe37780048ddb1bb40024f9f81b6012c7cf5013809606b406e814d04b200a40c68f9ea0230b3c34083750511403e073803b00e13f1e02b8fc69e8b02247a2475381121d4a77ec0591df93c4e07b8f1288cf022c23340af810a02ba055c0850155093602b824c88d3022c234446d811611b2128c05704a1093e02b824e84a7015c129428981120a22140c08905010a0e0448282850b02241424ef581123bd2143c089050d105602c84148277015409d414180aa05020a1c055028501ce029807280f3014c03c40a9810a02a2053c085014d02b604280ac827f015409f413d80aa04f203ac05300e93ba60438ee88307021c0c14181810e06020c3c087030d105e02c84168833016420c441380b2104a790c3b31e413c3e01e8f0ea01b0b5c7dd500b8db21b32804c0550376054409d4f9f9f3e018a3a0c5fb00451c5e06e87170e81401e06e8740a00b19a4157441b80b2106a801c66305613e2e07b850a8ec31d443b04f39807a3ce2393c7790e4d1cee15d80d71f160a3c39d500181fe051c0954fff803e0fb27fec21b047d04d609a85629ff7102c2b14f01807e3c027fcc053007a01d2387c4cb0c5502c638780b09fef00f478b4ff58a323bda7f9c5150d993fc607c8fef8982033a7d6cfad01291c6e08c87710e353fb607681aa8ebb1d5c3bd875c88d7022c2354feb85fe033a391c0b10e4604b2237c08b08dd3fa605d83089fcf009c04a4fe58dfa1d0a1fec4ab00960ea421183fc8e271c4c058412f8aa604ba384c70901613e3e7c782488e931d241794fcb843a0ad239dc0911f961cea7f1c6b706113f8602582570056018a7efc6fd0e993e1606480c31f093f7614583029f3700140588f9b0ddd1d163b587448eab1ddc3aa4fdb8d5a3c2a3adc7510eb53f6635683089f5b3eb4058470b8e1602c23b1c0b109ca1d8c3844fd78052012c06d818d00ca1c5e38b81189f3f3e7c0f04f9d84363e727eac04b01a602440328fd38dfa1c0a7e8c5190b4e15ba7e2c0571f8909b6040826c9f9f0b741ca4fcd8e8a3f2e3b587069f6f021407582a51f6d3f26117832c9f8f0b1c126476f8ede19f27e2c2c71f093f0e217850a9f830b9c1c647118e2202c27dfc01d00163ef611f832c8e2f1c5c3bd86fa9f77130c0674fa981ce3ea27dcc055038e0d0c09d473f8ef21cfa39cc7770e713e7e39786fd8eee1bf23a0c04f04b23ee2097c04d01621c8c09742ef8e823e7c1774fb98052018a380c77b0e013ede02080a69f4f020402782191f4e09bc39bc7371f6b1dec3a04fb3809e3e9a7d8c1ad031e3ebe05880931f5b1c243bc86fe9f57035c14982ee9f53021401d80a68def1d6c05886f70e251c3638680b08eb302c41fe870d0eee1d627d3c21904910bc617880b09f4b02447d1c2ed1f431c047cfc77b0e951d3e25e80ce8de71bcc05847218eee1c82391c7210eee1c32379c70f0e4604aa178c71105e21bcc3a7471d8ef21c727c4c0b11f121be27cec2d300ae0d04126472b8ee21caa39ac7790e6901c602980709f371dec3854185810e06127ccc0b706053e5e38e87790df13e560f08f9382321cb47c8c77b0e2d3e360448f8c9f1f1cec05886f30e213e3616782848313021c0c44f8b8432091a0c4c10703113e263bc87089f0f015c1698f858436093203bc05300ed10de01f84369f0703c41834f81810e06227bfc3dd0b3a1512113c225044e1b527a1c5a11e853df609282431b293dee31886dc9ef3075c2e94f77813612a27bac2d907193dce18a83289ee30d443704f6f9e46008a7b6c21d008208fa7b5c5230a8d3da618b8f6786b60ca27b2c6330d713d8e2918f618b3e151a7afc35706513d7618b83289eb7164c3734337824a0cda7acc4fd0d793d5e07b839e9eab01846374f538c5a1b727a8c0f506053d3e31986dc9e9b3d2436a4f4b86020be40674f49803a007c2ff4f478b42026c0fc81a69e8b08ac16882829e8707dc04d81a69e831b6c09285568ea70b3c14045118a2e147c1ea80050ea61de4376449f8cc2164c22f849e8a0f141c05d85109e7f145429d421f843e08741b74f3d86de3cee044821d059e0a0a79cc05301e201c279bc599037a081a784c3b31e113cd604584c5076611ba3a4c7350ef21d22799c0b70176158c2e54f31899607242ae85ca9e5f02ec06582069e5b158c78c47238ee21c8a795c4151e53185436a4f27862e0c9a792c0c1018e008a791c21f04421b52790c059098a104a78fc4cf019d3c762cc84a49e371b3c2b04f19837e172a78bc0ef00a60554038420f816a030c1054209841e02dc1044f158cd21b9a789c5dd1e2313042874f0f80a603c403a4f0d80a610e403a4f0b81ea0e7418447638ef21d8a784c08b098a119a783c5df0dcd3c162ec86e69dff022c1d68efe9e0712fc02c84290756105221bc05301e610dc03a4f0180a603cc21b80729dff120425e84669dfb12fc21884129df719a477cc5a10dcd3bde227856c9deb088c1404ef38cd23bc62cc86e69ddf113c2b94eed89da14040674eeb86aa1b82774c10f03053b9e36786270c460b541264ee58a4e14a40114ee385c61a92770c30f06c13b7e2d38edd8a3215b212ec24304b93b6e26c84df17dd) (ReplayFast.packedGroup 6 0x44be01e8072a24b01548924f038a563c0a896c59b1ed544ae2f78604a2430114825507fa232033c043836e905f0f3c1e6882e999711d42398cca8d8b1b141ae4dc385c60e32362d121062e1b1489081bd041a08142cd86e106de021c0bb900920fd35ce8188d730292370c3218d9a9ae7355c3218d72a25319743308466a24f1d84002507f86fe16dc37585e10aca130c83f46c5837a0834102859b011216dc37585e1201a1b14892c0590ac91b160de820d223216dc2b2833b899a1baa199c3330d8a0cea7e6c28f1f99448e2128db09f9b02447e6826ca24306f41c38fb1017208320b8c1b3020605c288fc2c9070d44761648302a237145c77b511981120b3c067511785a6093288ac59503510dae086836b0b7e3e02889c49921c54446369910f8b6e1582886c10d1f01442e37786fa8e4701343914fe59fca09b2884c21904d9441e0228022a20b17dc36a510385f619a404e82b0a20307040838142a1ff132c20c43ef898a0fba87ec1c306da0b3c1c350fb86da1d4a87cc2a9061703ac0554305861602e418250f785560cb287ac5a1014a06aa879c39f20a617a2878c5ed0c0543be28a853ca1db166c2f150eb8b2e1b9a874c5970a89439e2958586a1cb197c37343ef876610521f2c3e5001e0fba871c0ed015543861ad86e0a1bf0d5c37050dd8b2214942a350db8a4a152a86cc357065d435e0bd81a8a1ab148c2a450d389fe17a2868c27906dd431e2c9845f0b093fae2ca8f0382f6161a684c5250b0921ee33686ea90eb163c373486b8b321c9a42ec2f71fd5209e346868b019e07a428285e488fb1a34067407b80f611f443d882710b907a60fc81e9019d217686386e68f0b0b8c14b407b88fa21ec413885d10ea16cc43585890dd60b5c78181c305ae11f443d878500f6020c03e80810d22033c373864d1a1203b485e85e490d711f443d85b310d5433616b86989e071a6426185e09103134c2f0486b8dd60b5c26486990c961b9a42ec47d10f6209c03f8083217e15c42b9885d0b4a144c28c886b0abe17847818544904f01fc041858f0b2e209a40bc2790cad1f1618b832c88fb11f4373807f0106205c3e2859f0b2a209e42e90bf10e9205e40b90cd104d205e4408375102d221617e86bc910301fc040836488fb11f48638884909b0874141447d88fa213433090cf110111f6041807d08f9433e0418081218911f626e847ca19b01fc03e90cb83b2065a864c4c10a0a033a863c0830102197c44090c58bde1922861c3792183132434c50bf8a2e15ca85ec08501d2033a396c5930b1507860f0872d012142ee02180a8a0c303dc83047578e021d5a38ec02f009a035485d87730e3a1bfa85dc193012142e62fa8654a16f035c23b80331f1d42d62cd81aaa1673a34858c4211d1142be16483971fc542b601d80a8a1570b2c35784c30d3142a604385b90b66033c00881828b7b16f4853c52b0b0942960e081070301428e33484a6a14315fc774509f821a0c5c0c04f0d81e200fc786509d8a56163c2d88584a13708fc18c8328a133036401984790129425e0c08185021e1612177c28d042a0bba3a0c5fd0e81425630f86d4a1271abc18450918bfe1b52847c59f0dcd423620d8440a117403c0d150898b6e178219fc33f210f0edc1da86d4a10b0ec41f341a183421b9a841c4bf0829420634586eaa0ff0164067507d862a0c9a7f1c0f91fc541ee265841aa0f310ac20a5077872e0c0a83ac5dd041941ce0e4813aa0e3198432d506f918e41b63308ef8a0d71a4437550698cbe419e3408658a0cb125c37346b58d6a1b9a831c0cd0a1141862ee820aa0bf072c1c3505d8b3a1b9a80ec6650dcd1ca60b8901d0e51416e33382b2a0b30dcc0675057854e196c82ac6d10651414e16481cb1fe141463328ef89e3f072c78f504f8bea196a7bfc5231efd413634180cea01b071c02a900c8e5b1c04396504b87620faa824c3490da93c7e16b8f1ea02b03840c9802f2029411e2ce8546a02b0a3c80a5045897e104a821c4bf0a11410635886e6a07f0aac373503d87560f9a81dc02107d140e6791823ea06f0c3c1b14f939f26078a81ac3ab083540ce18b836ea06335ac0a48dbaa05f1bf403347058e0a04ea816c03d00e140ae1c3902985ae1baa7eac3431fa9409e25f841aa04b13fc3605023899a033a177c2b905de09ba810c3ab08560faa393c6610dcd1c1608483288257040c0d687030dfe1c1439087270e6204ac0b881e106620d7c1c48386a03f0244381901d8e3204627cfc1ad031a00a47cf501b87560fa280cc0ed092a02aa80bc3ab07d540560488fcd04dd400607b82069fcf166410543b187620ebc36a4fd780820aac24e80aa9fab3ee40a0810906de3ec61c382d71f5b16dc3754fa58576095406b803105263e927d3c0f70a113e9603e8fa48e7701f439d4f8f80fa3eb279bc04f1f1d3cae06a8fb08a231474288477b80b23caa3bcc1011fad1dde03e8fd48eeb168479b4773835e40023b8c07d1fcd1db615f8fa680cf012c03340638096018a032c04b00c905c603f8170848f013c123409580fa0252137c08104dd024603e809088ab020c22a43fb80a20fea1ffc05107fd09260278248825b0134096412b809a04aa229c08308a5024e03e80928ed7137423d46f18eee1bc238cc7770e311c263bc87088ddb1de437647518ea2)) (q (ReplayFast.packedGroup 6 0x3b4e05a820d00aa014c7698c6f190a3f660a38c5a9da7030c05a820d00aa3b4c0a5814d1a613b4e02a8e979b0205246a247cf80ae01540298c991b2a052c702478186b21b821fbc05900aa148c2b14355818e02d47a986310a1d0d4e370835900aa36fc7698869018602d41a9820d1c52052c02b8e6b018a3f643c6435380b23b2c02b8e6b00aa36fc769835310d21b84062804906aa3f643c087cf0252049c8fc86eb0dba424c31884351d2e1f7c75f82bb01ba09141fc83f7005a3e6a8fcc0591d960d4c9038f530fa60fd43ef4fd984b23b5c7f18e9699831ff443c82430fb91e4e3c691f90f2532962ce872690d3014c662435380ae39ac02a80590aca1f6c370835310d21b7437580c5016a09647ec8e9690d3015402c8565072e1f6c3fdc2591d2d0d4e36e86eb00aa01642b286e100a633048d886ab215e18c44368ca50fb621a4173824310460d4c3fd5207818e02d42878ed298d3051c6344d2fa40e052c0a68d2ea40f34f40a48d7ca40b031c05a850f0cca14228ffd1ff0486480e3ee81dd0fa1480612a8ca6a3ff1ff40ee87f69a67052c0a68d32a3fb20ec3ce81dd103d47ee02c80570d0e18a28fcc2430f5547de24886e6a127031405a90929f6b3ed464351f585360c0a8f9c5950dcd47c63d5879d07ea1e8a8f7c2590f1947b602b805506970c541a551b1818e02d48d84f3785763cda8f5c6cf0da608b2817c59503551d9610982c304911396272902f0ec947a601d80e700e51d7e0078015003600843aacee50a910f56255847308a60f543aa875ea3cf133420a4fcd8bea19727dace1104b2381a3a3c3ad08cd09be01882c1042a0a44378874304dd1cf62bf8f808e23089c126470b85723f3233cc52d05d30eec36a407581ce01d2172c0510c160b7e041864304320b7c79b82490eda1cf417287510cf10b7e16f826f0e8e3ed43a8870b05d219e216fc2e105be1c4433c51e5813242d28f1c5e1224a3bb28f0c20309f617928efc0f70bc5477607690b4a3b7132432783bb08d147660f491c8a3af015c1278019019d47560b5856e8333023c0cc51d38d0e1baa8e8c5230da9409e2219027088d473e29383e8a39b0f348e5c5ef0c0147262cd85e4a38f0d3c7b951c58a5616141f78566a3870f2c30051c1837a446229cc6c70a7218128dfc6e5034946f62f68600a3730c6c19651b78cde17cc32251a98cd202941584fff80163ffa8d3c23523270b7414c504f808602ba71ec08b0112413a404c8110dc220748cc8637101122261178602901302fc00c824d1022222440487e90486396a43bc3bf0a91207643b91a71039339e08a90ee90ef469c40891a9061e38f48db917d10ee1fd4042808719ce464c3e44ce790aa0214043808f02d6339a8dbc59d236e1c9c44851b78fea09a42ce917d10ee0214043836702d606a43e44e3da34e1fd48d4830f10ca38f48db91b9229a22428ddc6d90be61b328dcc08b0112198432d85eb0bea1b3436c8888a36f022c04385130a2e1cb443b4e3d9022469c3f4885510ca1fd400d800900320fb411f83cf046a38f28dac2350c0d46ce26c869e9b5f17b43664ce38d321baa66fcdaf19c611cc66f4daf88ea11dc6d751b18d56143a8d7c019049946b626e85d0a3571b4c19451a99012469e40886e0a34b08041cf51a389e617a2833c65f20cd46861e78600a33f1684252519d8bea1a3c32e519b8b4a1632408c35910214666042808905fa45b28cbc6e50561465604280872327167c0d45189810a021c8c45115810a021c88a518b8b1e462a399c5971ed519ee33d87118e661c42226c44b089a3e6a8c8c6e90cb9463e369832ca31b08d48b1518b8116021c2d98588a2cf05ac8b351898b3607ec0d351818b4e36fa8bec08b010e16448be43378db60cda408c0bd0166207440891890f9205ac43b91810b1e164443f886506ae1ed4103811503ae35128c0c81d102246243e4816b10ee20240458087103216242c588730b4a144c7a09180a31345ec2cf85a10b2a219442a8877230f145c8c2c3cf0a75460e28b853ca3030d5c3da517f8bde09a42278648a2fb14942c5517b810a021c0d45179889e3792408d03710111ee605e8017027645841ab80bd0f72204400b814322ae1b843e4880910ee45de187816b06c545d605f8386a2e7184c36a517189a61a7a8b7c6630dcd45b633382b0a2d709a41b35169846a43c28b3c2431bbd459615880bf01660c228abc08b010e455a833c08b0112419a8b1c5ef0c05458605f80bd070d4576787839ea2b716dc2f14ea98a1e129240cc08b010e14ac2c54813804e01947e987709023005c05e813b017e0214043838703e6068a3dcc01722b61ee4042808703464024042808703521b942d085951022204c194808b01121b4432d8819089e3aa2677c193031a33ba68dcdeb1a36063c70b515ba2b645728afc6810d794576042808722a9456e00b80bd027602fc1ab8386a2b3064467c51578a5616fc2c651559aba37ac0c88d1aa2a7010c0555151943e0f2c50746c38d861b1c2aa514f89961dea8a6c26906c108a6114822b0da9452e36a822b06dd452607c850ca28f013c10986eca0f30eac83c51458ab60ed420d514383860db40c0514181ea44fe0de80cea27b03d489dc1bf019d44e674f84251d5544de2668418a26b0b1414d9133843a0a02898c0ef2059) (q (ReplayFast.packedGroup 6 0xa467a80d30782046c38180910516031405a907682370f0402c80551afe03fc90b8029083a1c6408d85371c4a373485787079c32109471043c180b233d402a8d7f01fe00a40c58ceb0022030c0c0835f018a02d402c8397228638247ee805700b2380410c82bf01a601f420e8049002a001c13687430e8a1bc4383877108e20f041f48e18853b483c095805900ae380412c921700a601540ac878c825704ac39f920f053a1e0c0a680db00521cbc07f81af1f251cfe2e68c388e5f016402a8db2825704ac02c8ec68e43167c1f3429d8256483c3c1814d01b6030c05a805900ae0044003818b032606343908e611a4637d4053818105160d7c3978fb7053a391473e8fe104260afc7f2472f8022030c0c0835f00b2015c7308e8b0e5e401c37c873f2286442473e47218f06062c90784250e42064c02c8d25016a001c05480a70cd2030c0088f5b03051cbe02c801105760afc8a18e708e4306340c58059016a001c6758def0152126c1e1c49d0dcd06c680382bb1f1104ae09581af00aa01640d88db5035a35dc9078783029a014c20e83c31e0a17649248159247206ac3c343c380aa016420e80c7016a1424902850f1b6e3134820412ba41e1e0c0a680db0052107406380c3016a0164008872f0a12143c238922720ca3a3c2ce85a10b2612440c18ceb0efe1f0409583c30e421c0c0498d270d6e343c12c87b68e43053406d802900b2015402486fd00c6401c3908db70d6e367a390c72101fe1dcc12086f082570314061805900aa34746d58def0256024a747c47100b2410435a814d0052349c74780931fa6401a832c0c7016a107490290650a111cbe907878324961cbc92686fd00b2015c7319247029a014c20e80c7016a015480381590f0e493c2cd9228a49f031405a805921ea13e424a8307216549369078783029a015402990b5249205643c3524b8b9a483c3c1814d01b6078c924c783241e491c0c980591a49491e0c5814d00b202d400380a9092a3ac405a8007015212542cc805500a605642a683cd0f4130e62e78c388127064c049524581020864377409381aa024a3a5c015000e165c3a552438d1e18aa920c59d247f148c2a5523d8d663c2a91dc07d0576035c3895239818e02d424c9229a452142a912cef9040d488e358863ea43b0a4c04a521ba43a1b9a123c213048d359e1348ee08f07486c20e8015000e359c2cc859707ce1e0a6b3d2232436107406380b50a1212443c1c05900a6316c6b384211ac51c261478e7e800312e402481b70aa61e0c06e825905761c2439186f90002018a90dc05318b6488c20e921b084248cc6b1522380b2488c9128d66a44301649108ea308463aaa901d235240548de2108ec0a46b108c76a522f818e031405a8ec10d6e48bc2854fb3857e3eca919c6e72463031c05a849323fe142a917cf15060d48b624986e6a457224c171882a8e9716641f346f58dea1d2a914c00721c63cde33386e690db095479b47ef90da208c17187ee9977031405a8308988f32ec23b8c46a44f016402b8e62a44b108c6b6522380a6316a910c0531955487e3678562a403480464d521d8d6618fa795c07f1e55485602c8ecc9e5b48143734ecb8b3a3daa6e6c015000e0faa675cceb1b9a064467a4ceb832606346754c399e5a031c06192111d96172c20e84df187201642128eb1243a164c1a992150dcd487600a800707d13cb679692111872016402a921d029236ca90ecc39243701646b35219829634c290bc05900aa35fc0a48d40a42b19944494f2da422109461c841d00b2005400392151e5a0fac7584f2d818e016402a80530a463b2c0ac90dd1e5931362c98c4ca42b0d4c3d9521388be1952908cc39241f014c02c8cb6a41b19a405284a8987348341a98c39083a18fa906c4232407014c6634c39883e108c0298c391965313e1d48452989b030c0088ef9030530e600a8007083a0fac20e91ff018e030c76583f7186e172a33dc05700a632640248cc906aa0b0c33d4c378b221b9a61acc37189e30d40c78c4c986f30dc61c819118e930de0c9818d186d47fe00a80070cca0fa28fec6650cbe11a28fcd10b00c93f6628a853e9d2f0bf41cf47578eae024a716c3590dbd0d4e3c08fd921c20d4c26980c5018602d402c8053041a3a5c3c687d3240611143198e2906121f8c707869d0dd238b274bd20b0186438405a820d23f23f6402a86dd23fe1e748fe8e96a3ff031405a80550c6618c418491ff0f9e09646d1814b1c1d47fe05a80c50612015c3cd8793241a1ec28fccfd921c2031406180b500ae014c64c86e10dba0d641068c8523fa18cc318830919460d443c991ff23f2480a7ecd0e106a61b841ac8351018602d4106805700aa014c9088c6f193232147ec920ea423016402b84232422398c907d20f1ea61e4a765c05900a633142118ecaa423016402a84231b66052c711520f8f4e137c3d8520d85ce393a905c35123d948263188444a40f0b9c1ca51f991060b9c41243538dc20d6c1a9509384aa095c651435580b2014c664860b196d0d4e3c083530dc2424c02b835123f20d547338e6d0f4e1e6c06180b5041a015c70281d90f0e1e3406380c51fc6393c16e82e70f221ec47a790f50a110d563c680c5016a1e4c12c8f5306123a641aa8e94a3f3016402b8053197e32643c983550dd218a2849c0c30f02) (ReplayFast.packedGroup 6 0xe741e1477d82c205023b3c0ed01591d2e29585bf0abd1d162df90e68e7f0f3c89543c1878245646e8473d8b2e151a398c929079e24d2397d0f10c0617bc5f8470388461c0a395c0f106111c961b7829b1e791c8e66392351d991c866438c4b18e21c7462e471f879e0f34506471998120f3c5fa4717821e1cf2383c0e721591bce14d867b843a08fa2d6c0d909623e3a270c6d50762136e2fc802289730eac8224453874a11cc22944ad8c32479a243c10f0b063e02240c1071f710fce33085fb08ba19521f3c3030cce0c221e1c0f5040a08341818309053b166c79b410380fe040c0d98f9a83c701e403b80bb001e104a048c50d087d000606380b500aa1074048800103c610842118db11b7a48c4397800101221e0c20e805503c610846d88053084636f42408ce5053a05646c08193029a42d43c3429d883a078c02a84231b7a10846d892311e0d078e02a805318dd07862d081aa83630c54196412b8a2e14ea08ec21310d9046e0c980d503c1024e24b9040809314d436a40018f0603fc14e8091083a015c02a8053012600a421084230292046c00092031cce3aec3a5804902b2138408e8e948093107408d80910126108c21080011d761d2c9018783053a03142f4804909b63a52024c0571cce05248f7400182361e0c049814901220154029800102b204ac0f180490b6e1e8a024c11b0f06024c0a4809100a6015400081590256078c2ec877d0842107402b804907e60f0c72e922f1c3a42c406d81af03610f0e048811b0f06024c0a4805300aa00040ac812b03c610749188f048783064c0c68cf083c7107404884211d7e48c41e0412b8b4a154c89287a2800304ac08d85dd224a177c3c1809302920244210841d00ae397475f922f000242c2095c11b0bbe1074919411b8f06024c0a48091053a046c2d28553224a04ac3d1411b8122107404984210f060524211802901fe0a7406180b500ae015402983530f66056438392031cce3aec0f1820b0236062c90d87171d29078e02b8e67073a3a5412c87e68237030c05a8015000e082c08d872082e316dc2b2412b86b621c2049c78301fe024420e805500a61c640958c8502b206bc0b884ad07e612cc65f87a3025a32f41fb871f07ce1e843808cb3079200dc3cf8093090e31220b8c71900a61e0c02a812b02b21df4642829d012210740f18171198d078e029805502b23214048841d197e107c39f8cb30f4e1d2c2f44171835e015c0298c9901fe031c05a8049215e328c15d80e101621c8c398855310d205c428791b10d3619ea0b8c0c5018602d402985cd03c6062c0c690a918f104ae20e8053012204ac65f841f196605c43a584ad018a030c05a85e10dd20f0c8548c7900fe16b40d984b9194516b620e8053012204ac65f841f196605c43a5829d2406138606284dba47a1b9a25cc0531992039434e867a87871c64029812b197e024402b8171083a107c659874b0bc216dc374805903ea47c43158dcd036f1b3c2a34171853a0244095920309b61e0c07f871900a632fc2568399083e32cc06380c5018602d4024820b031612e41e184e106620e1c1af81b701621c8c395854f0aa621a40b88f1902f631e20dbc053025606dc65f44e1853a0244095920300a632fc20f8cb30f0603fc38c84ad07320f0c06180b5041612e426d80490de606de0db921089b7015c0298c99018a0aec1618ca31fb633221e1c05309c2136c06c884b1892046c1e144b980fa01fc624819b18f104ae38c829d01221e0c20e812b09720d5c3bf44b9812202d43c1871902561074063850902363cb2095c0ff018602d40298011000e17342ee9125198a06dc25c855302561e8c39281f50ece1f0c2d68569030631e40c8856b189232f424380a88e33014c14e80910f06107406180b5028a051c64287451966107c65f8cc70e3208342ef85dd0a9a44946628553079a215a38cc77f0e323c1a3bfc0c7018602d4284920524491d160298783028e32140a2829d018602d43a2839904191d163c1829d00a6051c6428399083a1d2c04880530f060a740a28147190a1d1465f84ad2406015c64c80c5018602d40248015000e08140c586e7247a37348ff8ca31ed60fa415d80e51df611c424e87ef1892048c03e802f1f5d1d169188f072462031c05a872fa3ee142214ec053053a32aa240d231018e02d424a850907831d2c373429da44202442108e9f083a0054003923123ee0fa2095c1b70aa604b2048c0591d4602449078059053a3a3409587830782483a1f3c015000e120477f90dd07cd0f0639780ff029200a420e9227023b401c37d8f911b9a14dc08e412b80b23b34048920f00b204ac1e0470985c60e52095c29d00b2107406380c5016a004c85987070bbe153409592390d62142c334866105061c243f683cd1d611c2602c87091a491c661ac92228e0f1074902812b8732107406380b51e0e04ac284429d853a031491e92148e073acc2128ec8853b016414e8ecd073a03147f1841d00b2005400383e907833ac42128ec6853b0e74095c6e70237030c05a85a11fcd0246907878300b2015c0958e131c020a74706809102360aa41e082a51bf6095c05a80070152016420e80c70dce1f5c2cd85090fba135c71043c182360aa402c86e7092e126c383411b80b2031405a8007014e02ac2d08e250dce1acc183409180b2)))) (q (q (ReplayFast.packedGroup 6 0x16845f28f4520fd338e2e58ce2a40b05440d251ef87ba48d2811c5c308ae16227a2c09b09413cd62e384070ac93ad674886eb1553131c2e54a9195521bac2e584cb152119e679a86790b8e1592748c4c905d211ba5f2c4e71e892aa62d084a101362a4402c90229543008429a4a9b893a06aa548c5a10942403c21f4a459ed224b649689209447101c34c492d8b42494a490c37514463da454d892115222f0c5228be515520f2c8da492194463da418b8a9b12422a4495e892c945305ec92949219ed22a6c49092b114512a460bd859524a528a68e692b69243288c7b4831715364ac429b83e5124227ec5a38a7102f608d41e68f3d1c85288e54d8a911d223da418b8a2914463ad495e8aa09d6b3ad41e584d7236a47bc4634eb592324a2c50c4a239ed22db42cf8f6324a6288c5ba4e919ed2461c5144a9f889e43149029128952315a492b8f69062e2a6c95c92bd1522113c7488f531d6a2a046da8a9e9d6b458c11a915123953a461f28507060a4a0475a8e91079645445d882e716914af62cf854d065a011495dc3b107d14ae68e692b1168e4ade53f89132516283295ac3cf1e7d4ace28c929f8db61b3254dcf4f15352df6912836f003a2df260ed08708352df6010853504512a6e7b483170cd61b9c2cf8595253e058c194835916fa2a44496912915352df618b866b0dce0ca41ac85951ed24abc5149187183a2df449d84dd23dd4ac61e791caa55f0c5c956c32d255708bc8b152a985c22d661218e4e95372db45508933251628d2496ca9b16d228c4945892c9523247c5ac8a912516287a953d2970ba14a961e48ebb1d6e11d468f52a385aa1c42950c17b25294a7e18b9294a53b137492f529b8196142294cc3f51d994a5e336926ca52b3cf4196529385c64a4626e86a4a51f0d741944a95821604fa514ca9514522d84945892694b30774903494b95762e444a5928b14b14a3607b820d019614325adc2e305c227f2549c001107d288e0b18fd08d470b8c351492194462a4c4908b5b251707747e75289898e11aa943c52d0da94a1617186a0a50707742e9528189ba135c5d8527fa4ca49f602181a89e8314642d38f40a253113c77785710d8e1694894527b879214ea93bc2e324ed49e610d8626a4ef0b845015275898e11a2939c3c91e7d49c634584ef0d711d0e10a86f10e8609b2937c40b0c4549b62d286eaa4d707741ca526982c6068a933c5170add49960d281a901d202aa931c5171ddd49862df8cf0a4bf0b84352525d85c20a52754c085011602cc0608ea88f3b00043ce525b9daa38ac2e78ed6a4b3021c00c92249eef03dc7bb525788d647fe26391fea4ab17cc3378646a4a748f4928c1bd0349493e9248023249b05dc912524b8176172a924c3210646008a923c1f10356039c0ac41a7841a069a922c0cd01760c1a7c7cf3508d63e3c2b3523d834a06a4074820c9f5f3ebc253523b894e03b42875239858a0a0a91bc0cd0b9548d62cf854ca467144c2a252318c4e1894917c4cd082548a609d8566a44f17e436a522586de0b3c14152238cca4172865c08f21950476070811ca443164429280450a95487616e838ca4372a748b48a32910b199c44252178a2e485628a8c0e9eef16847bb5211849a18aa907c3cf079a2e82906c04507d548160b1826306dd480e27f86bea3ff132437551f78d7e18a42fc8fc6a3e3134c2eb51ef83ba175a2c1c5830da946c60648204a2b318b436f51418816157a89cc4f50c5e1ae27b2c4f51ec944a6375866d0c89442602080ae90af165442b42e987720ba2876c1630b0d11fe047847ea163010405450ad83b20e3a854c2d9055d428612a838ca0ef07641b7816321960e4404682d90561419607680a89c4312f47105061897a11a280ac62d0c453f9e1d984c508d13f9621e803f08893f8628c86cc9fbb17bc3224f93816e3e4a7edc5a70ba53ebe23784bd09513e7e0ec88aa9f27060c05d801f08dd3e462ce83e30a95207e000881e9f1f032c09d4f89858a0a227a2c4f7019d3cb629680229e3307940674f0390ba1af277ac6cf0abd3afe0e0810703053ace07b850e8cf319e42374ea38be61922747c0f906113a2e0ec89c89cfb008c1918e718a5e1b52730c52f0272159a722d139195538962758e2189921af23bec40b0e95057e3be815e9c330f046a24e13879a3cfa706c62b0c4a18c42094e0989e61782700c1b9019d37ee0ec85d69beb0b9c3524def858a0c226e6c0010f7936de0ec81949adf088c16682888e7707645ca44e59a8a35b42e78d6e81bf037c27242e585720b92137c07d04dd0f56027873a874b0e941ea470b81ae1c2a6dac3cb23790dae0e5836a9b570ae480a47c381ea1f0a381c4d30e0500c6018921c9b3f013c91d4d7f809e49126bbd2371d99349e0fa90ec9a4b0b248a04d238a2a3d0268ec14d1f3d1de60a687788eef009c3bb48698b2a21a219ec22506791bce02286f288a712ac2294cf58b424832678c5951e0531360df90608ee701343b9477181a61dc238bc1c50e2d01d601d8074987307148504bf18ca23d12436c2cd1de921a60bd858890af05ec2c386d306dd212e0fd91c88fdf086c12647ed85b20e7a163c2c704a51f76005801f07d63b2c1f4433d867a09423e1c39d04151f0610d82508f4f421c8414787a252195a3c1cf9700c91b161cc86c48eff) (ReplayFast.packedGroup 6 0x42c36a431f86320c6c011431d863a0c7a80cc04320314c8e2959306863f0c7c011532189821422726ce4d0aa6364298fc0010fa54c7616a824e85bf0b0c16f531b865e0cb418a835ca63346e4196831900454c5e0ba81e503494c566568e8704b2396a989c52f063e1b52988c59f1dca151a987c1ab035207947c0519f814a467a986c59502ea162a985c0bb0196083278cc1f11e31428e2d090a2a6133e040d153078b2a1612982c20d03454c0e82886e70b2a119a980c1090ac54bf626b92fca3cb07a48f280cea5ff14cc2c342cb85960c2297ec3c91d754bee04c82b0a0b30dc482c52f981320bec15852f7800e0054029805907da10fa97ac53108d14bce003801500a601641f68442a5e3121437352eda202056296cc403088941ce2b190730abd4b365a58acb024a240295ec4451fca01c25bacad1121a04945ba52a18c7e3aba92cc0010fd519261318648a49f05ec2c5464988921922926c1f50bd148fe2f085e90b7207a2907c3ab082d33c6278850520fd1a8e1ba86a3241e33c2915c4ff0889483e2739051062e0ca42cd92bd1e9e434c0fa92de99e333c435151e3889e2f8a693cfcf143933c618b832d24b2139c2cd86e70cd6153467883e3092616e42f4837f047e004c0f44cf18a9a124c2f04a3b8a2a28ea5b9c5170a2a2dca351c3170d45217e1e7885e97f716dc8e94a9f8bde4a7a42cc5b7153d20be2d98fea8d47139c41786a317f633c469391e3183e145c42c51e3905e1a8c5fd8d2709ce4964907859b0b6e0e041bf91e2a41f139c678920f230e19e45d2520fa5b22f9a693c82f0d462fec2738cf10b36302c5f08bff089e349c269920f17660f2c23d520f89fe472633586e69a4f166c8444cf18b6233c25fdc4e70b361b9c33586dd0d4e3eb2351c6a3105d2f6e0fd859b0bd12df60fa86c48d47414427385b706fa2a7c1c0925906fe0dd47d6866d16fa472426992ef10561fcc351889296fb07d40fc86c506512a7e2cd86e11a4e178c0fc86c49527145491f856e90cf166c373485f879a2e92424c3cf2455211e8788b8e905f2124549882f2412211c42ccc0b230a2fda423c849152620bc90492a109ce49642cd8847230e21443738b7d0cd6058c0b98858908f48245f092ed16f920be9508b7d02e6058c92c882f108e145c28c8bfa908f139c2cd86e70cd63d3c423920f0a75211e42f8858905f20bc28b8519153e2f6a417c4e70b361b9c3358f4f25422df40b9816324b2211c29d882f10b315bc2d28826908f15bc2d288271dde211a424ca93254221249668bfe90934a84926884910b24ad4433524da5422df40b984e70b361b9c3359259104e16e436e904106fe07a42f4522b879a2e6a413c59b104e1baa549c3751525482628b851917f92a4e27390512542493492c8b7d25e62a4c904882b0fe648ac1c6520989ce496492692a116fa4bcc1bf837d24121b540b992f1249e088419652f187620eec978520981420ca40f081f506b92a4e36a84e720a24bd4009801500a601642ff920900022a4c3f58dc3103d48262799208a5a719bc96952f582e64a8492c84e706fe0cb4791823f001e011497891ff08dd4bce0b98535002a0ec41dc837f25e3166c97784a10336026c8e485b9019d4bbe27d84e9019d4bb60b18eee88ab1d8422a4f8fa5123e3a975cf4b073d4ba636a84db8bee136a973c2e11b4548ce1df9232a5cb0f6c2a552e3808a0fa4970c021047d35f60928d7ca5bf0df41ae52c58c5e4b1296ec52d22094b6e34391d30d76414c35c44e786ea139a96ccfc90e7d4b4611787c4a55f1a5426844e789ce4b449578abca5af171c37552d5862e4a3a968c4e7062e4ab496852d3a2c61a841468a44a5a32e4c1c682dd14b54b3e28186bea59b303c95a8be6a597458c5c952c9879e0f345d152c78a3215ba558c3cf079a2e72273c375255e139c5c28ab1243a2932962c40b0c51493600e924ca58702840f052c189961baa91fc163034945661a89158a297167c91f4fbd89ba175a799c2e70d412d6e0a48da2945306f491e4921a2964892273c3751ed2248418b84e7065a08bc2d0854d12970efc30344e79452139a33cc3cd0255139e5ad84e712423be43328f330cf2252c8e68a8d123624b69458a1a8cf3139c4908ef90cca0df44968b5b060a1b7431c831702ee05cc09d8dc30cf2137c2e88fbd24d919e62d08a8b14be234c4e881dd05ce368c8e58e0f024a0efc0cd820d01ee2a0c33c84a09e672d6c4908ef90cca3ccc49a8aa3251628da799c4e716b64b0437585a5257e3cca960c4e716b619b479992b989be1a7a799c91515024a2c5074b5b89ce248477c866516b63ccc4868b91140e2d4c1e6806109be109a799c4e712423be4332831716b60df4496817702e604ec0b18f330dba18e47de86eb0b4a4ae495fc4df0ba14ae69338b4c9f7b1ba430c86130aca1b5429a8f458042003c7de4f33a39a2d5275ac0ef03552d6e5a48b6f14e6137c5ad86a4953715643154a458bde191a273c9211df219941be83171ed20dfc92c8a29148a05dc0b9813b09ce1b743188f350cf2094c34c86eb06da16941a980cf1e8a0efc1eb83df0856008c79991eb152308bc30344e79d6a19942d086dd0c62338c05d84e7041a2a6c5484a299ed224842d08a2895770b9c55d52b78be61b6433792818486183a7a2c173010e)) (q (ReplayFast.packedGroup 6 0x4da2871c04121c5160e2c1836e95d717d457553db8b3e152a9ecc67f21714f5e22d83bca7ab0b4414453d38db2090c63451df897e10626e5ce411d0e095472d4d378b3a1532679d1df0bc133a66748191031a33ca674cce90326372a666cd37199934ee6698d3b031e35129e8cd35031e34fa69bcd41031e34da9e7c1930322374a8d7d1af019d4f3612c8d04a79709646ca414b9b46052c65153c980360fa29e3c6272546188a9e2c22905014f0e0e1836d212d4f062638746897308a43a94429885212e29dfc0b70196142a9dec10b02854eee3338665151e023c5d253b380164eca9dcc1c5030107260e48140a76f24ac9dacbe3024a2bb29d9c01f07d14ec621b85e89e033c042f453af8cc6219a4cac9bf115207744ca42cd92f6256c12189be8447088c166824ca75b1fbc01e80b900e14d3691e81bb0349041e083934ca75703bc1064073828204fc05b800b00e5263e26283b30835241e48381dd03b2229a483c90703ae263a9d4c667055d4e9e22f872ca74b163c2d98586a7470b5412953a1838e05029cfc5910e894e5610085b7272a179a9cec4ff088d4e6e37585bf2733131c23353978da615829c9c5f50c494e3677285449c4338843418654a70b14bc2b1537f869a3dca9bdc34d20f92c1e2f78b070c054d660229342a64716fc991531d83ae175a97fc27d04e2139a3a7c1b9010e03dc3a7419b833606e40c0801121794a6633286690609493e2ac8228a417089c12847cd8112021415687cc9fdf03cc02981cb1fdd0fee07785e8850b12cc1d483fa84570a14140822b0ca9468e34086baa2171a0432b50db81ba019a851c20d03ba1e0e02c80551b02154c711477381b61dcc0148782a0af17d440b4e29829638a22abc0ff0a36155a811c16b1fa13f5606380c50cc6199c34c4f6f9e6e139a704c4211d7937d611790f09b6714ac2df8566990f05240a38c869af707546bd4cc1a216019a634c30f06692c1e522822f04c60aba43ec30d065921e633382fd0d7520ee31791fa8ffb1ff436e887c8ffb1ff4000883b0c6221f23fec87910fa2c1c90587fd0db233043368b0d8bda183a40bc663102d2c1e43e926d06a52bee310931c95ef0d3c1944af18b323822575c65f26b12b1605290a294c316648d1497d8b2a493a472c593204500c606b8030900b163c63448038b2a4bfa400c59121b51136041844c8947071c7ea44a18536415a124c4a30dca1282001c063000609223ffc03d1edd1c4e17d82f5019d13ee2c7937a8897112c47293850bd2179c2c785970b3616dc57d8af112fa2bdc28c938089d317dc209444b8e262b4458788e508962bac27c8b0d09f613a42cc84d3270a201440086e10dba178c85785b30b763b8c57d80cf223229841bf91a9158a06144be81d502d63742389c44b15d613ec274880510024df2225c8e5028a4e4c22585b71f5a0b5c3898699161e1b8436e86190aca1d462af852f1f711c4e2258fad0d561b74587444ba7262bdc38984ff15c6112c3558687160e106494c47138e264e4c23888e5028a142c05b80f302824e1490c88e48e272c3c27f8b0d09a61b844f48df52719112e2258b0f0dd6176433ed0410db9112e9c98b0d161e1c4c47281451f5a1bac2dd8141272611c49c2867d08951c4e40288010a024df44f48fc115a119f63048af715c6142c20c83f501e6388c65b814b1b65112e37588e5028a3eb42dd814108e24e4c2d9846b15f62014400905315ee200c3ff8b071ef62b8c28589e901a203cc0308f551992328c65e8123057a112c38987510cf9239658788e526fd4e567d6837b06f2130c06780f9073d4e4e2dc9378a723050c9c7c31b06513eee0de82d70bc203dc7dd538d86b22b429c5c3bf27132a4419648e586b623929c3c20326f911f6345847ca70b4e141cc937ea70b07341c78ad0a707145c9c0c1150a794dfe3708b0ea6fb0dec1bc80cea6f716cc2f2537989861baa6d3c1d90ba532ae6ae8cab0292369a9bbc03f00ed4dd602181a2a6e7195c9b8c86d0c55069e0438085034d4dbe042808b094d35de6bb8cc6a6db04e490f536b863a39c29aed249004605dc297935ca6d3039c055536783f642d29b2c4bd0a114d8e29285291f014d860dc8f80a6bf06f40d1535d826604429adce49198e095c736510585660ad417b82889a5f0c548824c7f84d20a52634c5b121cd31566978c7f18d231529acc67f0cad069e05980bd034d4d0e0459342a6af05dc0d45355a6aa39cc68882911c714d569aa828d0526342a9aaccfb051e38d29a9c0b3017e0c0a97fc17925fd4d4629586d4a69703349a5534f858a0a0294dc0b725354d360e0813ca6130c6c9844f9981923e629a5c0bb06054d2610e8286a68f0704083813aa68b142435e4e6b83863e023fdccc50ff639aa8f1cc0f23c630529a1c3ad004548668098d452432316a096c0ff02594d0617e82b4a02737c4637814d1b0137c60a381491909358e70e8e5d19663a246b190131be10bc60d682f0a67f0bf4157933d859e0a2299dc3b908cd3cb602a81c702163cb40a1533999563a1412c8e58a66f066c0b0533589961052999c42504c14cc618a86d4a4eb16542998179266249d42c553318b2a4c1c2c3846902f23c9290ad209242a2ffa997c1750b0d4cb6710846aa6570c7c1945329863e1b52032c02900c94c9e1d5831ea64b) (q (ReplayFast.packedGroup 6 0x12048e254c1822a3512953c4df254e1a7a511d1410abe0de451154bf83ee0e7aa5ec5c3210152ee037809901f51c6e2239035088902c638d80b0a9730f842a44337861e0cdaa5bc597281e3bac09e810b0e79503e9de8546a1e7166c87941238b36503a090c12302423e6aa5ac5ed2501518e261913e833304540cc4ec7a8c63b1a910c525244240e2a59c5b30dd552c6679850b0bc110de2f4843702b150fe261943ea95f0a1c14085f5019a1052a56c5c50dd552aea5380cea9534df4a53c5c320d517062e08cce8533023c14c4cdb8d1e42e432e866310d9334664886d48bf317d42fc828887fb0ff46688cdaa94b03d410654a38e965064a178800a943090c0928338a93f09fc116549d85a6094a83ec35120f9526e2278644a9331a0432a54978bda4682a4ac18d0ba5274617389d0a64f16fc29590c6a593515436793a697bf4b245d883cb17bd186e30d93a29b5b16e46ccc6950dd5361e02c9326996306040c381c50b0932be6588475195d1d5e66f8dac87fb02346688d870526366206cc0d9004e1d5c1fe5493a10e104aa48c2d320bd46c605c91b0a2a300841f5471f8e3e4542a47c0e9015912a6254859308de0922a46c0f11e7244d48fa948b86ae3d72a44c42f2085521e02081a8a90b02e41c35483879e14fa2dac5b50bce12fc2b254818cce30daa3fd087082d51f61868fc8a4271984909547b80420a0414382d107e551e622f9068a8ef18b496d5475803a002c11f5473807a01daa38c4dd0d3d51be3328ef0a8db199c17e86c0a09b1a14826546b8bea003c006862b049a088c0668786a8d307541c75467847a1f12a32c1cd071d44ee0ff85e69c6f2afc55a84dd1531343604584c7227533f671b8d1319fa0a346864aa9838a2aa2a31cd69084a32daa03d42b280e033aa27c057289d518607c8f10a8bf0f7469b545d82ee0dbc14f81a2a8b70efc548545980164992a2bc66304f2196aa2ac45f20e1512611e832c9eef008c77283db27b5129605a8f7701ee4d64252519f8cd2467a89fc2d7227d38ee07094489c6f38dc73a82911c7538de149828f1c6d4d7e0e1935ea8a7010c9a154518cc242e28a1c36d228643ec7c085952859513e10d9106a89b0c9488354478a16511c78a51f5858a47d2a25d37f1f891db6321876c85971ab41655449857a1c32a17c3ab285d511e28585990a1d511633182b4a88710bc82250db84b2436aa20c3b3095950fe357850ea87b08a414444cd899a106aa1dc1c7028550e68438414a86f003c91742df896e0b7a992c109264950d602980f1019d3bf68438efca20f0ec48835433837a0f0aa18c43b00f14fb626393ec87ff182c1d184bb07fd50be21584aca85b02640d5532f819e11f48408d8989821af26b4cd691966108c75d4d69883e108465f4d6184b6392266ec5ed0c2133466688291051a3372668ccd7051e3622667c595265d332e6658d6095f72bec6b4847719a12bee23c8473199d18862668afb0c42008420d542b8b724202a14c04507d9204e0698812826304c408853938cfe4e4a720ce411cb6095c6565427858e088c575542383860dba0f6c1ed0bcd50862ef8fa6a79b07b42f14c4b9a264f346254579838a15e40c247219ab63ed4390942104b2508aa10d4211a09509607684972641256ea12895b03ba075c4a9495b940607544ad5425918622dc0ec88969ab7356c62e82591aa5508e689871d1b49508638e8d96a83f04340c04cb58846107c65a517d81e201e2737c2691cdd416e04490689a770f0469d487f810a022482d47b58f6a21fc8be8865017a02cc416820d03ba021404381a31a8a04543e453e9817a02cc0428087260945b60428089200544e633291389a970a441478d4a9d4709a47514fcd811602247e650338da2188a675c085011245b2666c085010e068c05e80b306b608342cd917a991b07641c84c419916202261fcceb199930ee61f8c8d18760a346204c8d851e0a446464c9f817e02f440e8386993b0d4436f4c939926190c64e4c8b8112021c8194c3f987e322c1498c9e9f6717d49f447378e6e3eca9dcc52b0b191cb600f85310e5a4ee42c2541d86da0ac2a0dc0eb015150662df86eaa82f019c7e9cfd30ee144be077912ea82b466440e541381ba096480382bb1fbe0bcaa08c909127d503e0fd85e2892b125485d540d8b8e4202a03c505280d502e0a88560a81303b436040e781da039c222540783fe17a2208c4110ac95016312862b081618faa01c6630bea195aa00c27904fe08fa940c6d925014ffe9d182c70d754ff62fa93fb8d1e195a854cee1071a098c85453f181320ad29f1c1cb0b9524269f1894311864fc47e08908a7e34fc44a253f985b22c1a9fbd30120e54fc61ac93f0a7eb0d0431553f38b1a42942b3422585a63e1c1268225064d4fc63708944a7df0b4c38853ed877215f423753eb8c321baa1a3c6d5044f18ac1138346a7d31a3c311503b801a40ea9f3c63f1d790d1e169834704994f9616983410e214f8e7a98944a7c30c6419353df884a3a229b5d36b0045480634786ea90d3117c4344e33899e131c85c4dc58d1e1892648c52b2675318e63192011921318e631825904ae38ea631ce3304b6394237ac1b3036a371211cc1b3035a318a10ac0dd05720854015828d04b60bb437a8238a7bb414c37553698b1e166c0c1403b8076) (ReplayFast.packedGroup 6 0x1f141c340158f8e005406b420b814a068633482b481af1f443cd835b0fae224a00ac81f10461f1c1058537100e05143cd87e705ba1fcc33380150c5e221c12180d71df24bda06bc7f30cce015c27a9041086a21440d0819d079e33fc6ec80d71a9d005602c8053002a001c222844309ea0fb23e3c05500a605640e683930f35082e10588070fa21f1c1ad882b018a02d402b87e706122d62415c8930f361f5e17387e68f8f082c3e887c706b6221a3e3c7c70c62224c3f38fc10f351f1e29b805900a611148f684f325e5082e411883b1056201c3e3879b00ae082c27f84f50ffa083c3eb81d91049082e29b80c3016a015402992f702b251bc10547c790461f1a8f6c20f103d20ee41d8886905711c429b805500a64bdc27f820f02b120961218e0490470d6c3e8481f80a601540ac48078fa20d6c40347fba3564f6a3e8d1ed018a030c7ae83868f37207ca98879b0ff618dc3e8479b8f361b823e8c7fb0f36031405a805700a61f4418493148ff7207c7a7882a8f371e6c3e847f780ae014c3fd479b905654cc1a9879b104616dc892479b903e3dec412805700aa0d441ad87f71efa1e6aa99c7d12a6620942f685a510561bac336835125021fdaa99c81f2a633dec41552438bea490a951c25b193149262cb90d29d9305ec76490d1249225f2764c6d31a5e09fc1b74e098a4a3ba2661c6e52a2d1c0e3818cc31c123b22819c6950c553c3628c8af886973c3c1a5815689431b443698627254640ca216cf5f0da21b4c1ab8f7321b23d747b085490a8e1b942ce87550942022405980bf0f722074a9a8711101205747868627085a3fe23aac0532a65128686c8f5f0da615242a3859d06ae3d747b0831b2a621d549ac84a0aa6f011484d55178caa196c16893c489431b9402286d1047e54dc32a84a10d22545aa9bccb92a6a3c3c1cd8160aa6b0e7c85d82b099730b3ca624cb5a6421baa381c703196a32e2a99c05502b952e636985488eab52e499583d90ea954c618c8f5e9e3f0dfc35c86bb0dd60e047f84d0d9e3e343432a4d4383961baa67bccf70322063c6a14cf799a6063467b4e01810e3802a97c58f0b2e14d2262c4c519223c82a96c1a309ce3e02a95cec11d9a107c76a552985ce283a676c51923a901f603e808319d915f62be84c72675537e16e82e7157d4eb617382e312a14dae2cb854c87470e8c0284759a50e4daa028c05109761d62978c48325e12da628c8b6899bf337c8e38f868b9f36f42e78d809b731b54697c5330a62008a06bc0d7005e407a1dcc3b91a5d338636794de99bf3e749d6475799be1d5c6dc8ce0a75b3dcc9d64db988f236e2740c08101063a02a93ca5d13be0b8c50555259d1e033492654e58b1e14ac37085b129ca15820dfc5e9037e17827ddcfbb0bc5492623292488af7515c13c866321a2508c373857b2a473ba436a55218a0a1af263ac3f5187d31865aa89ab03b22f3211cc23918ea06bc63042778cc617f413b8656a00709e4801551f82fe5476299811081bf00ac12b80deaa37070c84f4bdd973e0f345ee5519816e032c2875517873e07f489f5515809a013c6cb55138e3e3a82a88c03f07d9543e2958560aa1b18d4757550b9a46305a6a5cd4b19a5542601780d7051e407aa83c1c70275407e0808191203d0d2e0de839b05920d2c1c346f7835a1bda386c70d034554160d181ab0b2a39aaa0fd41f021a030c2c9845b063d1c3681781888573020415c870ca49b03e4287475d8dca4932142c4b30eba0a12a81c2350c05540638b85790a8d53fe36886249f5f02943348faea9fb38cc2e54fab8b4a3bda440c5a5110211ea7d0d4930c5500c60188fa11f5553ee31791faa9f31a3c85c54f781de3fe218ec31d004617f48e853c980124f22a7ac4df1bf553ce2db915b29e306f481554ef84b21c7aa76c96105ce272aa75c2730cb153a636886cf02720442a73c0f300e153962f1815103765382a71cf092676158aa70ccf3040a178aa18c0f32861537e08884daa9bb351ca6dcc871b055366a0f8f4d0301535e368862a930b07740ea8984a9ab14ac2df8745214a15827cfc1c3205527067cf8b85138207544a054d39286243c0ec88ac8e7730b439d89caa9a322844c481dd1349533e8ed8584a99b1a04a0c54c58da650f219dc5c706750426084943a9adf1b4436982291ade4f5431254638d1e1e1a2c5ccb10b1504360868186a87f169c7fa5425a7de189266dc5f519b549d607b9462999b41b4a62472d86b2333222dc45b0e5941d60df90749c43197c7104c4f803a49d2259c4b3189d4f6607c943ea753140489d53938cd23d6a7b6c29f1ed94d062ec9424a67f18b49c952e58b3a4b926e2c5f51b894c0e17e93a8a217197c88552db8cce4d027b2c6651ec947862cc91e08383197c9ec41898382062224ac0ed09291ffe02987fea3fb199c99f51058cce4412251d1fd2605040e0268102890312042515275801649d25bec1f916f947ee8fd92da85cb12ec17242df809e0b7a98bc595262d38963328e24a95f0eac1da854aa17703a485d4aa98b022aa2763c5990bd13ac6140947b295e03343128414875b010c1d6848d07d135a66b48ec71d61532e2cb85e09f3f3e7c0eb81dd132d3e7e7cf890ca993167478a4d098b7e16443a58fe71a113dbe2ca8f6ea98f199c84754c59df6139aa61c5bf0e8a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b3c36986350fbe1fdc900868f29f2336c8ce80c70cc61d4c843924f099638323fed16914fd1fde1fb86348fe7007455047f18c7e3ecc6e28f0919b518d65d2863517651f7e99d857d20d518d611385132309089e11386e50fbe0fdc11386e50c6a1f7e2fa868f29f21f6e78483468c6b2e941138bb30c6a0f941e78df3178e2f641e78b2902d646f44d3859b0a0e2f2426e8ebc844f1f6c78487df23fe119c1dd822707ed1fae94287e7a52e15b2113c6d50d1e089a3efcba50fb63c243ef87e18c7e3eca3efc7db178e2ecc5ec851708920f3c3b591bd179222042b647db8fbe46741fb87df174a46741f287e10c6a2ecc1e787db0dd219742f586008fc716dc7dd8fac8fc32ea45e0884923791f7e16786e70cc64f123edcec51d7215ac6f947d3864604cca8f47d18fa20db49d347d18cc2117c37486588f97431c43486cf0f951f3e1218a188f97164c22f9455278616223dec58f0f5d1ede42f8bb28f671a04375474180021d023d8c5910f5f00042d9918b1f7652ca3d5c5bf2a1d1e9634790568eab519c3aa47a38bf64e623d0c65f23451e7e3308f5a8f3b197c35e479b999e40aa3c9c02d01b647e23c8c5a1014a0db40d447558002215c7f582751a5d1cd69b081aa87ef18e436e43538682088a12dc36d0309083e1cd9432829703d46f740d7a64a04f2063c5f50cc64dc432e4011995e310a000c00100220d64370801180221f9a062d1ad252e51c2061c14b065902d619686d327b5016686e85ca80af0cb43698546802b169c8ea4011800200441cc80148023000400883570ea9004600887b280ab43942734053822a34b200ac00100ae014c1cd933880271b4c39e40078b1e4392000c05906a6031c00a879b018a030c05a805500a6001c009800104b6035c90c820507861cd4173823f053a0fdc3c8863110ce220c7ea820e8f23004c00a80c701ae014c02a83532432030c05a82050f36031400383c30e6a0b9c12d823f053a224a3c1d0f70dcd0fde1a98015018e0314061805500a648641e1873500ae0fdc12c81491aa11cd602a805319460f9e5ad8d5881af031c00a87d1018a030c02983e7191e035c39a8ca287cf1e0c06380150fa20314061825907ce1cd63bf87348f070d4c0638015018a030c02b87cf1c620f0c06b8e4e8e6b096c0008059018a32ec7f190d32492166497b425b86a6030c00a8ed280230154029921880030d4c00a80c3016a01540298001041a4862000c059002a000406280c3016a0044003825b0e6a32ec7f1829d07861ef42f4859926d202a469d4735818e0054029873504b60d4c000879b018602d465182e7107e0a7410287bd03aa321239ac353018e0fdc0a48d59018e015c12c8d5087ef015c02a93cb1b450f9e06380571c72095c727425b818e1e6c92c82dd016a03141818007002608fc11a8e3880b30d4c06380c5016a015c02980590606356c1f380b5018a031c02c83030f0600043cd82e705ba1fac12d87f080b30d4c062801507ee030c1e180591a8e015402994da80b31e6c1a981dd0ffa075402c866710ce096c6e643f780b2199c1a980c700021e6c02b80530f0640943608f071f6a075443387bc80b30d4c0638001018a02d402c805700a60c2439a83f7107e356c3c187911f6a3c1c222479180aa014c0a3814d18e11e367da819318951e0e1a980c7002a1e6c06180b500ae014c3fe820d03ba3ed21fbc79b018e0b9c02b8053018a02d418483f68e6b198c063805700a6031405a830918c608bc3cd873505ce458c445473580a6031406380b50612015c1fbcd5b06a60f9e02a8053194e05246d24353818e005406280b500ae014c003801306a60f9c1fb8c63045e08fc33191630f5d0fde39a80150f3a031c31887ab07ee45a43c843f78f36031c00a879d0e6a18cc3d882e70c621eac06280b506a60f9c02b80531faa198c3d7866f22c6394c12b8ca886a71cd400a879d018e031405a805700a6001c00983530f220c0c11f823518c618c487887aa86a71cd400a879d07ee1e8c3c187fd06a6169c37387a5186e164c3d092b50f3d1e0e00a87d10f3a1cd41fb87a3018e1e6c02c805700aa3dec7a7878319761ec41738e4d06a21e4a3c1c0150f3a1cd40638f4f19761fdc00a879d0dce3c142cc859725ed0fde89283f70b4a0d4c7828ef325ed1cd600a87b28df31cd437c90da82971b4c2a540c78002031c0a587df0fce18c43e94355824a36020a5c05900aa015c0a58627243e1b3c36e8015000202d402988430f6621c4222878306aa41d490c43558dba00543d980c3016a01540298dbf06aa33141068e288f071b7400a87b30f36030c05a835521461ff21aac6dd00a601640008843088a13cc39e92f282971f7c063c3550fce4c7c00a879b018602d4319878d02961f2c0638efb040a1edc53081d506a6169489287830fb5052e3f180c5016a0c2400a814b0f19031e98f86330fc61f441a880c70fe61f82063c0c5016a0c240618007018e02a48018386818f198c06380b5275e143484792f68fe70164029866f0d3e134c21f87d7877e46f21aac6dd0fcd052e3cd805500a60b8c0a5870884b70164029922a841f015c02983551931035e02b805304b6095464c40158fa20d3c3e88001002a0d6c421401581ae08bc00a87d106b6218c40f894b246a4dac10747c7a31e1cf206bc0c50186) (ReplayFast.packedGroup 6 0x370c547480f8b2614ac993858517ae112413490c48e9f2ecc4078ae70b262a145de874502c60d8c365853b077e1d3a542cbb30a2a3cfc1df8a85135a4e048e3891c950b43d467a81cd23e11d3e1c1874f10bf42b44d6474f8002029487a8cf5158a1d3c0d4480f8b260c3c81b8ee102c6098c3a2858725922ef42898a9f17ad20369c98a86901716cc2f044e387ca138c2838557974a2f643db8bcf09ba4f9a271c7bd018d0d960008dad26f902c606380b106c202c4594836516360f9458c83cf13e20d6436f83770c5a2b045918243044a39521b2c0b11652031c1b28b190002203c332947716464e4c55089f086cb2c6c58987bd16420f3c1b286eb0d02472c59243658b4a369c4c185952562439459240b196521e045938b291636031c1b28f7115822c4c28e8b21101620349c98a671dc64a1427184d50cda1baca0c81cb0b4a2c7438483872506369c79f90ef0db6074c15b83d30aae02c228ec5930f5d0d965938b1b018e0f9458c87bd0a0e2c8426e83cf1d750d863328f5a818f0d843c08361018e0d9442f8ba91636414428e48e18b4e499a42fc85f06c2031c1b28665150a3dc45ac88e11782284c9e98adc91c323845704b5980024584a3b4ae195c245dc4d348e1963e05ac81b938321c2238258fc95527a625e2542cb1f150a260a550d16914cd2a169c190e111d928a636883190ea6442a441c00123320bf433286810d7a13f4275937c90fb1a1c31d485f818e41441b243f389f2199434083f31f5a1ae43d985b9082618ec3fcc5f526e51fae33093fa8d93026c9b3436586c21e041b083651762031c58d8ba90d921fac54044b79dc212da3f5cdc316911b2677d851d933e05ac81b84b79ee22b621b2c361018e21f44418365178a2d346e18a8486cb0d945468f7115ca359c5ea86611df245dc4d5436586ca45dc1b28517096e0c3c4b38989250a1fac8a68ee10cda11244d482630cc2196225bc365061e168477c8661096e29bc8a68b52896f0c3c28b903702c6370c1988a8b0bde458c366822f0db62a0c19781a510b20d6c51443658a2e12dc0b591d50b4a1bac33686a106c60d943648603051a3dc452f44b79ee2145c2388acb10be1fe44bc928505c61fac77c866d096e19843758ae30b4a09a48e586730e1214749334883851619a47788883169a218c449d0ad177d220e77d888313564e0c445d0e11235220e77d888322ee2624443cfc112a9220e3348ef105163dc4565885f15be278c440c1d9240d21f65938b1310fa370c533487d8cd23bec77889831642076490389f090c72a1477d89a290bf297c77d897886c32ecc5e380c706c22ca45eb9163045e217c0d88ae690bf0c3c7709037229a098c0b58a8f135a20de33480a5056520ce9fc86a08a3b0a5c1e98f2a86c32f1c0638b290cc214745e985f50d1e195c13183610d92222443e451d96521474878822f03611fc61738a1c8a3b198428e8ae71dc2098c9fe8bd28a3b145c2f6885715cd031e063851d0fe220cc42f8ba117362c645cb88370a2e220c4408b9e90bf147406387f11066495c4438ba916362ebc1bb8001089e283c41c8ad910c6144c28c8ba7281a4df405c871110be090c1ac8e5690c7113c4418862910f147406387f110660f3c95891bd17a222063168e2c90671a0432f90670dd60dec1bc87a3108645bc44288510b4613041ac826a8fe3147406387f117362e5c28b88331742221c4409159173d221e58c8ad711063d4c5cf4883861e46ea419c001168e20cc340865f0dd6072c3d182cf070e210c4288b9d11065034775885d12261af40ee91f09107000441986810cbe1bac0e587a3059e210c42885cb01764cbc89a907c910343c4434c22f20f92146000942b21923c0a421c2cf04561f7c25c47f18a3a031c4288ba910862ebc3f8885f9ea62eb23f8cb4910be14645d3844f10d23bac48a87f10b6e2eac438c1dd071d21a658d8ad927a6283a431cbad23a616942b6485f9f56113c3f8c7f10dd5215e187900a90a314740638843079e4ac48de8f5317a1210e34086eb03961e8c41fc2cf1ee20e1a3d1d0690f46442a28ec51d174920ee2f786cc906f0ddc56b416f8c7605ba15cc6870bea0ae40e0482b8cbe17d40e08e331e1220ac2334835861e2b9a415c0212421208e9ff881f848639b228ec51d178d1fc63368fdc8a3b461c5d942b99e121f7c1a3416f8002197c34086b90f42419c9ee411d8fbe1b52063c0c7103e04745d0816f0f022d1a135c00106f64df438994be82df2e8c8e58fc10e3d05b641586a0823b031c08e8ba91092208a08ec0c71076495c41f92b1176205bc5a48837089e3f7433686710cde44a4375837702c605ac0b683790b4a267c2b687f10a26141c5d5871122c6137494885d5023a39920b7d2b1106a20dc2278fdd218a19b4338826b22521bac0b6816f0b4a15b476e851d174e3eb45d5876b25220f4417586f1057120fe063881f17aa20fc7e08a18907f1e045a9483b964a4ac458d481f903e2e92415c2e71419207e063881f17522ebc2278fdd0cda1bac2d28edd174e2ec45d48baf089e1bac7d692890a0e2eac26e863f1d9d208e8e58bc2903f031c403c3cf0fef472c5eb47f18b3607ec0d246358cda3eb21fbd497044f4ac45e840c7818e089c1fb92010bea1c5c0e2910d0da9089e3f88ba51766525c5e940c7844e)) (q (ReplayFast.packedGroup 6 0x4028837f1916166c195838b0fee16942d985b903d220d41e7884915262e6241acf3f150646d4508480d91a646d445c47f780021bac336869122e247622abc3cf1225127e53f8a8314be234c1e7814f824a36c2063c00100a20e041bf8c8b0b36053c2dc80c6829f00040288c8b029d0e2e1be8858829f166c7dd86ea81632d5c24f814f016201445ec8bcf135a07646fd838b0aad1f862c987448aaf076418b8709151e19a483b827904c629145eb438b8d3a0e2a24fc5570163000405885b71f5a127c2cc87e110423eea3f0c001093e166402880b107020dfc2db884525de51942f2449f81623eb43db87f70d1e46f45e9414f893e053c0288ccd029e155a36fc741102d053e028832b01623eb42db9089098652c2058c14f0dbe02c42ab8593177a2d5c3d7c9ad179e2f1c3cdc1d91fb502c60a7859900a21fdc3db91bd01622f4a36fc14f093f16842cd8556829f2ef43cd814f0dbe014428a8b57135a2f3c6fd81d90a76134c7ed83bf178e127c3e292ab17ad1e6e0a785568dbf053c2ab8ccd00a1155e28383e50aad053e028814f0002322c78a8bd916ae2a3c38481cd06fe178c2f485bb25dd053e3fb86df17320f3c0a746df8a2a46145d2451d800248fa195cf1520da1a8a0a7c051016246f45db40c783d250b406740b1862e36b4a4987e080bb3f9c2348567003e04ea028c0510f021472028c00100ba20e4058851d00a2031c3729477175a283c87893d3045e41f456c40c780ba14740288a0f0dba18b45d691691509017602e8051018e0cac2c9814f0a5616fca6691d3107e20d20a7c0c70656164c28e8051029e2a1c06380510a3a0cac2c98f53029e145402e851d0162285c29d83cf17ba4f4c7b88ad68657017406394d50162017402880c70a3a52f43cd87af101a20f4332845b08261b7c1958a11176e45a49c98a828dbf1a1c3168b590c520d0436f432b865627e45a893930c8f45a4537432b942e286419589a71e6e07647e78a88865717bc28a86d722d21b348b1830d045e3cdc19583510c8d28665e88f3722d22a2a50bc5151432285c4aa85ef0dae4e0436688b9061a0d6c955832a907b014428e879b1ea620f4543cb9925622ee241ec5150a760f3c38f8bdd22d23cdc53f480d800220f42c3866528ee2f2450a9169101920fe0e181810a6653622c4c5b3274a4bd42c4479b80020144063851d0cbe419c27194771e6e2ac20a7c6810dd617142bb883f20d1017602880c70a3a02c402e87810b2a3cdc5408b4921ca2ebc507823505ba31fa02ec51d0f02014428e80c701622a1c82885951e6e017429585bf28324c8c8e9879b23b641248e2405d829e01745cc8bb9153e284202ed2b51ee201745d04a878002031c028851d0b2a3cdc32f9067299a2a1ca3b8ab1829e2a861d291690e3e46f254fc2350e7d1476063805106c21472271c0010cca1a04833947909c62a1ca56827310ba3d64a554a878cca1a0422f9479059e08aa28ec51d17652a163738667150120d641a858c93a318ec472d4f90bea21a6790862a906b3f9c3a548318b2a439228ec51d0fef1edc3fb4785879e2ac46d3899c8a3b031c02894cd096d138e00080cd0176032ca5544b7974a4ad45de43a5973e4ad45db414f94fe4ad4541405d84d23b8456b92b515b50146271878100ba2ec402884e30162031c2b48b490a3a12dc0a78baf2396458c01c83a527262a021d2cee304d20e94862414f8b26117c33094f9175a46f41df849f029e54642e1909711c912de8368baf1df62a0413484b68c8f2a2c5418a5f095f17bc28a8267861e4a7a0a7c66108be164c91d849e8207058c3a2405d89c61e0402884e3018e147402e8b55179a4e4c418405d89c61b8428e878500a202c427180c70c8e26245a7939306b629bc48089f9022a3de40eb91b5046a0b8492e8261029e4c740ca84af078e0f4c35082c104ce017408146478c8e031c9c980508f0b147402884e31df61e145aa8bcd10632a34370892d06b6246a3c2c05101621e1477d8a6f1df219844fc8b53101f08d4134925c8f0b014477d86479b8627441c6451d80a2147406343638bde09a432341d386864e82028c0510f02138a0b6d0970b11014627180c700a22ec45d18bdf256a2eec0b685410a7621a429c416d8b7e5064295902b0386071c2c6856728821b72028c0c706c616cc3c280c706c616fc02880e3968e4ad45a540518162031c1b185b30b7e17142d2880f17322e7494185d10ba6244c0e980e31e7e0f1c28a816d238e20c456b8387061e1b6c15b8daf00a21552407d2b5235a2ed21b1c0c70f7a0d8c3c2cb9716922eac365d5292521161e55891cb17950d8e06387bd0dd619b41b18b4728e22d3a1b1c0c701621bac33687bd1b8605b41b18b9914fe031c29580b106c62e74375866d0b0e1654856899c8b0f161437384490cc63f745d04363879e14ec2a085130d960d8c0b1858d0b0e11242ca838f0ed606344d2416da56a05b23a7c3cf23962d4a271c0b1018e138c2c98bb30e9e1e142d285b30b7e2f3c5de85150a760efc2e884d3093e2f5c78a8a8f06ee20d48a6478586ee2b9c1878bb30b263c54547880f177a145436d8daf17a645349008bd68e9f2f645d98b570a3a2f3c3a785a50b7e2ef42e985d11b4e3cfc0e684d3135a0efc0f0849f21ea02345eb8a8f04d21e123a7cbcf0e9e) (q (ReplayFast.packedGroup 6 0x43841f2805107023d4c7b88141093d0e96645866717860e942f691bd23421e145cc85a50d951f3e1f2805107023da41be81411ea61f3c24fcaa1093d1f3e1bf8f5304a60e047b48141029e2a1c67887cf141a244c7be8b9e8f9f0f3c95882270f9e3972678cad725622b8a000c0011a193386000938c998b00047004cbb800236e2657c0011a5d32a60008f1e994f00046704c9d80023eea3acc0010eb10c76000831c9887000493a4be5800243ca5efc00129512f4600091d889b7000426d4bcd80024ba25e5c00126512f0e000947697830004a034bb9800241325dbc00128a52ec6000910697430004a264b9b80024d625adc001227d2d2e0008f76964b00049974b23800239f258ec00127b92c6e00091ae8e2700043894b1980024df2570c001270d2b06000939495630004995447d800211f2554c00126b92a7e0008f18951700049a14a8980024162542c0012621209e0008826863f000418f4a7f80024bba522c00119e128760009318943300048f2492d80022f9248cc00125d5138600084e0911700048e0485f800244f242ec00122312126000907e906b0004692481780022172406c001217907a600081e8900f000482947f780023fc23f1c0011e95033e00080ce8f5f000477640238002008a3aec0011dc91a8e0008ee6832b065402880e3199a11fe42f8bce832b038c0ca80b100a21a8c3ae8a8f179e2e943db89ad08fe432c8c2812b1b4e11240b1851323362f1a3aec00119160c5c1bf940d0cce3cdc2d185bf0a5650648e986d5070241fc8ed885d0b1a0db4158863b28111a8e028819524c21edc0958bc6896f0db40d143f78d02205c13c86d120d20dbc55486ea832b2ef425b80b10cca1b9c2c980e31df21eba071c0510162038ca3781951f5a2fec1be866d0d020fdc3514755925a26720cac0012856322c1bf8381019e1414a378317292606543aa8bb7292e2e623aac0012856322c1bf8381019e141418b9493032a51bc87086cb0b4a0df495a89131a462b5a392c2431cb91b2e375837d0cda4ad4351ca0d173e52d456b41958d0e18b480a8c9d23ed038e0588051032a0e2c4c4946f10421a8c480835301c51a8e5a383cf0a7f04542a0435380020d4a0cac53f032a02c4028946f07ca26b45d287b71eba1f141a7822f143a1a8c2c786cb0d0e474c1bf882b100d1b2e50e8ae717a618ec3e082431cbd1a8e79b86e7151e4eec8c9457b8d0209e43d186ea8a7f0654058805128de07d42cd8f3710ce1f1485a90e30eb90656058805128de0e2c48e87b7135a04540ea853f032a144c28b8163274a2f1a1c5c59b053a439435143538b6e3eb41c0847d0a0a44ea0e7c001062e50342db837f070233c489d907e816302c45d88b49039e0e2c5d990e1133e2d241a9891487172ec40288bab199a1b2c5cb41cf81622d240e78bb30716438448a438b933e2ec41a9c83f141d073e0588b4900a2073c7b4805117620d4c6e18a8086a7166c1958839141e0b9c1a985b30ea90d4e9d78baf07022e5c1c588671752495c2278915174e3dc43e28ad902820a9c0928da0839f02c45d940c7a5be3d72058c0b1018e2d540e78b4f06a643844c4890103ae04540628b472702174c28985170b4a2d340ca859321d90d4e06381cf16aa01445a78ccd018a2d1a0e7c0c7016220848708901039e262408a8353079e2d1c2cc823321de2d2a1a9c989022a43bc29f8b4b0a2e53945a641cf80a2166c1c5832b01c5031e06381cf016201441a989ab179a318444581150af6045418b8db70ba64e040b185a50a26145c1b786eb0daa2f149c98bf08af72f7c2a04353816243840e7835328d2245c44088b886a7031c0e7820906a60144a68857b0e12259a2bdc8a105164e4c4aa886305ce460c18b87c528e615ec31c8e0f20261e9475f87248af71f1418b8e11190e0a6c6c18ebf06dd0d4e06381cf01620f9428390e106a651a44898917117212c6173929086a70824a68899d134a0f3c26e8e1a839f031c0588051039e26ac42090e1123604541a98599046643bc5dd4353a1c2246c18b89ab1746339c5dd94e506a61fda0e7c0b1018e0144645857b0b323c547788661039e08ce00087e2839f438441a83c707a6073c4698ee30e12134c0edc1cd0bd1073e0e781d5022a1c248778a82839f1efc3dd8967135226847718709250a458c87784b1039e076c339823302263e6a2bdc0b121c2031c2bd899d28d2244a2bdc0c7016243840288317079e15ec41a880d29ca0d4c8e59469135115ee05880c7079e438402888490af6472ca3489188af70c5c2bd48498162014418b884929ca0d4c496d2b1135121261e78f3f134115ee2bd85eb234120fe17383c383aa0e52063c0b100a2031c66683c3179a3da448d883f125a2a3241fcba3029e1fde9588bd4878702c402880c7199a0f9418b837f1ed20e043fb84e7078649841a9c83d0dc21b7431c92010d1e17d49cc86d50cba15641a9862a907b17ec94347f79ed233340a787f7173a244c52c8a0c8fef03149588bca87873dc40a087f7173a2e6456b8913141a04940ee82e71b460f0c6c047f7879e03146d88bb5122e049456f414f8002519c64583170cc609e48688ec902ee1d0408e865a818f0144058859b06560f940638bdf07162eec7b4838112360df45728141029d031e05880510b360cac43380c70cd6) (ReplayFast.packedGroup 6 0x1440ca805508fd06562cb8840800f001c1fc891d069e01440ca89ad165226ac54789ad179e2d5c0ec8d269357199c8e38c3715ce45dc5e341959652167ca6391c721ca2a3c5738d6717ad001e0288733177a0fe448e90dd178e1464594834f032a26b40b585971e6e001c5eb946f1dde2e9202ad4c700a926262659492908320fc4204901808a1d7202ac59f00a923b63e28843829e3cf2420c37f178120fe2dd93cc9043474c0e594fc87f30fe4a348b56800f001c1a743f3869e01442cf90e51e6e1b9c27386650b0d0c46188873c800f1a0432f800707e61bac3d8c8430f450d3e1a787810f611fc61218ddf214a365a3d8c051069e10b41fc891d0fe21ec459447f186ea0d3a3d8c051069e0ddc5738337206e2ef40b1816b273e2f1a1fcc3f913590d3e02883f90fe20d3c41f86dd16aa26244fc86390f6229bc17082350532458c5a38ca516a51ec6370835b12023dc41c0831700a2262441094490f4a1ec41048b4f03ae21042918bcd110f1f7486a4841a59a05046c047b196a61b841ad8f711042165c39987b1044e3c5496694b7169a4a244768b46907f2d5c1a7c34f0dc20d6c41f434f907e1fc47ae863f0f8a0d3c117916321e20dfc3f78bd71b8a2f4a41fc3f9141e20fc02887330b2e26ac42082270b7652dc1fc87f1110e246c0ea8bbb0f621b9c50d8a111f9e2a32508c91b1ee22b940928317178a3c54a2486631746495c03b8bd5089e40c463649ab87f2221c7e0838f03aa22e2443c887135523b62278dba907f031c3f8c7f107f22624028883f1ee22b2c58990dd22ee2d3241fcb570fe31fc4370835b107e0fe4507483f8fe2014486e873307f23dc441f8b2713562b948bb8bc4907f2a8441f8fc11172284419b89e2907f23b441f89f09543260c50bc8a1142e25e23f8c3f915062f645e787f113592a1e2c894d49507014486e87330b2e0fe44d68b29108a2ef45e3851923aa16941134a8182d614647774a5f95b6169c56e47f18fe2323250bc3371341283e1c7838d18c20b9c4ad49a5839648dc1c3499f8a96030c2948527047a08ec011494b8176032c10248d38356010c87c48638b8e033a41cc59f21ba151c2948734850b154c14247fd8ffa20e423a84731a2920e674d84791a2d00460088c4708e611e462247fd9a323a9c23b8e9c8f9f0ddc64f8b188f7f171c6cc47358e6a06a2325d3230c9650622c3c59f21ba151c2a685290a4e0fa42c380430e690e2e348838a8f7745ec06781e91fda038a3c2ca7f01c51d562d385d48e9f167c05281a902ee45eca3387c504762d2a38bcf6104761d7233bc59f00ae48d439e8045239d191e13492548c1f297c541833711a5161e93e83e887f301441fc86d3065a08bc4a5923483cb05840ae81e502851556052930e8a3b4d7c8154107820e4d3224fc3252a6d0fe67b08050866b0cd481543a58d9e1b4c7d0438b97a207a48ee80ce866b070c92843339ec20c46369928e844f327437541958b3e3d840fa85e30e2e06920a7c18328ea1f12093d40d163102c610185e880a301441ba80b081c7166c28e40b181c62d240ca8bab024e02c4028814f199a42b44cf414f941e2eac0a7899f03b2174c36e85a50c5a1bac1be8bad0cda52d456c414f972e283c1c0837f10723da448a928b1502199c0a791f3175e2ea42278edf174e5034067881701320ac413190c4832b049c07180b100a20e2c4cf942b06fe20e41c08a0f019e06545d785ef2a062a041be8ad9285620e43338817178654845d6866d250106565a490e1122a0754a378b97285620e41bf8381019e1a0432f800721ca15ec37595210bb62a04075808f19f1049e5d980e3844e038c09388210162014418b89f9032a19945e18b51255a2d4c323901d0b2619941c0831706fe077ca0683331091065609389f9168e0f3c0ca8a6f230a150411a8538832b049c5a380510162038c11381950f0a0fdc3a74195999a0c440ca91f286232d1c1e7812b1699089e0938b5683bf0dfc340906707ee1bac1c08310832b197c7b74127816206540718227024e50340288381203a164c645837f019e0ccc666866517860c5c0ef83a507f207641c882dd06690fe64d3916912cd0e964aa8a1327063d9c45c433389fa19946458317102e027435e82b520063a4411e904b04910c4618885ca824f038c058819500a2089c666901d0b260e04645866517860dfc09383110b961bac340831703be0ccc90e8335a15a259a199ca1714210c4605d934b1649049e0288ccd203a164c1be8c8b0cca2f0c14583f7024e014418b90ad03bf2f24094cfc921e1049e3df87bb134a26844aa89a710c625e44d485150bda1b6412185a723960f1c1e98333066a15547ed860f0252049c18883f903be19dc7cd422781c602c40ca8051062e0e9411387850f9e127c2df852b23a61b542f58587079e1c7c3fe8bdc8b0f4b44302449f8b461d542c386e7093e369a3e7d4cd0b4643923c2d40d0702322c18b86671e6e205c5e185a30b7e533429594190daa476c9dc836d055e08ec2ff86cba10e1d2a113d40d19160c5c7b49261044e139c1be86810cbe20f43758bc309464cd43d186550d9e41cc3e2800b0cf5089e1c08c8b06fe033c333814f102e02645e182b5045e089c8788b9e844f0f3c11385ed0c09127e36e85a50d4e1baa1d2c0e3032a02c402887cf074a)))) (q (q (ReplayFast.packedGroup 6 0x218a6d3c12500e737040a08073037635c4663814d1c55270e4cc81dd13852f463698da68647462c5e84131864604c2420c665108119de64586768f9f0dd43e7432b8b420caa5e9d19517a5096e0e1825a9c53165486b4cb98b3e015a22dc59308b5313e07b907486d3007c627407d80fe01f21a4c369197104261a481088243149c972404d809a0482436c86d1d61129604d84a49983012c6604e1b8386450a23ac32328b9036623a80d8958b00348a84649906e1924562497792ee075c5674e11a71e04fa3a2c5b71f62071c9cb45878b2614ac2df85870e89380e75d8e890d3a3b0a700c6d32a364e926fdc1e90349247e1e683cb123d37cea2492ba9bdf102c29190729bcb1a5458c4dd99b4243a26e6c0a1008d36fea2d87fa9507136c5414dbb97920cb25e6c1491b81206640c852b179936e604d81e09b6f1b4c9728da69b6314942d98f9f2749369e7c8831e9b4b37e46b88e2b0ef2331a5b4c38106fe21225b3cb6916cd36861f08d998eba1cf26c9c5c71631360e2d391ac87af17dc20283d70a624f5a188c59f0622015c9b581fb26ce2e7c373942d1fad35ee0d4930b19892f462d98dad0dd61a5c5e8430b854a0c2a351c021076a1a8a6a7c13f0a521cf26a3c40b17820ca2697c40b0a561efc3a285bf0b26159c9dc813b003e11a2696c9d505c627f2693c5b70732179a692c6970c4934661008a6099e313b46788cfe9a2f08040b04d1589da140458c4d0d89824de267fd0cd1f5933c6280840b0b6e3eb48068564988b0c5c6224ced8da61c44a7f4c9d87c21532630c5c90dd5025e11e80970569311e2228447080a0fb2572c66715ca4c0a622c8170536508a48cd40d024e02dc0fb891897cb1f8c35f45c18b8216fc8154bdd843a2ed25ead51b06512f4e3fd832917930f841ec831e978f1704295880324512f1600f852d20e52f0636993f6977f072c0e38564826b102c09a4bbb86f226a650b86bf072e1f8c11289a8976b0c641964bafa4f21a8a56ec4090b951d9e3b38adc975b0c3c3664b578b1e2d5a5d5cae5055d2ea69188413019a09325d3d0450c512e9607682b082fb03b4858413182fa04c25d1ce6b02ea16cc8154b9f97b640649b34b998d7210a43144b9783fa24625acc94b0bcd2d5e36785b3299e52ca5aad3ab16a300ec0d54b4f899a41ec3754b4d8d22119a5a5c04103552d261d59230968f01bc0ac45e58b6e1792594c5bf214d2c9e05c80cd0a1928363fe8a0c963f45247ab850c962726540ea81d9127d2b9685882b095c74d544a8415b82ba53dc0ad4adf90f2310ca3644eb89fa13ac0674adda09e00ec2234adb99be110a56ccf4926252b5e227816b217d2b2e40b86c095430084007823e951f148c2b34a8d83ce16540ba81a48b8314ac2e0422b84561962541c75d0da929be296951094cf07dc0d24a5f870a0e0c50b4a1b8a4a1b5250bc4ef0a06033a50aca9f019e205ca5d4a13a8ea14d2508c31506860ca2507c723000d27e681d8bb089d318a431284cb09d127c6005809f2a09278e3338097047a0aca4d5c6e50d7526a634489a5881218a24d1c4bf292502c63d780b1019d25e60ff8b5a92ab421c22148ed82f25472449c6970d2a033a443ce6109b521a60b588e0908b14b45e646df998e4d6c6b08fc71d3119de18b946721a205dc36f460fa1ce14ac2c3d3470ac115ee111862488ff161c0528838869f16649df433583f646245f2812280a321a485c400780a21e04003405584520a1a028c0071ee201441a7833500aa164479b831703bf48841964055800e438419a8007069e014423f8055281a1b742918f63062e0e040a78921107a1dec443907280ab11fc19a834f00a20c5c1c0857b00aa053c94a865f03bd15ee19a8381069e0144911831708fe165c872867711d911fe19a8007069e014479b8f530b3a15ec23f940d0dba148c18b86d51e9241cc843877a88ff0cd41c08007069e0cd41bf80511ea6094c79b859d0af6495c2cb94c7028211fc3078b4d16a227e45658b53259a2d1c121844f1b25183e10490ad179228545da8adf122e090c0928d7a88ff11fc4d14335800e3dc402890dd00a2001c870884512f226a444983350c1e285c5a691771595224e0288ecb1125183e4d490e1066a285c4aa89a5191a0b7430749a5977e45dc56f4893869e01444bc88451352001c7b18f6b0dca224a19ac59f134a0cd24d4cb1313e248745334845800e3dc442247b18d02197c3d84845869e0144911800721c20d3c02886dd108a16ec2cb8677208217a44d0d1b1070d25564aa8a1302d626824d3c9a523a525e6028834f000e52044bc49838b9640aa4bcc3f3298e199c79b859d12f23dc4449cb59130626744d388931699269e92b898302d6269c370852306b6482c104903715962b7c56b89e315c632340ec9163089e095470149a7a2ee2b7c52f8ced15b5268681b89e2933b1a0437581cb070e0b3c3d14983963e269a4bccb13130642b459048458dba1bac35594ca87e7165c79b4007800e0dd41f9484186023d621f9c34f00a2488c4208a8f07e626b45d2808f15062f3c594800700a210b448e90dd03ae2f1c0b5819687e72a0c1f94841800e0d3c0289481298e0ddc5738b29178e45dc4d6447f933a269c4bc89a9134222844aa844f024a090c6c943f984d23792003c00707f224745ab8845069e) (q (ReplayFast.packedGroup 6 0xca4a8d839f1f6e00b47088c550dc23e2669d88ae82130d5c0844eed9eb2001a56fd19915bd26be24890848697120c9b2402d86ae00b40f5ceed065d05764d78c9880c712441f2402d86ae0cbc1ab834b073e07ac7b9815c804f42cc15d8063004e00b21a5c35728963dcc7ae832906360d2a4d7ce5d084a399a23bc477135d3df624190609e973d2c64c42f39932398c2118e6680c7037412c82f31fbe018a39cc3570e720cba568c0731ae124ee5688f6692670d5c9bf816103d605769c8815c924f24cc49d9187124d3de64e48b431eef45dc60f4f6fa5c20faa1a5d43b06953d9e1c484269eb33b046638d77084a477c76a4073829201ca7abc2591d31228621290451da90f2669d8d63114222941e488a29eab42cc12c8f4b9cba1084731474d81720324103473986ae3bb237ec66f0d410bb664583171975000e06e82bb05da1d3437e873900053cae38180069c233dcc7084f1f897e493278cc4131ad13c0e30c8d689ddb53dc8ae4157a6fe3e1a084c3290212055a775c3e51e2a126c8cb4ee78182379437584cb068d00a6014802719a53b966508cc90c8632f276ec4191ad1324e6498c969da70114197402d805a347a756c34d191620425d7c6cf175d3aaea4984cb0bc132b67568cad084a3a825e8c3db17a1385e375837b1c2d3a961a68a1d0f8a2042729d473065d385e26580589bd751cc6f4d3771b4f52e41964d2f9aee1c8c283849320b92ef66568ead08463a925d9c3bd063d2b9e87f91370dd52b4656887811a5e2ef44d68bb3123a04546d3834d27422b9c0928d309b4f2ecc48e8e53135935760928a429a9f2ff40928af49a5f1e04684834d0c7e47346974d45945a113c5244d2f926e2ff46d38af49a131e049504cf1927230440eb89b8979f25140928b0495a32f3c1ab91a515a23c3c1974bd984d22a925ebc9b716622ffc90491d4979f437c1ab8bd51d562f5c5e791cd18092f5e5eb84df000d2f566868bd497af2f6460b8e1318192f569268eb3073d2e2e022902090bf18ac1a38fc50da60c9a213c42710be2e163c08a7b026a224486a8b53877e2f249c44135826a1e045a9834d14f622445c58b8518552e2e3c08c0b026a1e044a689c903ae04545a983991a892d4e1bb8a7b16a61ccc5a9813514f61e045c5837b0e092e4607b850c971730cc7bf8bf71856137429189c906ea342479a85611686540460f8b1f02d637a25c2cfad0b6e33c4511837b0bce14bc09d8b619e6a2b825a9c377026a1e046058a7b16a62d8253dc1350f02253460a89c919ce302c53d88910b2e1ef41138c1f06ea1694963816b168529ee09a8781129a272460a8ce714f6302a5bacdad16db345457085e896c327244a6837917aa4e0c60f85bf283243049dc4b53939225341bd8bd5270634bc60f4a7b8f02272453d8375168529ee6158c152046437460f49978dd20d1a0f6c357234a0b246d6837b286a2b4209ac99721be27241ab8d5d06520cbc369822f14f627248788c2f026a45040f685a5292a37aa4cbd0df13920d5c4cb8a7b94f630aa4cbcc1506ae27247ae8b43065210b46058515230a2fdc8118bd50212307c8aa815d27263ea242fc427132e217a568c3571a2d29ee10091a5065e2f547db8d1a932f437c1ab92a090bf109c3c0894d13922f5c52d80610c7e331c8f4947300f235c4694832d016e03bc84f93ce90533cbc75946c7879a1804363853a884f109c5c9453f8a0e3aaa213d0e1084e2e4429f8b85138208244148e1706a22b44503945f16c213747138b271c5618c45c58253104920a629f8209138224344cb94c116d914fe2138f7b17163dc429f8b61292e2db43998b8b15a2281c1218b751a9e52746ca453f884e3dc45688f7b17162e444148af10b3229848d8894b10be3c545038253255229ea213d0e1121a3b4c5a98b910a7e2d8426c8a0700c2109c5b68f710e66281c4868b751a9e37047aa94311b79109e1e484268a7f3b4c4cb890d16a63b745b683cd0a7d3b762cc8b911ee23b745ba8d4f1e2a29ec18292e7140d3b762cc8f6a9da72d4c5c88b8509be43845c289c10bad11a61c2858f06fa16cca59816d099211a42c4801f03013b3e5ae83cf16d5170693085c09d93179405491049d8b022475ec08522c91d1633394fa83db427c19441cf8b6e073c05e81ed09fe1d120e7c5b7039e40aa3a2d42b17f616dc1a9902b0e8a50e45df4d059e5a15922d8d09d0b6214ac7f3855e98d3090c68247298bfe2c8a0dad0a118d1040628b91830256498c227856d006e04040da8728942b285c50a487f90fe205c9f880ce8e9f07d42cd90b50e9e069275cc03b02b11d0e18d8ba28583433c7ee90c505821d0a653cca7081240ca1ddc369195e25f465d83bb00451d3e01d92ec88ff517c3a7847e808f0f7c0234eb19c021b525b9c98f087d2d9e5b98b669d4f08ec50e4e9d8bde180491986cc9d374dac6d0823b0f8d2f465e883289d0b361c5e04e7d9b6e0ca255dd21d15760e326dfcdbf065d39960eb8a769cc307544e14e5f927e1374492483785c23a12207c12513ad082e20790728297082c0a588369cab0acc7c482b49ca704546ae4dff8b1e3cda67ac2431bfd2a2e67a8a8b233d1fee19795370ff5179633380b905fe531415744f98b3213e42db94f10bc9040e2c981029c9b166c11944039782100c18f48638b92) (ReplayFast.packedGroup 6 0x1f1405c86d10502442a16ac02d00ea0e2416a94731ca64ddc0f1807926f62ed41ac832d017202dc07780f101e6001c31f824d213e39240318d291d3234ec7d242d58e7200b2039cedb17f2303497e8c2c80c7398c72e841f1ccd00b6013802d00e61e840318397065d018e0398027005a439432f806305aa0e744d586c10d0619fc8ef942109223e6a16ac06300e624cc013802d0cbe2b7c16a891d0d81018e0398933004e00b4872865f00c60e7c4d586c1064a19fc0e98f9d23be486417c8d771172331c7ab8e6c85f301144d7406380e6009c01682fd05f20b541a686810fde197c35c8063000d0b5601680270d0200b4013865f05aa0dd489a42d5a0aa195a039c933004e00b416a80730cbe2122039c2d500e62ed4013802d05fa0e747938781269e1b7a16ac933004e00b40398bb505aa0c9c0e9835926f6445c344921911950c9e013802d00e62ed416a835905fa1b7c3e2934e85ab197c74b839f064e3c9c356934f05a901ce0168027069624ec1ac839d0d02439432f86bd01ee3c1c039863a92770d2c499802d004e197c4248f5d005a009c89a86e10dbd21260de837122bd0d2e01680270d02009c016834b06b23e7432f89d08dbf2bac31d434b8cbe0e7c3568f5d065244d416ac6d10cad01ce32f867f03820d2c35e402d85aa1e040168073176a02be9bd86df015e232a3bac68f0ff10b5603990d8815f2b446634073805a38b46848357015e0e741a68027000e331c74c8d7100e6232c12c8e6d0f82088c3f785f505aa1d3432e886b1e420f946bb43ad85a20a02057c02d1c5a009c684834d06ae0c940038cc71c5635c403988af032634a40208f6d075a1dd432d90710cc602ba3bac5f520963d621d6cf21075a35da207c6570cb2022c3a040fb8dc218fa016c7810c7d009e49d8027005a03ec8f492db176a394c03c8359065a1f1405b830101de427c1438d3b26aa25d207dc0fb07321dd20abc9cd081e22c207dc0270f8a24ec013937b176a445c07d91fd26b621240ab86c10cca0f9438f8ec082af00b449d802701f63abc9bd8bb5222e47f442481d3050e3e8449d802701f64dec5da911723fa001c6bb81570d0e477a424c02701f624ec180800726b6018c391884907ca0eac9078665245e2e62424c7231e423b0438f866504921ae4a1b80a680c71abc35a806302af35dc25f841929fe3e4207dc0270f8a03ec0ab802d004e2ed49bd893b050e1dd41ce88490d12001c4ee935501d2523c053946f0126003c0218f2f1e312126128824d0c3a03243a680071efa51bc42440fb86ea03ea344c6892126323c12c8e388d13393c9518e3081f73d143ba835902ae009c5da937b127618ec0038fb3222e32c41f286650dce1af424d868901f61f3a658c02d1276074c1c48d691e42186435e86e50cca3ed420983a5003e003c65880af1f7748641e44fb5899642027d9c3970ee93e8624a9355065a4864a8d8d3b11313d1601387c5005a1dd449d86b703a6055c0138bb5050e3d14a218f91001e546c7d492191a764d5444c4f458eea0d6431d802726f62ed449d91170d56535c013832c93bb2774708d1cd13a91dd6013832e82af24ec0138bb506ea47f2013c02d28e624ec01381570eea3844192839d1f421afc7a28faba45e283a7d0c1570eea38445d383251f223e6e6bb80069f233d14822491d837a03dc48e82069c23055c757477582ae009c016893b28da199c3ba8f3687cf35cc12c83e69ae735440a48d9490fb001c424c3e51ad1055e013839902ad0b7e6b98ee482af24ec016802710921e0416f81bd1efa384443e86650d4e0ca431d948f07ca1b4c368834702ae001c6558f21267222f495288ba90fb24ec01680270f020b7c0de8f7d10fa1af27bec6b106e1212616f8027005a24ec11d823d0cce1e0431d86e70eea221430c8849064a412c6d5cd69000d21267ae8faa8eeb3c1c07b8f2f0eea14221b8cf0720010b7e1cd8027805a24ec7c883591d5a0c940138fa103a63e7490c837110921afc7a2922f05bd247627887ce909324ec0168f911d5a0d640138fa11f3a074c90c83711092477c48e8d77174f01147b7484992763e840168f911d5a009c7ce81d324320dc41928849174d1c2e6b88e831c56331c6948e6d1d3208640c980290e152e9e49d86e70d523d145d3484992761b948fd4371a8da08ec11e86671e6e21e416b84c306e24cf4158849720c90dc6333838906e62a2427580ed1f650b7e391891c804f0dd40134211a7be3a52013c93b1f4200b47c883591d5a0c947ce81d324320bb479d83890422002c0078045008218ec0038609004e35a479084130492032c0c083c8804f1a6c3559041208a3df47a58027190a328c6378ca1199232f40d782de842324ec0168f9106b23ab41928fa11f3a074c90c82ed042218ec7b78f9b000e029c0578d690c322102108c02d1f220d640e99219123a24ec0168f9106b23ea482086ab1d5a0c947d08f9d03a648641768f6f1e761a6c1c4823f1e8a08448228f7d1e96009c6428ca3189232847728dab18b50bb611d823d0c763eac1b88373047a08ec7da88850d12184c8b9884905da3ba407d829f06dd3ed61b9866707123ea42758fb3a83a0f941e44fab8cce001c99e8eeb05623ea46b4861911093ea604990649f430e5c7c84f9b9ede001ca3a8d692926032c0c08f889f23))) (q (ReplayFast.packedGroup 6 0x1a2438f4335869a009c196835717820c6418d86d10da61f1475690dd0a8e15240c38f090dca361c88b8043056a545c14383990d1234ec57140af8dd21582013c335015e009c1978f0f073e07cc8974335815e009c1ab947300ee01e403a87c5001607dca8240af8f0202ba084cdbd224631ba057c109015e01140138765066a0f6c1f583ab0c421acc00343dba32a2f4219ac7650212009c19a81fb21ea2e7a19ac0af1d5a009c3b2862102120cd477d80451ede001c02285a107b6151c54286cf043648c49078d2e8d671c8c2498ef8815f009c3598cb90212188456280ae8ecb009c084874986960f949e4903b197224042a346b386ae07cc0b04123a582524a084c02702463be408486a997b612649b341098c4224cc0848621004e048c2d08f150d51042619a95190246009c0848ef9093218842d08f1526f6001c0a08d77097e49340ab4123804e0cd4359812317b6130428580ed26cd1ace19a85071266188631f8335866a009c31086b319722b442a346b3866a40741f24621866a009c1a5c59f0b420f9219ad37f0eca0d2c01386b30c421b9c19a8007195a1d244d147658d663e6a310c34b0d66188479b86a9954222840034621869a009c1a586b3016a1b9c33280071aee0cb436986d1063218848ef86a9284918866bb8ec10e3e18849ad8fc70d7d1d2633291df20861aa405c8cec8c4318849ad46b38d660d2c79b9041154224a400346b38696009c34d8389016a1e0437390410d661a9c332800701bb35a431d86090c3a1a240ae871f1c8632cc7618e890eca0b0c06e8748821307cc084419d833a48621a5c9dd1236247448b86e515420d2a48dc91b13bb2d2448b80270b423dcc1948f870da21b8431d80071c8a1aac35b89dd0c560e7c20694209693245c01385950b3e0d64192863b1692001c6b486150c321b54843888514252d26013859b0d560d6448b85950dca2d245cc823b06ea166c2d086e5267a4be465a4b998b42166c94d859528ea438c1cc952c9693208431d4917865e245c48dc6e51d5a2e6248bc32f0f02009c372863b000e15146b48619072e1af22a2c32d0da21b4c3e287810c76166c2d085950d561adc94d910d068e166c2d0859f07121874a44868903ee1c7c6b140fb8da21b4c1a34027804e10b46f580fa8853074c08840fb8a8a03ec0228917004e10a42a38527124510a607d80270a8a246c48b859d20764b8c43c946d05fa1254808919681f703ec3e3802681f7009c8c78547004e03ec48b854506b210b4911834d237204fc48d86e5065a001c214872307562d22214c429253612841b893ff24324d6c4654ba9990e31c22a2c0271752246c2a280070a4e22825d4c0fb1d5a245c48d86e5173347ec7764b49a08a48bc35c457b8cfe15ec5754ad18a4e0114491d22307d1246e07d891b064a245c7568359004e248c5688f37004e245c48d892324464b8a568c0450c7616742a193b309c1248e01380fb06b218ec2a680fb1236009c2cb8549122e1b3c49149dd8d56510c31549238d0e385c7ce862a923703ec48d8027231e151c07d83590c76245c0138923069a1b942cb832d0da227745a48ad1285e385a4eec42913b92d267e38adf8c361af2568c6870c55277635589d1a22e18aa4d7c8cb1aba27b2494cd691f6a104a491cda7004d245e003802701f6245c01083591246088410d863f125240ec2ce9231241e48b4391492981f60d6448b863f00422282491c0fb122e246e010800d1d49055e6948e991c92331c6e082931ac2055a450cec11aee228466349179246001a489c91b1226137448b4923804e03ec49489231d5a26bc022875d0e7a151c2ce901b1a5d26be01380fb1252248c75691b9231e26bc907872313a2008c39e83e30a0d274601380fb1252248c4d7920f0e46463c1ed873d0a0d26be07d8923069a26bc007832d0da22ea425049af81f63ab48dc892912460d3401183ab09420cb249dc65d0cd524a607d8ead004e24a416a800b001e152469b854d2a5e141c499c3f3000d24a607d892386b218fa07dc027085a394c07d42f985f2250c26c892281f703ec19742918c763bb207dc0fb004e0bd432f90e50522150c7ae83290da20c6c18c86e117360704a8b863b123b2b7c74b48498eae26cc5968a9917ce1ce6134816b1ae91b8e645881c81f703ec1974683955a29b455a8aa7204625d21f9cec1198e109476a40fb85ea009c91180fb25c60a421a5c34b1f561ae21a5d0451f350bd637092a081f70cbc01382f507e603ec31c86e32a190c9e5de800685eb08ec013842d05ea0bf43338e97037a1d347978207101a03dc15890110d790bd607d823d004e18e4776920f000e1c8c28386690b3a0f6c7548ab085ab1d742a440fb847a08ec013842d01f60b548cc86671d2e1d7456f90eb037a199c3a68f2f040e203407b82b10d7a0d248b942d581f608f411d802705aa0bd433493c90eba1cf407d82d505ea08f433483e90756141c370863f141d0be626b84df12510bd611e86e10c7e4dfc7ae83291ade128415880851b0d0b5601382d50dca46ac2a542d5804e43ac11e823b05aa1b8431f8cad000d0b5601385070b3a4dbc67040fb84760bd407d829126fe0ca412686d116921282148c0272356152207dc2fd01f500b66c28d8f05223362013c027005a01d416a873928e601e45da92db065a) (q (ReplayFast.packedGroup 6 0x1ba42b3416183fa05820e0c1c10a0e000c168863d1eba0ca4404800704720844656423980060b440e0863d0472001a168c00303820ca431f84a10652141c0038cad1da64f246c342398a0e2ef2112c6e92a0e2a3a0e0d37f0381085619486d30abd08467698d8683830704103c301004e0bf4371812683834dfc001839f038207f40138f5d282a049a0e0c37700060e7c0de82070166009c0e08ed31d0a0ca20e0c02700060e7c0de874d0e0a3cbc7d3880d044a4ce43d594e31c8a283206ec2111945000e06e800303821aa477841c181ba000c2d0901d06b218fc0e0839d0dce3bec0039245249a0fcc24e81e0838307041ac80dd0006168480e863f004e3d8c74c8cc71df62e9c1ab834d004e0e247248ac50f8a0cb410a86d31d062f049e282d110d907061ac80dd0006168480e863f1df2001c1f98d77093212fc75981e081bb03741ce800303820d2c46986e68383000c06e81c1073a166c2f485e301f21ad4260850a838303741ac80270006452c11c863f08ed03ee6b88bcd198d037600187490006009c7b180fb123a0d6431f869b01f618ec26c802700063d8c5ed8389073236ac30c86bd110a1b94273800701ba0c94a3a8b4b034a206473540fb804e000c7568e4d004e000c7b1929b069a0e241cc80fb0382410c07683731f0e12ea1b9c003065a1f14817930883833e6c07dc39906e6141c94d800306b2009c820863b0d561ac42ca81c101f6522430a80ed07660c9473881a32a0a5074a9643b38006151428340fb8732000c1ab834d004e03ec1968f870c56487c77a93472682068a1b9c50700060d5c1a68027097a0dcc1e483b3082a3f9c57586530af50f26013834d06ae000c2838f9b06e712f464890410b2a119c784801f20e50cd67c7801f08d908e6756823885db48647c442398602049a096cd4514b5000e1cb83990005034e69994dc80070d340698f8705da08e401383891d9604b4005801f28ea0fac1458007198e3a646b88e6d1c560fcc6bb8259029a420c3048002825b0d5c01380d3069a3e1c176854f1f7248646638e991ae239b47158dc1200e06bc09642ed86b218fc11c83570cca1b9c31d80d3064a009c19a86bd05da1864374852f1f72159219ac3590c7e08e475684d7004d0bc6391903d07e508e61cc8238825b3e5c09642398472009c39983e505e2001c1f980d302fa0d341ab802704723e1c1788ead098a0dcc11d8335064a0e242d885b5268e1ccc1f28d711c56331c0a683c88b6b4efc2da850b01da20a4297811106ea0612414c73307120dd44144335866a51b21b9c3570472034ca3a8fb9221213141a68f87004e1ccc19283890b6220a479e8373029d20a61f28e6b1f75131617880d3004e08e439983e5069a0c947568357098a08ec11e800707e61e343318f0510523ee4796801f21063bd436a48299e36159494390828f1b17d442244c585e2034c0138239069a3e1c1ab947515423ee4262475b8f1a356a262c5b51b8a10540b843358a0a13c45728a8926790bc611c802706b20cd431f4239873220a411c80d3069a0e2417887c1097711dc7158cc71ae23a64736869b029a504a178c357105208e426280d3069a11dc178868710f111de283891c85e34424a3a83e507123e1c79d8fb924320f240e1818106be1c2a11cc39904710bb637291730d790b0e12188a88473131406983251d5a0d5c1ac834d004e0e2431d863f0d363e1c11c83e508ee0a2c11d823d0cce0bb479b88452432168c30986151dea4d1c35e857726824c846b18d3b00fa034438f89ad1e963d540278cc918f2328c65b8c85058612ec178447787ca3e1ca3a8aa11f72486488483c90386060c295950f229e41ca11cc0d3064a3ab411c82e5a76627e211cc0270a460d3406983590c7e3e1c31d84c5064a0d5c2a783891002152c372932d23a245cc30a86bd253624040058025008208f47dc81831e762a3c990800701a2063c11c896100c222ba11cc2390eb60b9464a8c97187a324c23b42e5923603fc17281471f290b9663e8c81190632241728c7a923731ac6338c6d18e60b9463249018c7e148c2a586e50c7645cc35e8f23047e3ea415883752679063e61f8c35084233a46698901031e34d2262c357105213147978fa7123624761f28932898b20a40698325069a009c48d83e5098a1f047368cc71d3253bc76044c58bea1b542bd8baf0a0e15642628ed11d82496c76a83f308e62e7248dc0d3064a0d6448d8026908b39c44228022923718ec31f81c10bea3884668491795f6332c6af475b98a6334c6288c5f18ae316425d83ff0eb6367a480cd3f08423502414c0d3004e1dc619287711be643523b8d2e321a9035606a8f948ecb265c2b344d98cbe19fc35e40d386ae034c013832d06363ee4888433597f618ea069c34d004e0cb41ab8359066a3ab45e0831908e20e2488b868909b2361c02186c10c7e34a46638e991c9239b406982930ee20aec7d146c18cca1b9c24886c1285e1af226cc35906ae0cb41a68319222e1a24003838909b218fc1f98d71198e20a4a8c8e2b213e34746fc44d986b20d5c19a8ead065a0c6c01386650dce3ee426c93970dd226aa359c01f07d5188631f893289b3199431d800709ae3c0c35e44d789fa049a1edc3db09ae137c51543db949e13645124335865a0cd41f286d307120e64a8d93e51ac6) (ReplayFast.packedGroup 6 0x31b6382886d0e7e24a2635c6811225319e59a8b2d256a2cc2632cc1318124ad45fa4c5f9682271c60d917716150c1e1838bf898bb181462cd0f10e31315e5b28b79256a2dc2039c3e5000e141c0394b4d8cb619543499132881f103c5a6865a978f3f9c5e34c5397f230348c38c2098a32d045969497166131061bf84d9019d30f60038507082a54aa61dc52f1e99301e67493d119a52fce57a8bfd066e2cc2572cac914ca2bfc8bf8b0e900716cc40186d315c91816302912b0bda30ba5edd1df1aed2f664cb89b9138a3f6c4de496992d229925eacbef17c63f445f34bd1965a2bb419b8be2979b266c5b28b79162e2f2e5c08a8117252ef64ba89c925a6271a5d7cc3317f2305c4e58c2115022d125d4cb9316ca2de45c4943f17012e9e2dd8386973f0e3c0ee8b5b10d9175e71b85d715692e764cb87089733472c6194b5b98564ac46024b4991fe236c4748d6712992bee67f85b7019640aa572cba3274924766e1891d071d2b8e5a2894f16220cdc60b493992722dc256dc7df0cb92b461f08800958b2a6455c949715492ac60e18184923b247446d4aab8b4235ec0f045c58b8a333a547c0bb09f9244e82f86ea85f30be44894a899a963522024c3b100912836a5880cb29c127e62218f9a8aef15dc37549dd870221724d1c1dd134526b6a489200838f16fc3d581c720551ec634087b10dd5268e0ea896c932f07740ea89c492d329b446d8337154d1b0648886c113350a0e0648283284524e65c7949716c924a66058aa51662359c57a491d83aa25d248bc08f052d1d5e2058bc081872f2406140578dca015a008c917002205243ab491b966e2cc45498b3487fb0ff40a48c3a8d6b1ad44a7450b8a162402069c0d317523172212ce1d1c4e1094642407380e60f2c75d4915871e174c5c445578aae2452480c1bf040a17a2436c86d1659234e8438f25183921e639a80ab016e3e02436caed1532359c5fb485f8bda1832414cc0b17b22cc22a0c0f30a1914e62a085390a7520668f48722879317eca3d83c88e9b301460684dd17c11cbe81b8bff02d626da382cc0b17ee4ad460a43ad8cc241c41d6865487970f2c1e68be08dc7330c2c546c183ae07545c446b59622049460b46a983761c12327c0130651189e589890a8c43458c2ded0f1185d16d64a6893d11fe24ac8bf88da8b6326dc5988aa517c22ffc6a7808f02d633522bdd2170a79159e30390f1079e2fca2a2c939126e4ad449544fd883610fa0f5c1eb21e2304c61385a71835136634892d689af2c144e284c5a2ee306225dc5bf283232bc9dc84650c9e2f2a0f5d0f103d511de9c18aaa88c7458c619445da2c6181c39790f1079e301a1f9cbff29362f821f7cb11139630848bb8b4487d73034a858b108793117483843b3880a0ec456d8626873b118c2de434d938e2524604938318350c9e5fc8c31292e3032183c3cf18190bee2868c4685eb10242fa87868473272c6068c212706253a103c9cb182e2d146169023184107ae2e98c26815f1334855843e804f1b4434886eb098e1972000c001004e07ac1a6835906ae51cc9bb807900ea01dc05c80b701de03c407987c5065a0034005800f02761b4ca82909f03de0a0405780bb000e081c31d841504721afa103c68710824e6c2a493551a76081c4b440af815e07aa103d2a512d507be15682b50cc650f2057c34d06b20d5c000947300f202dc196807700161b44369813b001a02e4126800f0176009c057841520e502be31f80af0c4907ae0f580008007421c2b14001a6fe00040018027040e07bc8cc8918842b0cbc11e8ab0840f07bc01386e30002000c48c41ef80060bd2000d37f0002000c01381ef040e0ecc1cf8203024d081e10381ef8002000c01386e107e607bc7798f870c7e085498a873307ca544a10ac003004e000437083f303de18fc77982fb054e43ac1f2821483df0fcc0008003004e1b8c18391a5073e07bc38283290da61b442b1833b1f0e2a8420a82030dc23b9c5ad9404860f00040018d1700060ca418d83f31f6e1b84164951b07360c1c05b813b18aa346c4574215800e32b428584c31f59000600186e126fe00020e0ce3d0f1900060e08215073a0ecc01380010d82000c1cf832707de049c27e80e904910c9e01381c1042a0e7419383b3991633ac40e4327864e474a1cec207042b070410a839d0002000c194821107650e760448085191620748cb839c87672f54310421580020f240e080031e3e085419482110c41085600480850116405c124400187920704001802707d6000410a83278dd221046c9400187920fac1d98003004e18f41f98001008a08f4003870308ee12ea000c3c907d60ecc0018027064e000425dc39f1e260852000c3c907d60ecc31e83f300060704194831b063208fc3348327000e009c36990730da21c0c775839f06f20d240fe800104290c9e31e832728c24f64375432780060c9a23bd24524990fce001832e87d7002400d80b30182322c40e9415288e18fc1f58f2a8767000c1d98329004e1b4c18d907307e607f409343f389421b441cf86ad10bd0ece00183b28793070400180270b3a40741e4839d06520844920439d99160e7440e43c98382000c1e48c411cf90f262ce901d076718fc2508328873b19a475443738c7e12820e0d37f00061b840e042d18a0e1c7c1ed8eba8473)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c6a029c31b064a0d5c09f80530c6e151424f8567046a2b122b3cd171b1a461c9da449f945a295ca4b8a3887930c6c369832f093e2a843ff908c80270f24009884688bf290c81189608027159ca378033063638040c383c906320a1c2b386d324160c1431b8c87151e2d34009892907de2ef41718cb502d6379a1e4c56700660c643688a2907920eb422f84590ea61e1c3368c8707de4a145a6456798fe159c423cccb1ac6321a2b3cc7f00661b4c9058a29060a18dc641884721ba159c6e58d8e908f211c1ae4c8398fe00cc5148c831a1131fe0198e011c7a2f3468d8b4d1c420b7411a8c7f1c2d004e00980329c7b00cc5148e01190e0fbc6e18b4c9c73294451689611c6f137498e4869982a30ac60589c9168621a460f4e3594a227dc5218a3912c221a45244e318a2a2f8a716c489131e120c21e4e258dfa2e4a710cf79161d335e31b8eae805b08d40168e3504d2335a016cb41159223fc0168b3499af272460a8b0f129a2fdc047812519ad103e2078a509c2f45a45a04e15879e2f8a6cfc2351b3e18126f5c9bd011e2f9a6edca65256e2ae20f5c1eb046a0b8468b938318fe261a6cec9af13be27dc1348d9c9b3f45a438c46fd85c21bf2016c125048600b2019c0330651358e6ae8d631b25159e1178c571b1e3f042b38c0c9b0f21a457f4d7b94ca2bb416e829896cf4eb44a9403396ce35ec1b080329ac70b746b14c6da396296a019c03316ce1ef41ab90dd1b1e361c6c9823518d9364e4ba8a7d215a2ad26c3c03306ae2d9c6bd8d870d0215dc8724d8f948628b495a8a389b0f31c48344d5d9aba25d26c2cb05206e2cfa665cccb13bd35ee0198b670f7a211e1ab894f21ba211c5b88ad5171e2de458b851519d9211e1c788470e7608d41738975191a2ad24a7ca51129e282a6bccad5171e2e5495b8b929aeb0e3c7e0873a9adf42b4616480b8b1e202a6b1cc8d22d2309a3cdca4914a225843cd8a429ac3172c3754d5f8d021e8435c80f9223935764c389811ace2722697cb37166a1e6c59f4d1b9492296c4b08a4313ee2a045164ce1949225844f6917713ed332e52d89ed1ace27da643ca0b14fa45a45c74c839906282c53e899b16ca08d414c82e11729320e1c781d918be25844c38b85a7a626025b3cfc9190d283e39e85970a4e153441f902b281e16e483d843702aa313438d8a0e969b2994536897522ee2ab24a7c9612a4e32322d8cb8113362de458b8b8916ce00522a0cccb1685047608e8b4c81ab2c448bb89ca81633a2c61540a7937a27247fa89b880670ca405880a7065a00cc1b0910921ba0d7406a94750a8226cc4e492b1136d15061cc8d3b06f6060206ad0e50d0233842bb9068806702c4053835d065a43741178001071251d45508637027e37046b880330f3e2e12019c0ff221250a469490271d8200cc7fb8e2b028e06bc0c980d4897b10f422184bd0a8112a6495894f12922514236c66f28e102c60438009010a02cc05e87b910120814038835d18aa346c3c440a786520cb41ae87c1000202c46419475154204fc29a846d19c216c480e84f51aba014c697812b077e029c33284a89a5f30145988bfd204626da029c053127921266978c2a8b631ec469f446da8ea061c09f8aa10f8251bc27f91090f6250a49a4846d0b6a16c46af884925624ed26afc5b100a6461c5fb4a8f94922bfc60d8b37155a307c12182691c9512a62548249072e3892053d00f00822a3c0534d5d89ea41a44c784890ffe10fa6a4cb451842272c35a816b1af1345e8788c0899070ca419680b10c6e51d4550835d0a6a00047918bb10ffe409a0f5c8af11fe23a449e8c8311b5014e5ff8a4915fe306c60789bd0486049402940b186520d7400080b103d6345c9118d3e9a8305ac6ed4d1d9a3a2ad269fc6830b6a34742078d2f1a7e2bfc60d8b37181e0c3c36c94a09a7f34fc8bf8aed1e822f8a69fcac91e822cd2697cb43182a27248118c1e9a3b2cfc60c8c2b22fe2fba68bc1eb06520d74196822f00022e168b18b84881f29245218961204627da0f5cca50f620cb4194835d194a00040588ce1045e51d4550863703d61b94207803d008a409a207c741081d34266088c190a3234220f5c2070c0e0efc2a585130d9e1f7c32e866d1a1207ac678947117ea2bb4596830f0db636ba684cb05184e2cfc676c6d919d30c3c6d74ce186f244ca058c597044e16e42dd83790161336660283cf17dd335653f8248900b113c70a460f8b2a183a0e1c80503863ec2668d1b91bdd333e05e8e4c9997112c7bb89c8996b2cd45368e1305c6001c65a83908e5f1cbc5984ba78d1e500c9008273174d330e8e58b928b1336b42c44cb589e607347634bd197a224aa658cc0d195b0c1c79f4c97a92218925d7cb43129a305419b8b0e96ff26b46e245898b66163c7cf8588923b2f3448e8bae933326649c18b7e992b29fc78e43eb87d6253a5e7cbcf1821324e5a28abf229a30ca5f9cbf3126d32468de8c5e8e5f1cbc57a4c89938e304c60d9023184d211e4238c8921e230c2644d0f1138e2ae461382e31919321e8788c5e99070c3c0b5916a99032a9479f8aa698fb43c41a64c7b9392307c6059383129931ce4358afa98e33e34488c2cf18d51f262cc94f28783021c04280b3017a1f2410283c08f6f266c488811516e11d0e2cd83290e8649921e5c3cb0f6d) (ReplayFast.packedGroup 6 0x199c17e86c10cda147c2a9845f06c20c3222fc19908be2bd458792b115d9117e583845e8aa738d49c98d8e8a3f06640b78053002607ac0b6880905fa1b0433686671de60ce4583844b08bf30bc1218b0c867328b452d92b1147105b6029801302da0ce457a8af9256a154c9c98aec8673004c029816d08be0ce43348f5b0aa50ce60cc833888bf319c9c9856682db05bc22f81eb1012014c0098ef306f608047b387f10a3e16cc2c7816d089221bc37191b70e32472a437cc09236e30323f8cb4110de2b2222fc05302de117a2c8c517147507ae029816f0026164444281eb15ea2be45648b0513021fc49c98d868fe32bd457c8515230a2bb20f5c01302de014c2c888850fe24e4c09481eb130e34bc58b4a0f96862cc49588b2c910b3bcc6ff872f1c422214564898115da2b5c57f4885a5622cb44d9917717cd21a64b08621a2ee29222c8c16f0332014c310845e8aa342a46bc40b197262fdc6158c3301623ef222fc19914b6295c4f689f7148628e42f9830f1fe5014e0b7801308be3cdc33390eb0b22014c40482fd0d8219b4186cb071091014e009845f1e6e164433390eb033205bc0948e2100a617bc186855103d62be47f08afe8aa32d045648b35166e14648dd445f82de004c31b855108be0e2421694c9293a4e843278869160a260458888e91c6e2bb2434c427095221a44e38bf5184e38dc61848698486365c5e786b50cde51c49da47e996822d0c59f8b4508da2cb2327ca5d1c72232a22fc19908be18863108b0b141e2c3a310c64f036b35e40da86208c9f22145a0445f94a21fa463689f708be0efc2c8899e8aa3004c32788090aa1193e0098ef30c6e05bc434864f151e112c5858a0f96222b543378f328c9f283c3274a8f86ba4e846d486b514f628a472d4a7b84a21f049f04a2984863f045c74885968621be95b8b4490d3296c52b8a5d145a17bc337949b21ba2922423c5ef2501154674d8000832f1ebc2f4416f8026198c0cb816f10ea1544833868109c61b043f8c7f110762fbc4d990ad16c920ee1e79185237a145460947f1980a26dc8568b708ecf261c59f90ad162d1b0601680008aa31b040cc801302de065c2a88af515f22c2c28a85ed0c0651f436645518cc621d49c98339861e363c2a883388dc732b460b455198ca17b46d791a11c610ce61878c09180a2ff43a685ed04861744366855106711b06009816f032e4e4c633416f832e05bc2a9c567242a06642a989c719d226022a9c55315f22bfc8118b048aa70664187857b0aa61b046d78c128d83066418790230af5154e1878a51184e304412185ed0c220ce42a991d48af736bc60d4567930e2cdc59a8b3f1662169c2bd85d3031a499a0b7c197002621ac0b788090402314428fc51f08bb117457a4441888224da28fc30f242a1514220918508cb2f9c9c189b2888306646048a391a9e090c19c416f90d6065c0b7872f08820fba22ecb0b292e2bb2220c3ad079e32421d6cb651f8228b2100c00104020d5c8d2837906f61c4c3d785b90bcd05be00983ad02dd0f263688c6b04e6442a1d6c6810cc613fc35e826f85ee31aa0cbc0130cc61904875826f0da60c3490583c90002202421694c9186e00cc31b8199040e0eb42328197097a2be42208b0a87934374137830d0026198c87581290a3e11740f5c45f03d645dc1e4445f88be292228fc19916822cdc59a84418a3236ba094c129167d09be0098663186e004c33190eb0c8206640298001101210b401994c9293a18dc10383ad08ca12f40cb844115f1065e25e819713723d044574197861e12f40b5902319120d9c4378be319e246f46d790f128e2065c1e2851f04dd12f64de893d1c6e2f9a232cc1914a227145828c27179e05ac3f843ad966e2cd459f8d831659014e0298129075a117657c8aff0883408c4c043ad825207ac22f83ad07934f4c4e343ad825245dc0f5428783b21b020f5c9bd02af42b45c04129983227140b58d8480a704a45a040338d0200b61bc837b142e2212013c35d1d5d004e01986d3061a0c6c0098001103a07ac013802d1b6e014c0ab819983322be436b8b0a83331b6436d8c1282af485441d886880a700042c983611eb6162c31b803b8916263c242843c805b0c643688a29075a1c9c31b8e2c804f07ac009881d00661b4c905802702ae014c016835708820de431b8d8f0076372c7c18e40807708bc22e402d86320a1c369920b063604fc2a281990e3600b41928aa10ffe32aa016c235005a362c6a6803b291e37c20ccca51145a277c51c896103ae0662029c033004e004c40e80c30001009e0138d1b0f0e07ac0138013085a34fa013c1eb0026207400080330da6482c18c8a290ea618dc013856700a60f22220c37b297a2e5c58c415783d6004c40e800100660c6c18c86d10da628a4a5386e30c6e263c23280230186055c1ab806d163e3b4c2204157827e12f43b38fe5285254448a48156818748842c880c287932c7c1e445678066004c000881d179252e20f5c013103a000401986d324160c647008dd90ace3464435946f050e18dc547831b030e04fc31b8d4906320a1c0008a7b1b3a07ac6ed4567806638042b38d1b0026207400083190da637643c3cd9f0e372a9454c92b11579159e009881d000200cc18c86d31bb238049058a290ea618dc013805316322b84280839f01e2)) (q (ReplayFast.packedGroup 6 0x14e00a8fc1129d005600981c307de004c0e18ab11f5a4e8c3368305002a2d341708c5f250a2c5c56a899b1702090c0b58dd6802b277c6e18a0a8027004c029801523a61a1c79b81cb00720e1ca0a86c08073199c05c82f7059e2eac15884970d79005606a8203002a014c009939303920fac50780391962305a01cc7050bde180c8e580390462433c1b182670a2a0f3c1f98aec84cf0d8c66c8af517c20c3c16083c504cd0d8e70a8bfc84cf145428d886117c21d3437891ad1f7a51c435285ab0b5238ea103c4b11195080e86e8014814f27dc4c38b3f168a220458b40158026014c06a80a70ace485410182071842272c60b80151859081e90a8207073617bc1b1866904ce20cc33686eb0b4a47542b689810c863b82133cc0f04ce2bfa1cdc9c9182a307c00a8c2a86c748541b2870503da0d8c8f1844f002a2fba1b2cc1f17fe4ac45f342078cc653e490084c706f6172a101c0d5014e159c90a83ef0b623f041cd416990d227b2053c01300a6016406a8169014e0e2421694c9084e081c1018365136605ac5ea4365840e080c2278363138a3b7c4dc436382d63f74336926d0ae1080e25e8c18814f0fbca648363075a080410189bd138a26e42d380a68407080c0b58eef206e3c32101cfc1149108067e08a5a82d3004c0298059051627dc4c38b351686206c59b851902d2532459640d580a6004c779815f01aa462c2c483650002140410141ed936e4ac44d940d58026014c0af8ef301aa485450781ed1ece08049588af507e70c3c16042019de621545f08be7136608049c1892a85831c142f786cd0db62ff48d08be283db0fbc38285ef0e5e46841d640d58026014c779815f07e60a2c0f682c101aa3082160c0531de60b041f9c52516ae3ac21b1c3ad13362f2c5bc42c18026014c0af8ef305822be4225898115fe2a0457642c18026014c0af8597061e0b040008b75112221cc36d8e9c85830c3c16086db14863f045bc42c18b2e3a742a041fd97262e042f786cd0a322de20f6c9f7130e2cd45a1881b166e2cb428c8169889e458c8e58eef046e0f140b482c08393198c34794f90aee1b9a0afcef30bea198c347920129f221d42be87da80b317d4331868f29f2195c1118dc500a218ac215880128be3c22029c01300a6000440e82f500a6004c0e481ed00b220741ab815f0cda07f455f8b4506c630ca02cc0590392014c1f58389084e46345528975154e339c46d43eb94b627b44fb8a43095e28e20f6c1ed0392016490a856707d60e6a0fec66d1bca1a840fe87ec87d71a0c8c68848873729445218961002a29220afc35706f6000437585c30f9e01bc0fe815e83db004c02981c91f1a207400080591a2a07b49d0820315620e6c7b3881d0406485411c83eb0dd616945eb83f312ea203c4c343f3a70224f48ea88fe87d736b43e7866d0dd247842da85ef07e64ac423243a5a7062f9a1cdc9df14b627dc4b089af0e722922101c4fb04060d920e4c0530002016400986090bea1a3c90085a503960de40b682fd0f9e172c90983a50392103c8ce84490afa4fbc36a83471b8a10cc32783eb086e0e5c1cd8c55126e24aca0883cf0ed510de99c83250d11103e140913317690e96000835702c301bc0b042fd8d1e17d417e416d8d1e48042fa80011b5a16cc0618021080a2742029c0590026014c8e9868718e2072ca488aeb070e0b240b689a7199624a414b862f227226ac35f86250c5253fc7f38efd0d9e318ca3a858a852f1b1c003416da3a6072c1c382c918e22bac34385b319c215040b681918c5e480a0b6c007231a2a941e68c8080a70164029816d199606446ba8b948323332c6c989291aea0b844cd8ad5162e2de45c9830f04d214541b38297032214f213dc2691ce505b60298059002617d434789ad16fe18ac31f84050812030c9098d8f02da272c6b78b9482db364c17086a50e9a46d41e783ac818717d4a31875304f64f1400e853480a7004c3de830500a63e34558830d02de05b41708dc3018505be55f8b45139630cc5ca8c2104d205ac16e8de082db3f0453e40c393362c5c5c9816d1701016600980c323a61a1c64f81cb00b200041bc862f13510166061801323a6072c1c380cd00b2004c06191d303960e1c06694910d0e165c0db873d0c4a18bc1d240c3818605bc21b838921ba103c341918d084d10de86e8436896327b44fb8337148510de0b780c3086e0fbc28f800728be34745e684b110d9147e6c982e1046a46d499986a4886f1e6c505416f8026165c0b7801301863e342cb8dad1b622ac4186851f107e503c39e854d20561b3c21b81ff0aa6325ca48863f085618aa2a9c697019e22448c687f48a3f3e346d88ab1061a0c141ae93a1123a517c31f8d491d0e147c1708a6c8a3f352474382e708bf29f45c982e11cdd0c3618289df14b627dc4b09527149205b6134816b1bc1030e009816d01850bd6343862f06f62eea061c5f50d1e3f3417a80010dd60dec06185cb05fb10242638cdb0c55030e0618a1a85eb004c17a8c7115d50bd600981eb8d1e17d44d6862b16fe18fc202842b08122004a318bdd0ea505be000881d16e905b62fa868f240216ec0b68c97070e014c31782cf0dbd05b63478fcd0b2e36b45b6800080a748042dd868f296617d464b89ad070e18fc31582cf080a0bd2009c01302de014c0f5880902da) (q (ReplayFast.packedGroup 6 0x58419a83b722062104336834d0bda07b40b2916908c90ede00a80ad0026049c18080010a06058410883c5050f168c79b878702d1058632f915e815b084400a801306ba1cbc05684f9041204a40b0834d14f60a1c4de8981074f145c676428784120d740b2828719ea0e9a09ac35d156204d20b0c35d162e23fc4c381d9022a34f2056c0a706ba00540098ab10422503423580ad041204a42d181611e6e04d609a8d5c815b029c0098015281a11ac1ae8fad0b6e3ec49d194f1016e08a40568667066a2eac35785e6866b2f7499e40ad956231c40568e21169a09a473b8de31a0e39e42b58dea84532cb45a089f715922cdc5a18243089e395a053c0150cbe31ac34080a705921e8435e84f50c75084600a8013044a2a1c1084225817a02fca0a83868423005400985230e66503411291d30d0e17249f7822906ba0e1c6a380b90592084435e92232641084629186e520aa474431582110a9508a600087e30c5e26ac7b54225802a004c5588523241608a40008f7f07de0cd40e08225084e0edc4b089c722d225d21dbc3b715ca2bb21dbc3b7095e2a6455e8ab907f22ab2257c2350b7a09a48b48bf5183605ac8bc43b7825a292452d83b713bd109e5968b4113ee2b244c38b371686109c53643f98486113c6a043b782d60fe2112c1270002148c36089e32606100c11d86d51876008c1db8224884f023c2278243046a34048848e2e87df00cc3d84229802a488c009873304120d7429180151562029c19a812902c204d44b08b85138d0706114933c82c32c5c5968987166e2d0c0ec8804826b08241438dc902d6055a053c7b118d61a0401c8f36802b004c00a8001014e04d41ab84af0026005400080a702c204d600980150002029c20581350f72204419486d30da21d9209ac013002a0004053840b026a3dfc2c383790f7e0e243ab844b03821724431842707de0fcc0b2918d08cb236c552938315590fce4b0918d12e905960b28a388383102c34786610ff251ac13b81c087df19a43899103013a3f2c99e40a7802a029c1ab8cd6814f004c09a83ef264e029a1f7c6370026005400081351efe527455883f3069a17b423283ef137a260428b885687df05941d382431bbe05ac1f7893c88cb26dc57a8a3922ce2ffa1f9cb4113ee2b244c38b3111fe090c1f7c1151aa507b64b09281130105964659383149104d600a8001002605941f784650efa08e400a801315620fbc000816508160fcc23284b10f7e1d5c5e28467074a04d40f684bba8520cb21d2c5f50d1e336ca0241ed83da12ec8e584bd17c20e9449544bd879e137498e89368977301460c894519b205ac08a8d348963261c59f8b2d1c6e23fa232c00106ae1194257c7b923563fea232c00102c31efc1ab816088973bd42b2837b1ce204ea1f9c5b7078a1ee42b243ef802600540b28001085a37bc6688757045e39c40b3c5eb0c0505960b38327002a004c40483c50c6e059c1f7949d0a9e127c23283f315620d340b2898115ea0e9e57f938311d1059618786d90486377c0b289b7292e26ca0b2c16502d6525c5f341678c6e004c2918a8724162ac40b38c3118422c445a289cb22ce29720b3c01500262a1c5588523241610b440483c50c6e112c2328167161626045768b0515fe05ac26e85ed0d4a377c12a860282cf10b431b8167183625244e38c2703ae05ac6f683991ba5059e31b881e82cb059c0b2816b18322f9c49e84dd0af646f40eb869f0baa0e9c29086750ed216ba232cb411592261c59f8b2d11fe090c0eb84dd0fd239a470384d91721112e55889f712c228b45288a491196075c26e816b1ba637dc0de900087e7029c1bd87ab214a04ec00e800b09750fbe000835702c213642e3833b1a1a1bac511843d14de11120b0c16116310f160008fad0b6e0b5c1bd87af1a4e179c56086a916c10d8e5fb929d1579070e22791b682d3295c4f689f70207296c51c8a4901ab1b642f985171759029e29585bf28320b5c34c833b09924fca00ac015014e004c5888b45139640dc0b1816b0fc2308200ac0a7172a029c00a8013075a30cc5a289cb17f242b461687330386303456b8c20814f005400983ad06c6029c58b8ad51336282c5c9830f231a29f433488331d962dc406a81c7170103560b583670c8642fa053c363002603540538fc113da05a4081903686c7004c00a83ad06c62e4c5b291cb077e0f3c86a8b7086c7004c00a8363014e3f040e38168875b17d434789ad28090d8e7d681c30cda1a3c2a08fdd1e663512100c2e114f903563e48012802b004c00a8b11168a272c5ca903702d630840e1873b071d005600980d5002a2c5c5c78ad5141617b436c830f0d9a06d49938ecb1702145c5b840158026005406a8c730cd20d8c053839b040220cc8b1866f045e1544585439b94ae296c337883286c7004c06a8c73264e029c7e0816881ab03545c78013127246f4160c52310ed099e8dc83f120e503567e0801313da28b44b089f714ae525c51c8a870c41005600a80d504072afc5888b451ace30ca06ac013002a2bec4a780d5171e389453e40d5802a004c57d8d75129d005600a805398622c445a293d314b900560098053264e005458b8b8f15aa2e0418786d901aa07265b885171b5d03567658012802b00544a7801300a64c9c5a682e10719014e00a894f00a62e2453e929d16c9) (ReplayFast.packedGroup 6 0x7ec31b808c82db05b45768aff0026014c02e918715e905b6009805300020aa42dd85b90b4a4624726805d10ce166c0fd82d302da197c37487e303221e1a0b6c01310ce19ac009805303f6166c00091891c9a017415485a512360c3c169816d08820bf411a8aad15262a9a17ec2fd230e2a4c5f142fda1e2306a169ca3914922a4c52142a9a3120a1e68a884a8423004c02981fda3de00020f6c6c9019d07ae7af81f306ae436418d839f2a0a010418541c980a6000420587bf074a2f14233418980023d8c8ca859f211e04b4335899f1b760f8438b412da4020bf49f140d5a4ca49fc05ac041016902b6a3a91b8811b42d481f82a9201e318c1bc825280bb10b418840598dd649bc31181cb15b9014e009805320a20164333829d298e023402e91d3134e072ca068387017e02e416480d480bb01745c0830116c9017602e8a0f015a04065fa93d315d902b60569497161630bc854822f0e7d02b657a93d31811023602980ad0025017652b89ed13ee28e41d38a4880b3004c029905100ba023402c91d3042216944d38f6302022e045b28b7122362e4a080c92910da332c90e8aad22362af202cc01300a6414404680c303da21b457281011ace0162080cb4122d229b2061ca5713ee277c0968ea314b50236009805320a21ec202ccab927a62992029c01300ba014c02c85a122f6023405290f508fe15540d481cd0016007c18d810f02c6062450e86d50bea3ebc1df920d1ff6040419992071985023602c801300a602340618ccb04063f0453e918d172502362d0917b1d9647bc0908db70c7e0cb4a3a873501423ff426d923080b3004c02e80530422023402c81eb039207f45ca8b8116ca2e245b88b9309ba113c1e7847a83fb3f041838b98839317d433181c883d729745168a3914a20f3c6c7876b075a04b202cc08d0026017402982111ec646542cf8059133e0efc05381011f82330a080cb45162230846198c17061e17bc95940a7945a29445248a43287e296a046c08d01860a1c009805d00a60234061886d15ca24a40a2818b014e04041878fc11925030e02985f50d1e26b46e283ad0c5618fc20284090185029e4f689f71b1e277c6b383ad14b5023600980531ec6023458b8ad516f20c3c0f586db03f90236009859f00a6029c0f5838f039a21b40d581a515ca02340b191a7206e29b2053c0a714b908462cd81f5216a06945d1831b065a40fca3a41c98d1e26b4a7c8f090c55040659b81011685014e009821100a62e3c5c08b1715aa0c3c36c82d30391014e02985a1064e02940d481631f820cce4f6903713ed0c9e7e080a68423004c1088b8116ca0b4c180d18716e10b4e5c785ed105a167c643899f04530efc30042118026084424f8fc1064d084610891950b3e267c1df8229237a30c2114cfc1237a295a108c3050c6e040c05382e71d3107b61808b428207297490e8abe814f370c4ef405d80260d74053905104224fa402e91d3134e1efc2e4838701720b2410680d5237e443419440d58d0e035202ec05d0026029c828835d03da29ec169940d08d608a4081845d27a604d4604871902550c0658793d3185d040e52b810313d90b4e5f98bd1242a4612108c01306ba029c828829d065e51d42cd874300821cd20f6d4c70ff5029e02e801306ba029c2d081ed27d208445a4822510e20a1e5c98a0b231a29f2112cc2b156a46345284211814a085400f873483db004c02e80a706ba219c7798f8d253207b41088b9483db0d741c781cd26360596961909a814f004c00a812900ba0d7405393e900e6055c0f6832f042a4d241828c5302ca084658b845f141507b62058bc482cb2e7c5a4415797e62ebc9588bd0814f004c00a8129014e315c00980150252029c6c781571f8222520abc05d002a36b400988670cd6166c094835d042a17dc0ab863f080a089c2dd8a190d2e0b4c31541578bee1a8c36a84a1080a0eac1e58ea082530d743fd8bd3232a167c9478215295e0dca02ec01300ba02b6828899c80bb01741d68014814f333c7d8405d86ba004c02e905120ce197c34087b1042a0f242fd82e90ca90176009833306ba00542fa868f135a37147e6862b0c7e101420482150185009e1038ae306ba0c1441b8968802b18dc01340138026005402e80ad038e029a056d40d282a049c1ab80b7172d029e02e80150026073c05380ad23a61a1c2e48387017e02e4164812902ae44e400381650d8e24a20b2c0391e29055e00a805d015a029c8e98013039e17241c380bf01720b240948ce10b463cdc6ae81650ece055c56a8a65046a35ea0abd17702ad059658284c5167d04a6343940d1d963dac37280d5a9f64d12056c015002601740e780a7025202b4765872f19c238840b289bd130e271c06a898082cb2ac43b3816515aa2bfc0ec851702d647542d294f11ba105968bb8135a7a6306a056c015002601740e780a7050e004c86a83bf1921029e00a8c6b014e0b3c575405d802a004ca0680ad0a5616fca6691d3026a0d841bd94d900ba4ee209ac013038e02b60098015281a02b48e986870b92089409a8001024e1f8c31792ce826b004c00a80ad23a61724343835d070e524405c82c919c204d489c8079267104d60098015015a2fec10891d30b920e1c1678aeb0b463cdc3b3813509ad02b600a80ad282a02b40008211002a004c09383010a06)))) (q (q (ReplayFast.packedGroup 6 0x543cf802c802b014c0168013002a07ac2e04053802600540f5802d222a165402e8f3700a604ac046815500e605a40bc809f047608f4657802309b610149e34179802600540f5802d0b2a017479b8053011a05540b48073262e04ac0a19115248e027c11d823d195e008c26d840502ae079421c8cdf077a18ac2308697019d027e0098015005a165498b81eb00ba04ac0a192471e6e014c046815502d201cc88a832d0da61b4418c809f02db0b24184409fa05607042e182ad019e027c34b8023080a0d1a0b4cd8f141e06640da845c82ab004c00a81eb005a16540fa88030f0642d2095d1150b2a007c18d8179042a4814476408d802600540f5812b00bb00b40098015262e01740a1808d00a605540b491d30d0e31c4a488387059205b435f84e90c5210c40c4c159039a0e3c62b416d82d2055431782970e920f2c4148e7a82d3363c507845d27a631920aac3eb18ae3f0410141359d32080c1738200816b0c1452d89df13ee549c13d408d802600b42ca801521ca014c0468b7f0c7e26b42fa9317222a01740a19247006618ac21983051b1e1a2421b86d5016a04a6a439264816b15fc375408d8c6e0c146c78e99011a1f047368eaf04b2331c0aa8b50811b0cb41978e49067a0954736405d8b2a05e4a2c40338d261a440674015805a004c04681350066004c016808d026a0da42ca8f3702d201740008129002a002400d8085011602cc060885510220fb428687fc802b05a4009802d0b2a023409a836900ba0004094813f1e6e02d400a8dc10d6a03149db4015802600b4046813500ba00540c4869504d60de43098157065a1b4ca6285c50e26033c04c82ac82af08ec11e8325197504a68ca816c80bb0054009802d011a04d42ca8f370252055a00ac169002600b4046813506d204fc2ca8f370c6e0054000880902da370402e80b50d6a03149da41898b2a1bac2e1826b16320e64a16416d933e0f841ec8ea7004505a6016918b0b66004c0b48287000105a6009802d06ba200c1944135802604ae01680ad8cc647ca046c02d0026023405685bf240200ca056c08d005a004c056805302560d745f98bd112d2081c1e782351d3e38fc55094288257165400086e7103a2a341bc866b142e1a1c31794bd17c902b6009802d0b2a05b404690e50bea1a3ca598fcd21ba01cc01386eb015a2f7c2d286250c5607dc1f88433025604d40b486e30312031454c4189846a46b430186c317c505a64a28c1119b2404c7ec413583f62a92095ca2d14ba031452840ad8d1e1bac1bc8cdb0afa1c42046c02d011a02b486e8786816b30ac66c91ca815b004c01685950dce20c4325863702da43742a28dc1276a20ec6a7408d802600b42ca89ed13ee277c187808d0066296c6c78269100249fc0b18366811b004c01685950dce192c86e8d8e80bb12a44a64053a1ba00b2019d3230b7e2f1a016c01300a600b47af81f321b207ac18c92c321ea08fa016c0530002004c01690510b423bec393881d0066023410881350c1202b402e80b5025646345328ab5155a236c7a08aa6826b1efc58c81f71b7104ae4f68d6713bd02d64a68a5b183e223c4468abd185630cc28b823505c204ac29e86030d4a0a541e983c7022617c426a82650d421bbc3b740ad93ee29b48c68b42811b0de41548dad0b7607b2019c01300a600b477d85a10e4e41440fe803300ba023405680b5231a2afa05ad18d1bb502b64ef8a5d25a6295a046cc2f161e0e9c60f405d94722a948c68c0a806727dc1698a6c805b014c000808d005a00cca0a87448067004c029805d011a00cc01680ad016a219409a8854816b000419c80b5026a2bb4427885317ce2fe45f78bf71256145c8e583d31e822f8c3df826b0eae05a43f38fdc82d3102c1bc86090516107422881690dd6169443183970ba2174c068809903a2062433983a30d3a16b468741898d420b6c85b8d2a82d31ba417e4135a56205a45ad40b586f22ffc5f08c0b0bde113c322866d0dd6169405a886303ee02649348570816b48542b640ada98e0622016c01300a601740468033000220240568809016a283c0e181c9026a2fd4576802d17ed04d68c3813483932bd46048c0b005b211c336802c838702d40e18bf515da2fe495b8bf68387283c09a8101256230ac0b4c0c5186504066068c090386302a056c0010b3e2d4c4cf403380ba014c0008033025a0ae40e440338026014c0468663211e01740008809006602d4056810100a601740468001101200cc0b483cf237a309c0628c3082d3014c02e8013011a198c8478001101200cc05680b50c6e24dc57a874d180a3034604830f048651c4336827704a2396c7348b2702d21364375850d07323fbc04c8e0719361c34699416988822bd2056cb45165a031459f408d80a6004c056808d0e360234009805300ba20740568001044a0bd46cf8168826b04d457f4225816a314c112918d06c50bf6205844a85a72d145a086fd168502363d8801300a601740568001011a0724096408d816a02341698a99230e2a92169c23503f6461c8788bf483f71d3492f8c0c82db4404a2c813e816b28b451c9187149102b62cf80ad0e6a02d405b8f8114cd02d60559153016902366108be7155a4a7460c405d80a6000400991891c9a01740b68d8f011a0de46d68d15143216ec425408d80a6004c433829d0b36) (ReplayFast.packedGroup 6 0x29a047d4750702322c2cf808f0cf61d040508eb9035502860f8803315b63d82047c0452469014600980150656004c00a859b062e0cb4028903f0b36031c0fa81aa80a3004c028801480df2a7c5a380ce80a33d743a7835c802b00540098c8b0f8a3e1c037805128de474c343922306fe0e042e584cb227213ac05d862b000e3fe42fb920d1ad101460378013002a023c028409b8d2a2692047c6691de21f1411787a525961e943cd809b0719014600987c51f0e0c5c01694751542087405a86610bea1a3c36a805128be14d2037c0130f8a005418b806f28de023c1fb80b100261f14047829b053e09c400a806f045e488c90a946f07ee199418b8c8b070213ac35e80a11d2209241df853a8143458c605408f802a004c03786650f8a322c016821d1eda19ec05a8045007a357c13e83810c7613ac5b9824880df004c3e28015062e0284037808f01630dbca1181831dd2007c040408f8c6e19a4117829b011e35e474c809b85ce118a047c39b14b901be0098015014219a477886370f8a0c5c645827921a2508c037816306fe17ec04d80f9011e02c4334822f02060ac408082d9171e097456a41038cd2027424680330cb104067ba82b081f3004c00a80a104f20c5ca1190d11dd2411a058c0a7125a10f204dc98f0135029e00384171dda54ac0798ff88143004c3e2802d0c6e2a8433d8045007a409c776408f9472292452188e114a101bea119522802b004c00a8119062e322c3e2823b047a01bc79b91d306fe1d141c081030b461d746f9854880df004c00a81190f4a1f1411e8f87045e3d741ae828b011e029c058812b028a1f1418b8c8b1b5a0e041bf80cf01a207fc05087af00de311a050d215000e0f2ca498e1f1aca0284690802f0326407c08040a78f8a08f411d8c8b0eba15243e2823b047a322c3ae8317150604c46cc81450f4a37cc053841d0a8e1b941bf81350d2a425406780d100de1114621814b01f2039c158414b8f8a0a2c14f829b06da356c625802f0eb6407c4cd94ed0eee31da09ac62915ba1baa047c013002a04643d283170f8a08f41178f5d06ba322c31f808f025604d4058d163016104d66d6838106fe033c3d781ff00de056421f93bd1e5104ae18b8c8b1ffe12ec1d784e08233005400987c50232474c343837f005a20ac79d411980263e1c18b9475154200b410e867b016a371408c863e816b0c5c05a9224823317d434786d528d614d47848c9d0dca53e2081c6670dd22142080c9bd13663bbc4e4401580261f14117801518b2181a050c70702fa1c0a04dc4cd0cb100560098015011f1f1411d822f28ce322c3ae88770c0d00965b2948316e1005601280130f8a026c04780150b45026e18b90e5014200b2047c0130f8a009418b808f1f32210c009808f26961f1432f8681005a47d4a4685050d721bcc04d408f811e00b43e2831701433cf410e80b4802b004c016801319160054012819501423e649a585cb0f8a08743d992388143004c050802c81f748741c7897503b22ad2050c013004a1f1418b821d01423cf405ac283029d02860098c8b0cbe1a043d0827d0d7a0e04029409b954213f431d408f8d02197c3d086bd2a4213c427f89dd0dbd017635e934b1ac1014e50b863a808f2ffc0808be0806b277c4b08a2d2a4e245a013d4df0719009631b80130f8a44243e0822f060a009c0168263004900b618b836f2846053a013c30513be25845169527011e344a012c02513362d945c78ad514fa023c6344025804a2afc5888c3105ba090c728402585ce394414a8a2914c9005696a8013802600b400a9051004a16fc9938027006a3d7c023805c806b004c01685c10049009e0168013004a16fc307402580260054828802d004a009c98b9115008e00d409590f50286052c11d823d09b6008c0ab83d702b5011e88a80011ebe07cc1eb92c3063d00d60298013002a414401a822f2692011a036d4752586078401d84db1ffa026c2048d25019d011e05a916315762e4a01dd4752586078426d8ffd0136224c315403580a6004c00a9051060a00b40138025065a1b4c02a80350c7e04d405a4035a22a0f5c18f80a100da011a013c015005a4e4c0128013002a00b4013803500020f5c1bc881d0b2a00ec36986d1063e4b0ca4381f71dce331201dd47500020f5c1bc83290076171479187ff013e24b45d88446807700ec34a8b19073236e204fc3d70b8a3c8c3ff8f29125a2ec421f4035802600b40128027103a000400a83d706f200d2046cdc11d9a3b441428ed680771bac2e1857f1e861f3a01ac001065a1b4c18f85c5258602841ef892d03ee092422b80ce804b00540169393002a004c012803503e60d5c0b290d8806b004c00a9051190e0c9c081402580a6004c00a802d004e4e8401a93490f82414431b95151542000420e85950dce11c42b48d7100763a0c7368dc11da23a0410c80ff013e41ec766808d01f600942bf903881f73d0c0d484992579027e76b86eb099a0a1476640819e46424201ac013005a005402980272742414431b85950dce11c42b4818b065e0cb419e83492a2a39b47418e490102086402e85c3006a3b442478581035100d66b880351b8203fc0468ecd083640d400783a11d82451c00287150ec2046422980fb29ce3b52046c3a9224e12ca02ec6d30dd6430c983402780260054828802680a7)) (q (ReplayFast.packedGroup 6 0x9cc1278089047a01a465786cf05420a6c7b68331070a3bcc55880d70fbe01f432a86e90d2200cc60e80d11cda35c474c8ed11bf2370476b8ecd01fe0aec25a86f5025d01a601a827300260c5419682a1053608f410e8f6d1ee602249bf86d50bf219442fd8741049e01a43de94ad0412014c375863720f638ac7368d711a523b64766819300dd01a65588428806b004c1be8015043a1d4a00ac01326fe4c6a009c01319160c5c00a8035011e522c194832d00d20dbc0bb837f014e519c11d8bb115524b742969087000602d4804815310c60264a16919705fe3a3c31b8d6925b2001a053c013062e01a41bf8015006a023c19480c71ec649841c08c8b09ce20f405386cf09b2442ca3180cf153e18dc66687df0976196c37292470356156c0a980e70161029e0098c8b062e005401a808f0652031c273883d00d20dfc1b7817729160cb47c3926106be1b5479180a70ffe1d045d88101008240240f084d908ce41a418286370e150446666850680d3005401a808f00260c5c194832d191608740349467053e2aa400f852d0222000a034c0350026005404783170652031c97f832d043a322c03486cf0a5a14bc5918bb11eda00f40808111a01212da080c15903e22a7c431940d1e6a104408140c78b362df48ad4069862e0ca464586d517e23eb497f8f6d096e07c4431940a806b0054009803500d20dd496a94670f8a08ec18b8c8b0fa61b2c011406980260c5c034942306de3ba436a85eb11121f12034c08f006a004c3e2823d062e09d400a8c8b00d24b7442280230d9e04cc1b6811080d3004c18b803504f21f1411e822f04ea00546458c3b0046059c94340358026023ca458069006a1f14117807280d3004c18b806906fe0dbc047948b002a322c1af883d005a14ac0bf93270e22029c7ae87c50ffe4424a6685bf0a560c1431b856120121c2a034c01306fe01a442687c480d3004c00a80c70702322c1bf940d019e3d74111808f006a0c5c13f86810cbe32a437587c528ea08fc5d88069020217d454d80a682031a04375865f00a618ec3e1880702b2157421f40c7802a004c18b836d018e14ac2df858d0daa194c49040c78026040406386e90446005408c85f5280904660098317002a20f413f8c8b06fe031c431808f291600d43e29475047e2ec403481030c6e111c2218c4d1e620562081c63d0161031e00980c702033cec3e240c78446005406380f98bea1a3ca0240c780260c5c00a883d04fe023c64580c70d9e14bc59187c50c6e2ec401e80b1088e110c203914516d203dc0ac40b1800e02c46bb40c78026322c18b8015011e3d7441e836d0daa15842af81332012054c31b87410f8a0114058841d1b4902c68418932811f004c7ae837506b900d600a8013062e322c2db8381006a02c4a3387bd011e0d4c1b785b71f5a09e413a80b50676421c67f861f164502d6682855e816300540098c8b078a4b5201ac0150026322c1e287bd006a073c96a4035802600541c085b7062e00d41b7808f9dd23afc2b04035802600541c0831706fe322c1e285b706da4a3c01a93a90f5e31045b485e71e7a3cd40a88f26806b00540098c8b062e0f147d68bf1251e08cc2cc928706da088c13183050b6e023c6d6868f16d225e479e85e7006a03cc31f8c62811f00540098c8b0466166439985b71f5a0c5c31e91e70aca001c25d952b1aee03cc806401580260dd400a405d9192137445d401580260c5c645801500ba0cb40bd859506de087ca438cbb195e20bc4be8653199a0eea02ec01501624e4c04780b500ba08bc8b18704816b437400a40b1811e005400980b100ba08bc05a8073818e01ca05ac5930702322c2d9837f14fe1782058c08f00ba08bc05a8013002a02c46c780c7a2c603ec5c940b187020c5c43a866b06fe2914405408f802a004c18b80b121a2198c0bf87c5047a023a058c0150f3e02c432f80b5004f315c0138d8e816b0054910805c80a71a043d080530d7902c600a801300ba30dca3a808f1eba0d7401e838102860622047c013062e322ca0087410b06196a039c961141642b4528406f8c16265202ec7c500250146a6f8b95008f537c100401580260c5c645801507020cb4028805d008e414479b806f00e64b52037c01500ba011ca6386671e6e004c8288317065a023c11d94671f0e0e04645836f02c605dc0cf837f00460ac417f8c4508fa01bc26d840d0c5501be0378a17080202c490a844909a216942b78364816348542b9836480e7531c33392ff053601cc03791d30d0e36242e540738cce285c50a868b0d7901be1a5863b07963b02023c01500260c5c196805d0476519c02385a1014a4d5c545879123520dfc7474047802a004c18b832d00ba023c028823b28ce3e1c117838119163d741ae80b100e6011c05a836f02ee44041bf802309b61014315869500dd02d61c092ff1eda02d423a8177153e054465340b58046136c202862b0d2a2a7c0678e1b0345011e0238605079e458c5fb40b18476519c6458a84811f08ec0099467062e322c868817700461d04174945680bb01440098015011e139c1c08c8b0cbe1a046af882106fe18ec50b805c811f004c0288015011e41b4273408f80a2004c7ae835d062e00541c0832d28ea050c2738aa11f0e023c29a84bb014e40e401e80a0814f17d43478dc51e5218aa050c637204e) (q (ReplayFast.packedGroup 6 0x3dcc1a182ec80df05dc012801501f24d24a3a807300264dfc06980f9030e01ba039c52300e640e2037c30d00de463463d414b95364cc201fc085007d039e80794310491035ea398f9a813b008c06b875880df2ab4552806f11b5005604e8015045e004c0128c7d01a728443d5409d804a004c18a91d1150e148c04e832d0442035c06990d507622e6c5d8905b0101034e00980d30049035ea7483850309034e18a832d2892148c54391d126fe43541d88081156253a418e80c7816602fc184916c813b0094009831523a20054110823f00e7011486a406fa70625d2034c17f0da901660379026807f33f463187cc806b006400d85fe804b004c1be803500264dfc18a80e7004a00fc7b98669065a02d4778820900b20d0c9119393015e2ac490c8383070a3e2433482a5013a2c9202cc03501ce1b3c012801326fe0c5401f832d0cd202d4778822f00d21fac02c9163129901660098315007e00d407386cf004a4dfc7b9832d0cd202d4778822f047a08ec02c80690fd6082490c80d7017a055c0ac4069841218dc3018e2b1ae2331c0a685ed0c4d01662ce945f1d521d7201fc02501ce1b3c01a801326fe0c5401f8383221651bc332805923a61a1c03493ed070a44e41258015025e286c22d8593047e483402084a680b3039c01f802500b20054550947506c214d202cc01326fe039c01f802528de08242928d3728be2ac49bb863b1c5635c46fc8cc7031a0534457403f802a08bc01f801326fe00d4073802500b21b3c3f5807280b3004c9bf803f04120c1401280e70d9e00d402c86371c563a644ad80c728aa27049558014818f011c11c405980264dfc01f8209060a00940738035062a14942948d3728be061c9bb863b28fe001c0bc90190e4500fe01280e70d9e00d400983150f7a01643f5803f0fe60cb4550814a807f039c01280130f7a0e149bf859929c216e4367838301ae2ac418a8d3728be4ddc003863f29261c8c24a85dd007e29fa057c017003614d202cc7bd01ce05a4009937f070a00942cc94e10b720c5460e80e70d9e035c3de8ab11a6e517c1f1863b000e01dc39184951dfe124c2ee8383007e3252012c013062a0164196822f1ee600d4073802502b61b3c9bf80c7015e05643da8156815f004c9bf80c704120c5402c80e7004a0cb411d823d0d9e14942948a83030e021405740c780260c5402c832d045e00d4073802502b61b3c9bf87bd070a2ac406b8159065a08ec11e85291506165c04280b30a9a0814780803e80b300d4073802502b61b3c009937f062a031c8e98c39070a035c02c80d3041201a400a8cdf045e442490c8d3b22c622aa034c68723a61894315862f131101660098025018e0e148e9838301ce1b3c9bf852500d204bc02c86e500ae04ae971854c80d3004c01280c7070a1a1c8e9838326fe165c2a680151ee64b8c0348190818f00d4073802502b6004c9bf80c702de082400a910928ea04ac69d8385030104ae1f9870481f751cc09940d381ce1ef40b440c780264dfc01a80e7004a056c2928529030e057c09540af816602f403880d7007f34ec90c8788804b039c367803500264dfc18a80251ee60cb4117823d047600fc05780c71e6e199c2d180b502ae14cc298857519d6234c1f686eb0d5e10fc08140c7841218dc3018e2b0bda2c4c62b40af847608f43678013062a149c29285290eba234c79280b3017a172c03880c722163cdc67586eb0a860b2c0578eec818f08f400983150c6e031c28692bd1be500fe0098315004a0cb411787bd18fa004c07386cf070a035c18a832d047608f47b9828b26fe0cc429385290b2e1d748758f250a9a3cdc81f80b3017e0a9c01f8637040a475c06987210f1d0096009937f02ca05ec073851301f61edc01240fb81f6127a0bdc16500264dfc07386cf006a1494294817b221605dc8848187041234ec2da8bd9133505fe116875c82f7039c2928529030e004c9bf8165041200d4182863702ee44240bc407d807a01f20bcce991ae23a0c6fc8e2b1a5234eca84828f134625920bbc1b1002505960738013062a1ef40bb8165065905de2cb854d077e2a4400a416f8f7a039c0af8169802a05965508a1282bf004c07386cf070a00d49bf859729c215f48c8866b21d50166343862f00b1056e900857d233905668b18c7a82570c144a785b5175205bc5ce812a82ab3ffc0244153870624b20a5c7bd070a0e0c6d68ef308de08fc0048041008a33520a1d219010a34ec3c4413582ce1b52099c0070c7e2282098c62f1e32001a097c0a70b960c0c0608b24825729f44cb85d68233297c21f40b5a01e02d2081c077052104061d883ed001a17fa073c013062a1b542f588890029031e00983150c6e01f42218102816b3ce415840b1876212ea053c0b72495023e5938e8e80fb51cc037c071017603cc60e843c80d34d4c3bf87f70bd100fe01f8f17276100d6009837d00260c54196821d267a00d40098315065a0a8411e821d1eda02249bf80690d9e01bc0af868f29f208241dc8023021e042c69d88af2432337c03b8dc5086618aa037c03504e6004c18a832d05420a6c044806f070a014a037c013062a00d4196821d04e6093c11e80690d9e0a6c7b6828b26fe0cc431b806f041238ac7368d711a523a644ad871d04b2370466380d7016e01c2037c013062a00d431b832d043a) (ReplayFast.packedGroup 6 0x311c30a843e807f004c00a80350032009c0bb803f238e01247ff801f01f6014c11d838500de01cc37286eb267a172c26080b5099610fa039c177002600548e3801900920c541c2822f06ee48f4087813480df0064096803480a73dcc11d823d06ee471c18a86950d2e1a3c9ea806f00a602dc03882fa80a73ffc11e80cf0132014c3729197016a023c6234053a47a50b40878ff700a501be34b869522e6043c1c2923d019e02640d18f0b232d012600a80131ee6009c11d823d06ee006401a91c7062a136c0118bb1210e01bc9fa86950d2e1a3c9ea804880df421c1d980d6809318fc02486e5016a10fc7f18ba50a1901260638735016e403c048403f804e05dc11d823d150a0052013c019006a004c00a91c7062a4dfc01f81df0092009c1c1838503622a84a148aa10b2a069ca5e80cf0d0e474c0948b550afe40e45a58f5101ee04c435f404981a6004a013c013007e0c540ef937f004d00fe0098015007e471c00c808726fe02f406a403f806a012402c803f0d0e474ca068013062a4b7400a937f238e3dcc98d809d06860d04372814b258a47ec367877b0ac50166009937f238e002c2979039263500fe00c801326fe00d40248015238e3dcc98d8e6b007e1bac2d28341280a136c02081a3039a245201fc66d006a0124009937f238e4c6c18a92dd0f7e119c1d2822f007d0126009937f003200d400a91c700920e0c8e98385014e04bc10686e5237e3e0400580ab03550126024801326fe471ca3a931a8093004c9bf8015238e4c6c18a8049003200d455094290a6a03ec81c87ff0082014c37580a7070a0834a824053a2e6425422140498b3e0cb4a3a809c8033004c1be8019002a166c01a8dad00260e0c1c2917b1431006601a8dad00260e0c1c28015009205dca3a8019010e3e0453f83228033166ca438f47047e0064067404990ce166c0d88073154251d4037866b23a62fec2d985351cd6521c81c403580260df400a80350b42014c0bb8013238e4dfc02480590476029487a81a90372083405c80f5051246a202cc04900264dfc00a803520a218dc2d0805302ee471c18a8aa128ea020402c807d0a5602361c280c680fb0e1429a85690b4248f409e857f090e11c437583830d32133405d84c3011a2aac95e881880b30e149b1923c8093004c01a8015070a16848bd83830f0900d6009801502ee014c02c8383238e00d400e80170016007c56c9475070a4cf4a638667016a3ffc0818a17087e41ec840841a806b004c9bf801502ee014c02c807d0706471c18a80ad0dca16542cf80c3047a08ec99e80b5006a01241c2940d1cd6035440b92fb019d01264698049209627e201ac013002a471c05686e502ee030c029805904764cf405a823d0b3e16549bf807d07060c5431d8049070a39ac01a86cf0eb2035604280b3260900d636a8081006a04048438a17087d012646980d50daa0124057811881ab00d4080811881870054056859f0b2a014c3c380c2815b004c9bf801502ee014c02c807d238e0c5479b86e7025202745508175297a488404084bb16aa15fc29586eb183a1a9c4fc40a1942e111a03ec315070a0a7455094750102166c8bd8129013a15fc41340598c6e014c0bb8013002a471c9bf80ad047a08ec03e86e50b2a167c99e80b51d7a01647a48177047608f4009831500462ec484389f880fb05dc056823b047a004c9bf80a10c6e014c00a91c7034e01f41b48f4901aa016203ec0150026471c050937f034e05dc056823b047a18dc18a80231762421c17480f9264601f44fc40f9802a004c8e380a126fe069c056817704760c545d8823d0046421c31b8735201e27e2063cf81247902b600a805302ee08bc056859f18b902b602991c88143014c0bb8013002a0c542cd88670cd608f411d903f0b3645ec0d480a11cd6007c087808081432d5c65d405380260df40bb8015002602841c1905121ca197c83386810b2a0e143758053226a1e8a050c01520da005405080ad00264dfc05080c702ee08ec11e8637045e03540b3805982ee004c8e383150eb20554081805900fa255206ac177047608f400a91951509028600a801302ee01cc9bf8637238e0c54550947501aa165488a9221025212ec0ba8b5501424d441ce8741187a2d2c10680f7088d0356009801502ee51d41178315013a1b940b3811c813b04a439a804110f101ce433886b0cc651d41c2859b22f604a473585b329661a4c1c5406fa8ea166c91087351cd60352028c0512a4d011e6bb86ab1ad100fe23186a1008e549a012c089007d0056009831515ee004c1be801500260d047b9401582ee01bc012801500e61a1c962947323a63cdc2bc80130b7e0ddc5fd8209047a08ec18a92dd1ee602741a1814280e705dc037823d002a0094009831502b6102c03993510b7e455c4434073804a00540ad840b00264dfc0378177047608f407c807302b20c5496e809d0112021405980bf01820c2403882b10cd212ec048415b80264dfc012801500de05dc11d823d062a4b7431f80d31ae20f0404e4159a6fe0c5496e83850b6e0e0c779833508d2027404280b30612465ca7040738026009418a801502ee01bc11e823b25ba4dfc03990dd013901ce0448085016602fc18491971ed501be0bb8025002600549bf806f070a2fec8e98687041216fc0a592c5030a1b3ca3990390082))))) (q (q (q (ReplayFast.packedGroup 6 0x3bcc04c81c101d61b9450685bb070e02e428540eb9caa0abc075816c821b524437540d5800e082418292190d12035448440f3829e22b2065c0691161029e7558d6880af27f44fd92b1140d00560668fe8801b003405e8c8b000245d2006c16f001a015c8288015298e167c09540638a6a020200ac16f001a00041ae805720a20f941929473000e05640af801500c61aac8f980f280af0034192816f00ae488c172800d00ae43740b79223064a51cc3af936b082e001c086815880af0034192912103a6003419294730f8205bc000805704124864003815902be477c35586b71e96024c4ad8f55196632dc66483cd0c1624c2049ce1d1c4610846424057801a0c94a39800102de001c00a8184801b003465c805680d3275c4e68337139d015e0068de9001a369c04990dd1dfe015c3e280cb00020d740b780a70b3a0f8c6db8f15208e1b3c36e86ab0caa52747c68068814f4a6c053902a821b011c07940938002032c006800702de1f146d38057241e1c8c049859d07c63c54823875d021a31c48f5410d858e2b7a049cda7241e437402b87c5000208249d9903b027e061c1289219021a413c0498142821b1f14196810d00863b24a0d8160821b0ad41378e5481971f1c006c00702de0034828815307ca032c0c491df008e35dc820859501e71bac053c0a72641032e0b7800d00020d7482883e502a6001c031c29d0b36219c8288001002a0c6c18b86dd2082032c6b4401582b21ac40af400d800e1f140bd8015201e01e40f1807726ee02e405b80f101e603bc006800b04a60a040c0810726aa018c4b18951048625ba00ac17b000e00041ae816f02fe0052049cf99223d005600082090f8a2ed4196825106361b7409f92190316199480e80150b260434049849b092234ec09c82f30586226a049c001023235a421b80930271062e36e83e5031a41040c4cae71ad105fe003800106ba05bc000818928de0f9436e81850d6235a20bdc7c5000e00041ae816f1e6e199c0bd8bb5065a1b440c586dd031a2b9c0bf8d6909361224a4c910482ff199c0bf418d87ca168c57394bd1ad24a6ca428508831705bc33380011de60f940c2c1891ad2011c0c24189a1fe10648ef8b58830b3c14375417f81261adc15a417b8cce403c03c82ff056905e632885fe82cb01e4a1883fa81935294064816482a7403c03c81530f8a0cb405b80ef0b2a4c220bbc00b0d65035606a88b682eb0ba4233416f8c7205a600086dd06b9059607a830882bf2f6c0ac40fba6163aca065d0ff0832105c07d85e10196003c43c923c82b702e48314159a8fe35a20abc68902ab22c445b8ee31191054e8078eb500f1053e44c8ee3113d052e344812c825f04bc1c340198412486417c8cbf1cce391c00c8e26825b04b445c41438d1204e209ecc4f0bbe089a09cc8b9117e231463a88968267278409289fe826322cc81b88b4820730d40818423187d04be06585bb021d04b645f88c1117622f428c927a8157166c9d78727015504a6267870e823b232445882e3116d00568ef8419226e005208cd34b0d6e3b72087d0cd0dd5041e6038c3f083e040e67b8dcf19ee33bc69c41018b2e065a07dd0ff131e105c1da858481f3285c32f8bb90d71036600382e709be1a9206bc0d31209035646494f5112d034e1e68538818f334c6a582931aa9030e45d83cf117902be82383e90a9102b622c822a8123141c1f2809105f23aea052c0cd05ae104c315409f8d0231848728039070d00ee34084e324261b3c01d409d87e2217a046c3210119026e3408fac81331e945d34091923e155a047c68f1f59009e013813a811b17f4a4f407d862a2f0201ac317006901ce7b8801280db438400940598b361eea025c04b0f25014e2cd8dfa80a3053c0c2404987122c4a01fc2c9041d00ee3e887ca806b021ca0f402f886a1782013c52f26021b5200cc25712b500569a586bc8027004c1be8019002600548e380270b4200bc9bf81a6805f009c00a802f014a19a400983770b4200648e3931b21ea06a411d81b9041a02e425280f5021e46a4836943c805f00bc02c8013062a0ddc00a80270b4200648e38f73011a4d442df83431e3500be0098377004e00548e3931b005e403c89881e0805f004c7b98341002600548e3802720a20c5401f81df00320ddc98d80350b42041c4768aa100920c141988385070648f40a9802f013e15fc243803b27d610fa017d133031601b404d819b1a52331c6b88e831cda3a64017825907a900ee182860903162e2c01d92af033601447498e8d1a22328c06c8e948093483407d403f80260ddc00a80270b4200648e3931b28ea0232013c019002600548e38027007e165479b8073007e009c0098377006a00548e38f732636055c11e84db0bea0da201fc027003200d40098015007e01241c1940d23a6199c15c838510fe08ec99e80530cce5034431881725f501260138019002600548e3804900e70ddc037c089034e1b9475e4053817a021c8e3937f01a901260098315002a00d4013803f1ec60ddc96e8019238e4c6c11e823b00462114297813926da3fec7949473000e141c178403f804e006401a8013002a471c18a803f23a6531c1c280a70b96512403880c1099613043a28007210a35a201fc019006a004c00a91c7062a00fc004801b016603048ca80af097601c428686d50266) (ReplayFast.packedGroup 6 0x167c4cf4127824e1a0442040cb8bc2166c2f38f7100da1b7437080190196157c2b2852f2011048e7338e9504b232fa065c0cb095a1b8400f852d0ac205440dd833f0275031e1fe80c7151104667118c850846389a088c109021b0d4408341098dc2004a083c35b0059040e9e08eff0bc103e615d8255048d03d6a39815281e71b9415982b5058a1caa075c43926ed03760a289950092075c5c140cd9386075c7308b86811322b4646890e8083004c36e87c500260cbc196835b06363ee402080890da60d64318862d005a001c03e87bf0f561584887861d1cd6172402880d5041a01e42879219019a4b0c9ba89f105f203740528154819b10dc050c8c1116a04c40b5889681130d648b0831e80830c6c369801306b60104105802c808318c420284a0801b003402086330025010633d803d008a00349ce867b0082033410e800d01d64bfc0448f4f0141022604480f321f6068a079c1e703ee03e2050c0f3014219ec01e8045001a471c985888b0a06111a050c0cd25fe19ec020803d008a003404480a081e7033497f867b008200f4022800d011203cc07a80a1834605cc05040f586ba2a7c277844681e73d7406640f18ab21dea075c4e7269100360068012819b0874140913526921a1432f86ba801b19ec02080cd01d6003405c884d2266058407a84b6801b3dc41118001001e087404491f5001a0a049a486850f3900367b884e71ed23d7432f933f001a1af48f38bbf177103ae2cd90e51e75033633d80eb019a166c33e40cd9ee2088c005821d01e20a049a480cd0cbe3be428440f19ee2139c8288f691eba4cfc82193212536003409d856481d719ec02080b901ee12dc89940d9a396458c1df822f0c91035e020903f047d035605c80b7070d032e30c9136815f1fcc79140a5814a234417382dd11b1029e05382e705c229ca053caa305ba2dba052c2e105ba243a04cd087169d024651a8a1f1fea28c2043ca21145e4ac451f4055887e17842658c1c80a3447c01fc2c9016e0c22016c00106ba0064006802d0b3e1cb43738cb91ec206dc91a90dd064a149c294804507d2513c249849d035606a439a8ccd299607e40528129198900b6000835d005a0c9489086dd00020d74006862d005a0c94a3980190e5a014400380871ad200fc08840518c5a51cc0008007010e35a401f85072a32168477c84992056313c0d5403f90ce166c09e90b516960aac889402d82d20064196831b06321b4c0a987c5000200b41a587490dce3bec39392990916127402a873503564c343de820d26aa02e41268689019500b6000835d001a18b400c832d063604fc18c86d102a61f140168f210c3a186401f800700a202641a48d43223e1a240488909254e232204cc4bf0a0e3acc77c849903c1014631690b928a2197433182d1269e1a2201fc00d005a186430e8f2100020d743168019065a0c6c09f81530f8a1cb4304859b000e1ef46d68ba30e6a104c0d2803f01d2003c09e888b0156057406e868900a23bec08e809182120b7c51f812513d10146932828b0e3e04b403b8ec30eda3ada016c00106ba00343168019065a1b4436981530e5a00b40038d690a0e373477c8485176500b6000835d00320cb418d81530f8a1cb42cd80071ad22e8c09e81a4803300041ae86dd00320c94a39800106ba003402882090122001c0169219027e2a54005801f015d00b686e8001041251cc04c804507620fa405794c920ba3294294867b093a124c0168187010e040c4558897231a226204ccf531a6e141c0438d6881230004028820906ba003400c832528e63d4c0038091243204fc0a08a9502ee54647948d68812300041049473045e3d4c0488aa1241a2424043809312b6534c06c80d68123000410494731ea608f482580911e2a19a448480871ad2024ca928497120e0ac487e8e131a762292043c61902450146000801900a2437439e936b0a4e165c02286e707d2124ca648ec7037e19ec8d8802d070d01de6ab8ca10292366a028c00106ba003400c832528e63d4c304800703a61ef46d694930132021c558835f1f0e0dfc1c0924300a2060c0678ee905163bcc0bb8f9322e601dc6b48b1d243243f47a58927014e0afc10c8ee504da3d5439b40a7994239fc2108e7a813336b4a4987bd000e51cc7a98001013251d4550920d0a6a35a48b9903909a61bac0208c4f1a76486407940999b5a524c00394731ea6000411e8ef3209601dc6b4921902fa34ec4528e13114d01de4a580771f16029a03bc94b0bbe524c6b4401980020d7436e87c500020d740068f53065a1b4c3688319063602641048019201e01e403b80b9016e02ec078800f049a07bc0c08e0d081e19b469d935512ce25cc95c896c8033000404c832d063604fc18c86d306ba003400c80011ea64fbc06a401980021f147a9911701d619a4283801881d7000408381c101d5041e34788e481330cb418d86d3001a1f143e38099201e01e40f193772862059405c80b701e203bc37281ef03021dd42078007020e4d544b591cd12e1026600087c50132186c0864099865a0c6c09f86d300020d7400687c51ea645843de8099060a12e408c812b09a604f490c815682571f14000812b0b323b1c0df89a08257000418280070f8e0f943358d690dce186437585db2432052a08cd19d1e42490a04ccdad00020d7418c86d31ea6)) (q (ReplayFast.packedGroup 6 0x8c11d82b481871b943198a1724e22b2a050cf4f0cce503434086eb18c2205c35e9341232e400c488409f997e36f40a48d6c811f165c65c919521ba48d464e8e9b1ec21b74081867b0d9e18cc01786e70dd224ea02ec09f1196030c83e88b3011e017406788c70bde036405040cf813e41b402e40c380ba027c117916320dd023e0678019020a004c3c0805d013e0cac45a88c7018622f47788efb1f1a4a64458811d04d2191c0478e75118a18c4003410590d60172061c09f00ba1e3c896945f1b6e0ca408688ca80bb22ec09680c3118e033c009809f020a050408388bf021a4ad402e88bc820f22ec09680c3118e041c04f4105917604b406188c7013e041445f81079ec64ac445e41059176027c95a8dbf1179030e0678141013e04e433188c5211e030c8de40cf8026027c067859b1e9e439446385ef01c2407445d40e1a386001a067c09f20a203844629159019d038645d8db51e9e001a067c8b3013e1e3c5e1816f0cce231c050c8b109ce359c45a409f8026033c00380a1013e22f41e691cb1c26231c45f94cd0cf22302067cf4f0143004c3c080a112b60e3c45b40a18026038400c809f0712232c45e808f000e3dec462949711763bcc2cc811d02c9023e1e68e13239a46f445f88c7011e231204fc8cb0dc2033c003810d013e3d4c4628f6b1b6a167445d409f819e043429183510dba18e4a5180a1062e489c76590d5013e1f12067c8cb1e9e00647bd88c5019e517c45d405da98e3dec02e88c481c31e0445b40cf8bda180434d80cf058222fa02ec0cf117e0064238866f0e66230c02e869e819f01cc23885ed0dae00643c588c300ba437446085190b4e46f43aa92910d3e180c6d7856d07a2038415e82171fa204140d6844c80e746f41df936a803301cc527810714120454003816912be07640ae88c9041200640bf94c1146d00660838a09019e27ac0ae88c902d201cc1048a4f12be076408a8a4100324e846be417f8a46411c1ed85071c4d05a60838a0914ba05a4464835b022a001c039817f28ca16840d281e100ea4cda0bfc3db0a7d05a60398a4f020e21c4504411580e6041c50480cf13d629740ae817f02d23dec36e81151efe29545238a370db2145c0c08ccd19d227d20c0c15d119205fc52e80cf020e28240b48f7f146e1b7408a8a470a2e4e044af417f80e62974083815d1412293c46481dd019e27ac9d08a41024a0cdc4fa817f07020c5c6c086dd04124c2c10693ab0c62333460e80f7016210fa0bfc1071412033c4f5815d119201cc5278a41066e27d41c08125274207746c0930b21ba172c8c08a4682bb438452e41078f022972067cf7114b901ce00980cf00da01cc3f2812d14120574083817f0b321f940968a0900e627ac03688c902ba29040838af11ef6298427985a50b76081469180ef146e36dc1ee8054819f1ef452387e5025a2824036815d14821464083895f145606047bd8a550bda468451b8597044e16942dc85bb23aa27d418b837f032e1ebc06780ef045201520c0c06d00e61f940968a0902ba041c0bfc0190dc105767d686e10dba055c2db816902ba032a0bdc1490ee5049e833812682ef12fc7e140e781d6039a0b9c7bd1cd500e616b8038800714b4001416d862a100a083c1090fca05b40098e4d148227ac2cd835b020e232411383370b7616e44fa837f03d2065a0b6c351002505a67a78a2b1ef629542f68169149e1ccc8d08a3682d33d3c7bd8a550bda28ac8d08a371ec642b44af411591921ef42df85c129461d2c527820912be28dc217811509c903e67b194c7020e1fea015c02b0df203e20a9c6e90396447c35d4145a6820ac208ec0a50239027e64593b31741000600980010f022c52000c389167e27cc0b68f4f00263dc44f98001013e3d4c0b6409f813e2b0c59c89f3028a090c1ac8152813f2ce436e809f165618cc6da8b20813f027c5908665102a53ec56189f3167e027c59086650c66208c59c409f93e62cfc04f8a69046a3d4c0b4409f93e6027c59d94c9239a052a04fcac320a22cfc0b78b390db2090c2f68611161a19b47b28b2100020fd45998169046a027c534416f8c5a197c33f933f284e1aea0b6cb151f822cf20a2cb3d162a0b9c59c810906b623dc8b4814514d205b477d8985072105160a2816f167a2c541738ac3166604940a28b39048652749d080511b2105be47b8b15158627cc2918f63130a05cc59c86d9048605bc7a78b2102d208bc1338cdc82e73d4c0b7cb15167a481c4f9416d9656052ca4b8b3882d32b0c59c824304be018459f90e111ed031e4ea80c71179059635284d303b60e520b0c15f0dba1bac81585e30d560d3a0afc5dd29e105760ae8fb90216007c256855e82bb15949cb86190f4d055e2cc8232829f248c906414b825a216c0a78a9d02ba300c3338013178630040a5822f02ad03c607886ea82bb2dac7e08a3282b31b740094157a1e230020aacf4f0025054e53d8e58829f30140a7878116d505467a78000829f004c6e18c030dba0a2c316921b1801052e51987c5165e4f4c0398aee82872f0ca4e4141916222dc6e188c88107020c25584730ec504fe8df86e6827724bc0ec88a48273004c331920127fa1a3c3d28e331ee2350c06a885c8263086c1a287ef1f0a1f0405f8617108a4ef436a412d8f02004a095c1bd0419033606694d28253) (q (ReplayFast.packedGroup 6 0x4b743df861901e1011e03e832c8077004c37083591ee2139c1c3403980261b8490c832d06363ee2018c0130dba000c31c803900261b841ac8f71005a000c3df800700620104104802d064a51cc023912100761094a92850f01721fbc6428e0f04b23812023cecb0ee100ee11780d3015900c600986dd000e00e4370835904123dc4016854f00060184020832528e600c490c80cd1f724d1c00e8017001614bc3ee8e710f1a04c479491731dea270464c8d69196e33247888cb318f2013c1ff86730ce2034403f86f68073004c370835904123dc402e895b000e0024020803180261b747b886e1005a0c94a3992191f7214bc3ee8f290125002600986dd0c72000e009869b02a204241ad8351000600240ac86330c5a00b4003949d281a011c104803912b600ec02f8e271bfa383c70282bb00e601d49bb8cf91c3a11e40184073823241e4212405f802604241ad8151001205641a88633005a011c104803912b600ec02e800700061a6ca1886ab00e6244c0ad82cf244640146428dfd1c1e382c02f82ef051a3842039c0030f89011e31985b71f5a1aac065403b80260564319800702120d441ad81510d6e01cc8be8119062e026a01cc01302120d6c0a8835102b218b4a4e863300061f14039868901aa01e2012c025113223440ec88d4804b268c732896480370374121897703aa4a0c166400980724144001801302120d441ad8151008e1b9c01d859f0012006c05980bd017e0304645935300e22c6c48980250d5618cc256887c808f004c02386dc8143170473540478cbe1b9401c9051002604241a8835b02a218cc35886a7005a03d407c908910fa1bac27380d501360dac095813e80774144001801302120d441ad815110ce1b9c8f981430b3e1f14196899d0da60c6c7dc81590c6601cc01680f50ac2169421b805d00ae4a0c006c00d144900e600980030cce3cdc084835120a200ec0a887c5065a31ac48983490bca0abc16586dc801b052c9588a4c8007004c084835106b60544192803920a21cb40618155005a51cc04d940d10b203842848fa701da06ac3728bc3001a02840018047000d0036070815500724144009810906a20d6c0168859281a14240768fa7253605442e0800d154251d425190692a590386009810906b60554192809b28e6030c6d54097812e24fa061c109064a030c00940398212004c01c832501870ec47a78045029d00e60708039018605f424b901c8187004c084835b01c200e4807815502120c9406140e182120c94009835b02a23fdc0de820501ee3d3c061c007013635a201cc01300723d3c06140cf83aa075c5ae40c3802604241ad8351268e0c94016809b1b662ac41c09385030500e6084832500260d441ad803906fe0e046458155005a026c0618a4509d6056482090d50e96168a061c109064a004c1ad8155013651cc6d5403980263d3c01c40ad8276241201cc109064a004c1a8835b02a200b4a3980c30136001c6b4818f0dba071c02390d52082168c4898483059e00e483494751f72486445291cd1155026e009810906a20d6c016940d210e3d4c20a40738d5a0b24489403b8cce02e481482f70d1a1af435d85d90c664c82013d195025100862db81bd1dea009c2b24005800a0004009802111fa3d3c039803b11e101ce002800100263d3c00391cd11f6026c05640218042001c002800100e623c406788ef24e646cc31a88f2819f0014000879902ae02b670988f280e700840028001002600ee39981108043001400080131ef623e4010807311e100860098005000201747bd88f90bda525ca8188ef1de6233a002c013004223f400288fb0076001c7bd88f900ba43c495b822f20fa237201dc021254e23f2002c0130dba008447e801300ba001494882e702090016009803b00ba18c447c841d11de17b401088fd0c82004c3cb8795237a43c4a81822f046208dc467907d2726329446e88f511e21b64a5a8511078e19b433a86cd0dd60c4c2d2800508aa15b201dc02111fa4a9c0034021802600844778f4f1ea6001c6da88f880431e640098665178623e401088fb0be60174a8186dd119e18cc79b80070b3a473447840218cca00842e6803b0d021bac0e580cf024e220c1bc80ad0b95033e44e90ad11d5008601088fb20da004c0708f4f000e033c47c8db511dd038600988fd01c2233c08188ef252604163c088ea8207008483688fa81c3033c47c802111f6198c77d908f11de525c47840cf804223ec00992010b4a3d4c47e92bf02050086067802111f1033e07088ef1df6033c46741039ef6001a070c5ef00263dec0704021804223d408188f30a32169c08a8ef711dd040e08a88ef25623d8c47840218c12190400987990b2a00844798b290b7e47fc0878f371e9e233ca61891900ba48744754021820e040c0108799022a23bc5428104820f041c47781159df6233c969905111f9041e6da800715a2041695a88f08207165408188cf1df63cdc477846d11f9040e1458799063e077c47892d3256223f482888ee81b3165c6d0854c819f463402e40c38dc216dc7d6835102c2032a04bc8e3128a25043d4916911aa025c95b8942812f182408480030cda52d2001cf370cce1bac0e580031226447c0a982cf0d7a18cc0a240039e6e1b941bf83170dd6072c061802d187650344318fb9102e025c35e80032682) (ReplayFast.packedGroup 6 0x1c31886e106b200541178017005200cc01a91690052004c36e86e106b2001c318800b002a08bc00b8033006a0b8494e892524d62d7a01ac0130dba1b841ac80070c62002c00a822f002e00a40198035140a4a4c51340359bea0052019c03321e2276a019d0f111ae296453c4029802e004c3708007002a08bc00186dd0c620d6400c802921e22ada014c02922d22e32014c2dd22d249ac4a34017802a08bc009800700061b743188029002e2acc8b48c24802f004c36e86e106b2001c3188015045e00a401982e1002d00ce00986dd000e18c40058015045e00c401990f1155d00ce878860717d20f3c0a58299246a26fa014d0f1149500560188da70052005400986e106b2000c182800b00623dc436e80070c6252743448e890066052c1e78a248067004c7b886dd000e18c4a4e80150dc20d6400183050d12017400c800b006600d44fd81dd0e1100d600986e106b2000c7b886dd000e18c4a4e8015060a1a2400c805d0052002c26e8e95251a00e2019c0c513a500a600a80130dc20d64001830500163dc436e80070c625274344801900520314012c9d305c627ea00dcfb92742157409b902a802f0b9c53b401580261b841ac801b000e1b74807800b006218c47b880031b4e008c01280152742005a012c7c500261b841ac900f0036008c00a80130dc20d64001811d0036403c7b893a1006600640668073004a0b740b18a63206e29aa019c0131ee24e8437083590006001c08e801b0dba10ec182800b006600dc034804b005100ce17082e714ee03145384025823a0064066807305ba38644b940238f8a004c37083591ee206ac0d1851d065a16540e2910c803706f49d54017860a082401f80650d4a0e3472f8903292e241200ac00700261b742198046801700c400980070dc200547dc831b1f7e004c36e86311ee24e843708fb9063630ec330852f0daa04dc00f800b002e4d1c1ac90d1143a40ac2ae801b087e4bc427b892d006653aa00dc66101ce194c05a4015800e004c37083590dba000c00a900f0866039c0458049003619a415881a1043a0c9401e803505d24e14011401b80261b841ac801b00ba000c0528015009200ec02d802480cb02244a14025810208d4130401b8026000c3708359002a012436e8f710076001c807843b0412006c01a81a1007e1f140128069003200dc93b804b85c604cc2e74049a01e0c1478a8f3901e500fe7078da3028e3562012c01b00261b8400386dd002a403c1ac803b04123dc4318949d00060b6401a81a1004a381412a8dfc806b004c37080310dba039c8ff8035201e0d647b88325007a0ba403880b9016e00fc9c98669056211bc13c8982807f08fc33d8221015e160c1c3401b80261b743708f7100760054003843301ce022c01891ff006a0d641048631293a000c3d5807d0aca2f149c285a5065a00f479c8023047600dc00d80a7007e012416e8998809311dc4b9403f85c20b9c4b2938314e9009606682e10049006e707801b1c9d00de104895b1c1e00642e98028806b2004090859d0e4e11ba00ac0130dc20d6401d8209002a486402e4029a4ee276200ac0130dc20d6401d820900623dc436e80070c6252740018015243200a400986e106b2000c0528f1505b21b743188f7105ce242c46f86d904864adc66e93d307e2001421f84972006243200ac0130dc20d6401d82091ee21b740038631293a000c90c80150053033403a40158026001ca2f86e106b200ec104921900fe11c40188f710dba18c4a4e841d0006024c1458ec5009601ec0568015051611c401b88130052340c68f8cd3078e00d201bcc991966316c6378c49006e012200ac0130dc20d64001803f002a4e4c0038f711f6e028c3e2832d02da260a024c1af0e3a046c1218048806b0a2c23880db10261de412b80650df600d46728cfb01fe0a6c6bf8d0a806b3edc051832d006a375203dcc851c0a204c12b8cf91f6e37f2025c2091c1e082490c80ad1b4635647278ca31d1205ec07f83c70486090403d804a8127004c00386e106b200c47b886dd0c6252740018305010208d435086a50cda134c375843f086e02642ac8134810308240128e0e80ff004c3708359007608247b886dd000e18c4330807f2432025a03fc6690cc2004c3708359253200ec10480311ee21b740038631293a000c34483251542020490c80890d4a134c21f86a10132156443d403b8062004c00386e106b23be42d08ccd24a600ec0f0900f243201fc02e403b80261b841ac81bd041a02e401d407f80261b841ac92991df63dc436e8631293a078424c843f0d120c94a3a80a1013101e6344805c80e72ddc1aa8ad28063004c7b886e106b21b740038631006201cc07593a100f248640de930b041a02e4074807f0076000c064949d0126260c489883923e602c4331864d064a4d5421b806881270efc54887c480ff000c6718e29070d00ee77d906d007501e603c87d700ba004c36e80070c621b841ac8fc1121501e600986dd077e001c3188003237a251a03ac8e7104a251a039d45b00261b740758f7100624e8437083590412486402e80070c62527434480131ee21b841ac87c500c3000c0284031800e004c36e842b00fa4e2a003c0130dba000c31c80131ee21b8401680311ec603d41ac86dd00061efc0038041064a448402f8d690a0e03ec6dc850e80bf)))) (q (q (ReplayFast.packedGroup 6 0x560098109000201b436e832d06a20c5c0068359002a057c01c805d0d12004c08490af0db900560098109065a0c5c1a88359000601440848013000201b436e832d0da60d4418d8fb9221e043420e831702e6010418c800d06b217340018015005200ac2388ef31de221ac3a9849d025e10fc15b8b4f0d120e8400c805d0062027c6a88d4d1ad6316c25580de806301dc740809f006a03946968113022e00dc64c8c6f196632f463c804f006500ae00986dd001a1a240098109000201b419686d306a20c6c7dc910f0056005402183bf062e0d643de805d243203a4a7890bb0156169404380910b2214ea015c1090026000403686dd065a0c6418d835100821b4c7dc910f021a00540148085083a0c5c0b9800d06b21ef4001843f169e003c1d084010062166c433805324ca089c15182b7275e1694344801900ba021c02b809100ee3a0404f803b1aa235346ac8d3118b60494015403b8226045c01a82eb006e32646378c8f197a084c255804c806f35cc10c8cc0806b368c0a48ca2806706cc0414031802601b436e800d015203a401c8078805f226c9e988a88053263c5db843e802b0424009800100da0cb4369835106363ee4887810d062e05cc02087bd003600544c791ff0e8e10fa00dc10900260004036835906a2000c2cc8ec710d606a48d8812e802b004c000806d02121b741968319062e1b4c1a8831b1f72443c0138753021a1b44006801b0052545c3728689005e169400a40298026000403681090dba0cb418c83170da60d4418d8fb9221e009c3a98041001a0d64001812f205216943448014804f0c5c18c82ad288a4cf200dc109002601b436e832d06363ee418b8319001a1d4c344805d26aa00444e9401785ce0b7455b9497152d005602e80c726aa273469189d6801b004c0848351000201b4a4e861b1ef63eb4016400180264384000400b800601841bf872a800f0b84538400180261b743708359000e18c40188015002e006c005802700520004006803327a6256c1c74033927e03741c7400d802e002c0148001002600c44008015004e2ac4370835900363dc436e80070c6252745018b8313262dec121816b1bb9002e00d8013000e002c00b80311ee21b74318949d0dc20d640068a0317063b3c392400d802e052c00d800b00261b740038631000600340008033071a4f4c1738c24801b004c36e86e106b2001c318800b002e000c0a5800d006600d449f8c2501ba481a01ac0130dba001c31880310016005c001814b0066006c7b8949d048639741e78fc117d900ce51294971495003618b8017002a002c0098f710066017401a800c8067005c0a5801b0026001c0058003002a1b74318803305ce2fb461294b5256219b433b8c288067006c00b800b0062004c7b886dd000e18c4a4e800300662fb401b8c248067006c00980070016005c00a80311ee21b74318949d0d4219b433b803317d24adc5f54033879e397412192b11845006e00980070016005c36e86311ee22c04574801b292e052a00dc0131ee2000c00b8b030dc20d6456789e705ce238c00a8031004e0f0c4bd4017802a00c40098f710dba001c318949d0dc20d640018017003200cc00d8ad311ce2c2457985ed03ba009c4008029041225fc5588afd158e180c646816b04aa371a00dc033002e005401880130dc20d64001801b126a243c01380cd071d006e0198017002a00c400986dd000e18c43708359000600ec00d838f1719006e00180130dc20d640188015002e00cc01d80190486006a01dc0cd03ba009c5b740338006005c00c800b0062004c7b886dd000e18c4a4e86e106b200cc5698b63171a00de1e787248067005c00580030a6e006401880131ee21b740038631293a0e3c0ee8731128e1c94473401b802a002c01880131ee21b740038631293a1b841ac80031c0a06f406493ab04124a3464c806f087e0f9c019801a802f031400b40358cc645bc3e2827921a202d49a3819c80530054018831719165124014823b05a900a60188da6802f00c400580170026001c36e8631144e00a450f90f1045e369a014c01700ba002c00986e106b227ec0ee80070dba18c45138f7113ca1f643ea8031002a0a2c20e8029048a00d470e83d3078e00dc175803b19821bb464286ff201e025467c403b8dc203f408f8fb91b0100de00986e106b20e344fd403580263dc400589e50dba001c3188a270db21f64018801500060a2c20e86e106b206f406493ab041a4a3406880e9087e0fc401b83d3006a328ca0b8d10806b091436c805d002600d465f869d10bd00de2f68e030cda183201ac6e107a60f1c86d8cc10df603f408f87011f7236f484c8ce48053002c00986e106b227ec0038015051600c47b886dd0c62527420e80031c0a00a472e81bd2756083417583d3193203a40338fd31a05005e7e0801680670dfc1c08317002a002c01880131ee21b740038631293a1b841ac800301924eac985928d101a1a24a33843f200608ec04c90870e5100a670280c91c9d005e062800b00263dc436e80070c621b841ac8b5f159a090c36c8017001600c40098f710dba001c318949d0dc20d640018e05037a03249d5928d1c9e048c21f869d0139005e00986dd000e18c43708359018a002c5af8f71159a090c481949d019e262c0e68d51028e05346ca8c99268e422a00ac0130dba) (q (ReplayFast.packedGroup 5 0x7e00e8109000a0c94009800100da1b743de8019017605d4010801f201e03a490c4021a86203dc90c401f80020424002801300da4dac007801d06b21ef4001801f0042486400881cd0726262a010cff71e7200fa00fc02105ce007a010c9bb1362461c4da401f931626348c38990801f00740848005064a004c000806d0dba1ef402e8019017202dc05d8059001e4864a18900f01d651cc763936b0c62007c36a8ee91a7625644ab83cf0045007e002822f02cd00760848005064a004c000806d0dba0d641a893a11f72042c7d6801d003e1b548b981790901003e000806d00ba006407b80e9000a04247fb80bb0166004c36e83510f7a003c7d681570042538c33683f1285e186400889e5144e1b6442f400f800201b402e801901ee00140848ff70172004c36e80bb016e0164059832506b20d443de810d0c62026421f800f0e7a03647048025843e0352011d1bd12b9003e057800e8037165c2cc84ba8033042400283250026000403686dd06a21ef400c86e50b36165c00d810d274202bc318800f013240b490c843f037a0dc200dc00100321664084801300da1b741a880030b6e1b142f3943102ee1d4490c40198212004c000806d06a20064362915a8033002c0028013000201b408486dd064a0d641a887bd021a4e840578631001e0054a1884ed243206f40af820506fe016200ac5e91fee0152007c045076212ec779823e80170424009800100da1b741ac873326d604341ee8435011e2402002c0050212004c0008733021a01b436e83591972165c0058901086a369a005c013000600043de810906b21b74006800519721ccc086863128be02cc06c859719e6169428080b701720404077831900aa0efc78586890032002c0078165002a254a007c019001e254c0078015940227ec28c91d51dee27bc0468a06801f165c17191cb237a276c8b78a52801746f451e40058026000403681090dba0d641a88003065a1b4c18c831b062e01047dc8173221e043400a843b201e03ac005802700361d4c00780b3017203bc0718023006200a400240238032017401f8d2d004a0f3c6038b66801f0424009800100da1b74196831706a2010418d81730da63ee4887810d002a10ec807801b06b2002c01386d10f7a000c038800f005e17a42f380230dca4e64a8b802b0032017402b803f1a764eb2015c109002600040368015201e0cb418b831b02e600bc011831906a23ee41ac800b004e1d4c001802b006300fc9aa8d3b12e64eb44b2402f802604241ac8351000201b40de94f1040a176c0d4402b802604241a8800100da0cb418d8015201e0c5c002804102e6008c014cd3b005d) (ReplayFast.packedGroup 3 0x5c2003c01300021ef40848005003202ec059806d0dba0074010800b000618e400d801f0022001c8078ff700d617a42f385b7015e08fc8cb825b1a75001e007801d00261b7400680070045004605b80b30e7a0364704821e800f006400e8109000a004c000806d0dba486407480030c721ef419280bb02ea00840078359016210fc00880990b6e33fc78d9457014e005c0038b62803f3ce441a92188037004c084801906b20d4406a400b82120014192801300021b741ac8351003e01141d883e92852006c21a873d001606fc2948e09016600945d8402387ce328a00fc005045e0004036936b003e229445183cf0c0d))) (q (ReplayFast.packedGroup 2 0x4f485a400380260424000806d00120034002822f06b2000c003800b002e0472005c00d000e0004036801302120024005800f000a08bc1a88011002f43c43d689251d36181c1e78930802308bc00889250532235a008c25d22d22332004c009001b00740848005064a004c000806d0dba0d447bd802d00be) (q (ReplayFast.packedGroup 1 0x3400480031de6517c578886b28ea2a842db80628007004c084800100da00240068005064a0d641a887bd000621642cd872d011e02c4057801501ae) (ReplayFast.packedGroup 0 0x21ef40848005064a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35282 : (runProg 6 (evenMask 217) (s35282,get4 s35282 0) p35282).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h50 h52 h54 h61 h64 h74 h84 h90 h94 h95 h108 h114 h123 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3531 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have good : Claims4 f s35282 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4354,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z803,(R Z5119 u84 84),Z803,Z803⟩,⟨Z1792,Z5769,Z1792,Z1792⟩,⟨(R (R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58) u178 178),Z7416,(R (R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58) u178 178),(R (R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4695,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1070,Z5248,Z1070,Z1070⟩,⟨Z1951,Z6786,Z1951,Z1951⟩,⟨(R u127 Z2853 127),(R (R Z7674 u44 44) u108 108),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4826,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1228,Z5489,Z1228,Z1228⟩,⟨Z2074,Z6965,Z2074,Z2074⟩,Z3373⟩,⟨⟨Z646,(R Z4964 u60 60),Z646,Z646⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z5630 u60 60),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨Z2336,(R (R Z7198 u44 44) u108 108),Z2336,Z2336⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4424,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R Z5139 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,(R Z5835 u60 60),Z1822,Z1822⟩,⟨Z2658,Z7469,Z2658,Z2658⟩⟩,⟨⟨Z291,Z4739,Z291,Z291⟩,⟨Z1109,Z5273,Z1109,Z1109⟩,⟨Z1972,(R (R Z6825 u44 44) u108 108),Z1972,Z1972⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R Z7746 u28 28) u52 52),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z497,Z4851,Z497,Z497⟩,⟨(R u121 Z1279 121),Z5525,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2105,(R Z7014 u52 52),Z2105,Z2105⟩,Z3425⟩,⟨⟨Z693,Z4993,Z693,Z693⟩,⟨Z1659,Z5659,Z1659,Z1659⟩,⟨(R u126 Z2394 126),Z7242,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4504,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z919,(R Z5162 u84 84),Z919,Z919⟩,⟨Z1867,Z6720,Z1867,Z1867⟩,⟨Z2719,(R (R Z7529 u28 28) u52 52),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z326 71),(R Z4760 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),Z5419,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2012 71),Z6875,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2930 u128 128),(R (R (R Z7813 u44 44) u52 52) u108 108),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z544,Z4885,Z544,Z544⟩,⟨(R u95 Z1372 95),(R Z5579 u60 60),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R Z7075 u74 74),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,Z3519⟩,⟨⟨(R u71 Z742 71),Z5038,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1713,Z5682,Z1713,Z1713⟩,⟨Z2440,(R (R (R Z7288 u44 44) u52 52) u108 108),Z2440,Z2440⟩,Z4082⟩⟩,⟨⟨⟨Z161,(R Z4581 u60 60),Z161,Z161⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z5218,(R (R (R Z996 u28 28) u52 52) u148 148),(R (R (R Z996 u28 28) u52 52) u148 148)⟩,⟨Z1908,Z6748,Z1908,Z1908⟩,⟨(R u126 Z2806 126),Z7613,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4801,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1195,Z5449,Z1195,Z1195⟩,⟨Z2048,Z6911,Z2048,Z2048⟩,(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨(R (R Z598 u74 74) u108 108),(R (R Z4919 u60 60) u84 84),(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),Z5604,(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R (R Z2238 u108 108) u123 123),(R Z7147 u74 74),(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,Z3670⟩,⟨⟨Z779,(R Z5089 u84 84),Z779,Z779⟩,⟨Z1753,(R Z5715 u60 60),Z1753,Z1753⟩,⟨(R (R Z2501 u108 108) u128 128),Z7332,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,(R Z4174 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4364 u60 60),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z807,(R Z5124 u84 84),Z807,Z807⟩,⟨Z1797,(R Z5781 u60 60),Z1797,Z1797⟩,⟨Z2613,Z7427,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4704 u60 60),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1075,Z5253,Z1075,Z1075⟩,⟨Z1955,Z6792,Z1955,Z1955⟩,⟨Z2857,(R (R Z7708 u44 44) u108 108),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z427 65),Z4831,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1233 u84 84),Z5500,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2078,Z6976,Z2078,Z2078⟩,Z3382⟩,⟨⟨Z651,Z4979,Z651,Z651⟩,⟨Z1606,(R Z5636 u60 60),Z1606,Z1606⟩,⟨(R Z2345 u125 125),Z7204,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3976⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4456,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),(R Z5144 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1845,Z5847,Z1845,Z1845⟩,⟨(R Z2664 u123 123),(R (R Z7483 u44 44) u108 108),(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨Z295,Z4746,Z295,Z295⟩,⟨Z1118,Z5288,Z1118,Z1118⟩,⟨Z1976,Z6838,Z1976,Z1976⟩,⟨Z2907,(R (R (R Z7755 u28 28) u44 44) u108 108),Z2907,Z2907⟩⟩,⟨⟨Z512,Z4856,Z512,Z512⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z5530 u60 60),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R u121 Z2119 121),(R (R (R Z7032 u44 44) u52 52) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3445⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4998,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R u1 Z1672 1),Z5664,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2406,(R (R Z7255 u28 28) u52 52),Z2406,Z2406⟩,Z4024⟩⟩,⟨⟨⟨Z88,Z4522,Z88,Z88⟩,⟨Z940,(R (R Z5170 u60 60) u84 84),Z940,Z940⟩,⟨Z1871,(R (R Z6727 u44 44) u108 108),Z1871,Z1871⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z7562 u44 44) u52 52) u108 108),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4765 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5429 u60 60),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u71 Z2019 71),(R (R Z6880 u44 44) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2946 57),(R Z7825 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z548,(R Z4896 u60 60),Z548,Z548⟩,⟨(R u95 Z1379 95),Z5588,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R (R (R Z2186 u74 74) u108 108) u122 122),(R Z7083 u74 74),(R (R (R Z2186 u74 74) u108 108) u122 122),(R (R (R Z2186 u74 74) u108 108) u122 122)⟩,Z3545⟩,⟨⟨(R u71 Z749 71),(R Z5052 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,Z5688,Z1723,Z1723⟩,⟨(R u127 Z2446 127),(R Z7297 u28 28),(R u127 Z2446 127),(R u127 Z2446 127)⟩,(R Z4116 u60 60)⟩⟩,⟨⟨⟨Z178,Z4602,Z178,Z178⟩,⟨Z1032,Z5228,Z1032,Z1032⟩,⟨Z1920,(R Z6754 u28 28),Z1920,Z1920⟩,⟨(R u126 Z2818 126),(R Z7625 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4811 u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1201,Z5457,Z1201,Z1201⟩,⟨Z2058,Z6924,Z2058,Z2058⟩,(R u127 (R u95 Z3257 95) 127)⟩,⟨⟨Z606,Z4926,Z606,Z606⟩,⟨(R u95 Z1484 95),Z5609,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2295,(R Z7158 u74 74),Z2295,Z2295⟩,Z3752⟩,⟨⟨Z788,(R Z5098 u84 84),Z788,Z788⟩,⟨(R Z1761 u114 114),Z5733,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R (R Z2506 u108 108) u128 128),(R Z7357 u28 28),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,(R (R Z4184 u60 60) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4380,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,(R Z5129 u84 84),Z811,Z811⟩,⟨Z1808,(R Z5800 u60 60),Z1808,Z1808⟩,⟨(R (R Z2637 u52 52) u179 179),(R Z7442 u52 52),(R (R Z2637 u52 52) u179 179),(R (R Z2637 u52 52) u179 179)⟩⟩,⟨⟨Z268,(R Z4716 u60 60),Z268,Z268⟩,⟨Z1082,Z5258,Z1082,Z1082⟩,⟨Z1961,(R Z6804 u52 52),Z1961,Z1961⟩,⟨(R u127 Z2865 127),Z7718,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4836 u60 60),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u57 Z1250 57),(R Z5506 u60 60),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2082,(R (R Z6988 u44 44) u108 108),Z2082,Z2082⟩,Z3388⟩,⟨⟨Z657,Z4983,Z657,Z657⟩,⟨(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),Z5647,(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160)⟩,⟨(R u126 Z2380 126),Z7216,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3982⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4471,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u50 Z868 50),(R Z5149 u84 84),(R u50 Z868 50),(R u50 Z868 50)⟩,⟨Z1851,(R Z5866 u60 60),Z1851,Z1851⟩,⟨Z2700,(R (R Z7497 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z317 7),(R Z4751 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1126 u94 94),Z5294,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1987 7),Z6858,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2916,(R (R Z7799 u44 44) u108 108),Z2916,Z2916⟩⟩,⟨⟨Z520,Z4863,Z520,Z520⟩,⟨Z1341,(R Z5549 u60 60),Z1341,Z1341⟩,⟨(R u121 Z2126 121),(R (R (R Z7049 u44 44) u74 74) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3472⟩,⟨⟨(R u7 Z714 7),Z5009,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),Z5669,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2428,(R (R Z7268 u44 44) u108 108),Z2428,Z2428⟩,Z4038⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4546 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z967 u84 84),(R (R Z5176 u60 60) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1885,(R Z6735 u74 74),Z1885,Z1885⟩,⟨Z2758,(R Z7586 u52 52),Z2758,Z2758⟩⟩,⟨⟨Z334,Z4771,Z334,Z334⟩,⟨(R u71 Z1171 71),Z5439,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2024,(R Z6896 u74 74),Z2024,Z2024⟩,⟨(R u121 Z2962 121),(R (R (R Z7838 u44 44) u52 52) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z578,(R Z4904 u84 84),Z578,Z578⟩,⟨(R u90 Z1424 90),Z5593,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2202,(R (R (R Z7103 u44 44) u74 74) u108 108),Z2202,Z2202⟩,Z3613⟩,⟨⟨Z765,(R Z5061 u84 84),Z765,Z765⟩,⟨(R u50 Z1731 50),Z5698,(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R Z7303 u44 44) u108 108),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4614 u60 60),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1051,Z5236,Z1051,Z1051⟩,⟨Z1924,(R Z6762 u52 52),Z1924,Z1924⟩,⟨Z2828,Z7636,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z366 71),Z4816,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1206,Z5469,Z1206,Z1206⟩,⟨Z2064,(R (R Z6928 u44 44) u108 108),Z2064,Z2064⟩,Z3321⟩,⟨⟨Z620,Z4933,Z620,Z620⟩,⟨(R u95 Z1581 95),(R Z5615 u60 60),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R (R Z7168 u44 44) u52 52) u74 74) u108 108),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3823⟩,⟨⟨Z795,(R Z5103 u84 84),Z795,Z795⟩,⟨Z1765,Z5743,Z1765,Z1765⟩,⟨(R u57 (R u50 Z2516 50) 57),(R (R Z7373 u44 44) u108 108),(R u57 (R u50 Z2516 50) 57),(R u57 (R u50 Z2516 50) 57)⟩,Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4408,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R Z5134 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1816,(R Z5821 u60 60),Z1816,Z1816⟩,⟨Z2645,Z7461,Z2645,Z2645⟩⟩,⟨⟨Z287,Z4734,Z287,Z287⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5266 u60 60),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1966,(R (R Z6814 u44 44) u108 108),Z1966,Z1966⟩,⟨Z2874,(R (R (R Z7728 u44 44) u52 52) u108 108),Z2874,Z2874⟩⟩,⟨⟨(R Z461 u26 26),Z4845,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5521,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u57 Z2095 57),(R Z6996 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3415⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4988,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u95 Z1638 95),Z5654,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u126 Z2388 126),Z7227,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3996⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4476,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z885 u26 26),(R (R Z5155 u60 60) u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1860,Z6716,Z1860,Z1860⟩,⟨(R (R Z2715 u84 84) u114 114),(R (R Z7518 u44 44) u108 108),(R (R Z2715 u84 84) u114 114),(R (R Z2715 u84 84) u114 114)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4756 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R Z5305 u60 60),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),(R Z6867 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2925 u128 128),(R Z7806 u52 52),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z535,(R Z4874 u60 60),Z535,Z535⟩,⟨(R (R Z1365 u28 28) u155 155),Z5567,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2145,(R Z7063 u74 74),Z2145,Z2145⟩,Z3501⟩,⟨⟨(R u71 Z733 71),(R Z5027 u60 60),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),Z5676,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 Z2435 127),Z7278,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z4068⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4558,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,(R Z5187 u84 84),Z976,Z976⟩,⟨Z1900,(R Z6741 u74 74),Z1900,Z1900⟩,⟨(R Z2769 u125 125),(R (R (R Z7593 u28 28) u44 44) u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z4781,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,Z5444,Z1182,Z1182⟩,⟨Z2042,Z6904,Z2042,Z2042⟩,⟨(R u57 Z3033 57),(R (R (R Z7851 u44 44) u52 52) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),(R Z4911 u84 84),(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨(R u90 Z1433 90),Z5598,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2226,(R (R (R Z7124 u44 44) u74 74) u108 108),Z2226,Z2226⟩,Z3645⟩,⟨⟨Z774,(R Z5066 u84 84),Z774,Z774⟩,⟨Z1740,(R Z5705 u60 60),Z1740,Z1740⟩,⟨Z2482,Z7324,Z2482,Z2482⟩,(R Z4147 u84 84)⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4654,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1058,Z5242,Z1058,Z1058⟩,⟨Z1937,(R (R Z6775 u44 44) u108 108),Z1937,Z1937⟩,⟨Z2848,(R Z7649 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z370 71),Z4821,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1217,(R Z5479 u60 60),Z1217,Z1217⟩,⟨Z2070,(R (R Z6942 u44 44) u108 108),Z2070,Z2070⟩,Z3351⟩,⟨⟨Z632,Z4954,Z632,Z632⟩,⟨(R u127 (R u95 Z1588 95) 127),(R Z5623 u60 60),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2325,(R Z7186 u52 52),Z2325,Z2325⟩,Z3866⟩,⟨⟨Z799,(R Z5115 u84 84),Z799,Z799⟩,⟨Z1782,(R Z5750 u60 60),Z1782,Z1782⟩,⟨(R u121 Z2548 121),(R (R (R Z7393 u44 44) u52 52) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4355,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z804,(R Z5120 u84 84),Z804,Z804⟩,⟨Z1793,Z5771,Z1793,Z1793⟩,⟨(R (R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58) u178 178),Z7417,(R (R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58) u178 178),(R (R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4698,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1072,Z5249,Z1072,Z1072⟩,⟨Z1952,Z6787,Z1952,Z1952⟩,⟨Z2854,(R (R (R Z7683 u44 44) u52 52) u108 108),Z2854,Z2854⟩⟩,⟨⟨(R u1 Z398 1),Z4827,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1229 u84 84),Z5491,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2075,(R (R Z6967 u44 44) u108 108),Z2075,Z2075⟩,Z3375⟩,⟨⟨Z647,Z4967,Z647,Z647⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5633,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨Z2339,(R Z7200 u52 52),Z2339,Z2339⟩,Z3939⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4434,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R Z5140 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,Z5843,Z1825,Z1825⟩,⟨(R Z2660 u123 123),(R (R Z7470 u44 44) u108 108),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z292,Z4740,Z292,Z292⟩,⟨Z1112,Z5274,Z1112,Z1112⟩,⟨Z1973,(R (R Z6835 u44 44) u108 108),Z1973,Z1973⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z7750 u28 28) u44 44) u108 108),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z500,Z4852,Z500,Z500⟩,⟨(R u121 Z1280 121),Z5527,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2112 121),Z7017,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3427⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4994,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u1 Z1663 1),Z5660,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2396,(R (R Z7244 u44 44) u108 108),Z2396,Z2396⟩,Z4014⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4506 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z926,(R (R Z5163 u60 60) u84 84),Z926,Z926⟩,⟨(R Z1868 u108 108),Z6723,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2735,(R (R Z7542 u44 44) u108 108),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z327 71),(R Z4761 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),Z5424,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),(R Z6876 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2939 57),(R (R Z7814 u44 44) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z545,Z4886,Z545,Z545⟩,⟨(R u95 Z1373 95),(R Z5582 u60 60),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2167,(R Z7077 u74 74),Z2167,Z2167⟩,Z3521⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z5039,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1714,Z5683,Z1714,Z1714⟩,⟨(R u127 Z2441 127),(R (R Z7289 u44 44) u108 108),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z4086⟩⟩,⟨⟨⟨Z162,(R Z4582 u60 60),Z162,Z162⟩,⟨Z1023,Z5219,Z1023,Z1023⟩,⟨Z1911,Z6749,Z1911,Z1911⟩,⟨(R u126 Z2807 126),(R (R Z7614 u44 44) u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4806,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1197,Z5450,Z1197,Z1197⟩,⟨Z2050,Z6912,Z2050,Z2050⟩,(R (R (R Z3123 u108 108) u122 122) u128 128)⟩,⟨⟨Z599,Z4922,Z599,Z599⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),Z5605,(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R (R Z2239 u108 108) u123 123),(R (R (R Z7148 u44 44) u74 74) u108 108),(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,Z3689⟩,⟨⟨Z780,(R Z5090 u84 84),Z780,Z780⟩,⟨Z1756,(R Z5723 u60 60),Z1756,Z1756⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z7333 u28 28),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,(R Z4178 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4373,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z808,(R (R Z5125 u60 60) u84 84),Z808,Z808⟩,⟨Z1799,(R Z5784 u60 60),Z1799,Z1799⟩,⟨Z2632,(R (R Z7430 u44 44) u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4710,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,Z5254,Z1076,Z1076⟩,⟨Z1956,Z6794,Z1956,Z1956⟩,⟨(R u127 Z2859 127),Z7713,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4833,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1234 u84 84),(R Z5501 u60 60),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2079,(R (R Z6978 u44 44) u108 108),Z2079,Z2079⟩,Z3384⟩,⟨⟨Z652,Z4980,Z652,Z652⟩,⟨(R (R (R (R Z1627 u28 28) u30 30) u31 31) u160 160),Z5643,(R (R (R (R Z1627 u28 28) u30 30) u31 31) u160 160),(R (R (R (R Z1627 u28 28) u30 30) u31 31) u160 160)⟩,⟨(R Z2346 u125 125),(R (R Z7211 u44 44) u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,(R Z3977 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4462 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),(R Z5145 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1847,(R Z5848 u60 60),Z1847,Z1847⟩,⟨(R Z2665 u123 123),(R (R (R Z7484 u44 44) u52 52) u108 108),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z296,Z4747,Z296,Z296⟩,⟨Z1121,Z5289,Z1121,Z1121⟩,⟨(R u7 Z1981 7),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2910,(R (R (R Z7759 u28 28) u44 44) u108 108),Z2910,Z2910⟩⟩,⟨⟨Z514,(R Z4857 u60 60),Z514,Z514⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u122 122),Z5535,(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R u90 (R Z1338 u74 74) 90) u122 122)⟩,⟨(R u121 Z2121 121),(R (R Z7033 u44 44) u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3446⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4999,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R u65 Z1689 65),Z5665,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2408,Z7265,Z2408,Z2408⟩,Z4030⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4526,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,(R Z5173 u84 84),Z958,Z958⟩,⟨Z1873,(R Z6729 u52 52),Z1873,Z1873⟩,⟨Z2748,(R Z7576 u52 52),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4766 u60 60) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),Z5431,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2021 71),(R Z6893 u74 74),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2947 57),(R (R Z7827 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z551,Z4898,Z551,Z551⟩,⟨(R Z1391 u123 123),Z5589,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z7084 u74 74),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,Z3546⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z5054 u60 60),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u50 Z1724 50),Z5689,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨Z2449,Z7299,Z2449,Z2449⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨Z180,Z4603,Z180,Z180⟩,⟨Z1041,Z5232,Z1041,Z1041⟩,⟨Z1921,Z6757,Z1921,Z1921⟩,⟨(R Z2821 u114 114),(R (R Z7627 u44 44) u108 108),(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u71 Z363 71),Z4813,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1202,Z5460,Z1202,Z1202⟩,⟨Z2059,Z6925,Z2059,Z2059⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z609,Z4927,Z609,Z609⟩,⟨(R u95 Z1485 95),Z5610,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2310,(R (R (R Z7159 u44 44) u74 74) u108 108),Z2310,Z2310⟩,Z3756⟩,⟨⟨Z790,(R Z5099 u84 84),Z790,Z790⟩,⟨(R Z1762 u114 114),Z5734,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2507,(R (R (R Z7358 u28 28) u44 44) u108 108),Z2507,Z2507⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4392,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),(R Z5130 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1813,(R Z5809 u60 60),Z1813,Z1813⟩,⟨Z2640,(R Z7446 u28 28),Z2640,Z2640⟩⟩,⟨⟨Z269,(R Z4722 u60 60),Z269,Z269⟩,⟨Z1088,Z5260,Z1088,Z1088⟩,⟨Z1962,Z6806,Z1962,Z1962⟩,⟨(R u127 Z2866 127),(R (R Z7719 u44 44) u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z444,Z4838,Z444,Z444⟩,⟨(R u57 Z1251 57),Z5509,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2083,(R Z6990 u52 52),Z2083,Z2083⟩,Z3390⟩,⟨⟨Z663,Z4984,Z663,Z663⟩,⟨(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R Z5648 u60 60),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160)⟩,⟨(R u126 Z2382 126),Z7221,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3990⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4472,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u50 Z871 50),(R Z5150 u84 84),(R u50 Z871 50),(R u50 Z871 50)⟩,⟨Z1854,(R Z5869 u60 60),Z1854,Z1854⟩,⟨Z2709,(R Z7499 u52 52),Z2709,Z2709⟩⟩,⟨⟨(R u71 Z318 71),(R Z4753 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1127 u94 94),Z5295,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1990 7),(R (R Z6859 u44 44) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2917,(R Z7801 u52 52),Z2917,Z2917⟩⟩,⟨⟨Z523,Z4864,Z523,Z523⟩,⟨(R (R (R Z1362 u28 28) u31 31) u155 155),Z5552,(R (R (R Z1362 u28 28) u31 31) u155 155),(R (R (R Z1362 u28 28) u31 31) u155 155)⟩,⟨(R u121 Z2128 121),(R (R Z7051 u52 52) u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3489⟩,⟨⟨(R u7 Z716 7),(R Z5010 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),(R Z5670 u60 60),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2430 127),(R (R Z7274 u44 44) u108 108),(R u127 Z2430 127),(R u127 Z2430 127)⟩,(R Z4042 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4547 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z968 u84 84),(R Z5183 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1893,(R Z6737 u74 74),Z1893,Z1893⟩,⟨Z2764,Z7587,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z335 7),Z4772,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5440,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2030,(R (R (R Z6897 u44 44) u74 74) u108 108),Z2030,Z2030⟩,⟨(R u121 Z2963 121),(R (R Z7843 u44 44) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z580,(R Z4908 u84 84),Z580,Z580⟩,⟨Z1427,Z5594,Z1427,Z1427⟩,⟨Z2207,(R (R Z7105 u52 52) u74 74),Z2207,Z2207⟩,Z3632⟩,⟨⟨Z768,(R Z5062 u84 84),Z768,Z768⟩,⟨(R u50 Z1732 50),(R Z5700 u60 60),(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R Z7305 u52 52),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨Z189,(R Z4616 u60 60),Z189,Z189⟩,⟨Z1053,Z5237,Z1053,Z1053⟩,⟨Z1925,Z6763,Z1925,Z1925⟩,⟨Z2829,(R (R Z7639 u44 44) u108 108),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z367 71),Z4817,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1207,Z5470,Z1207,Z1207⟩,⟨Z2067,Z6938,Z2067,Z2067⟩,Z3326⟩,⟨⟨Z628,Z4934,Z628,Z628⟩,⟨(R u95 Z1582 95),Z5617,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z7169 u44 44) u74 74) u108 108),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3824⟩,⟨⟨Z796,(R Z5108 u84 84),Z796,Z796⟩,⟨Z1770,Z5744,Z1770,Z1770⟩,⟨(R u57 Z2518 57),(R Z7375 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4246 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4413 u60 60),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),(R Z5135 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1817,(R Z5830 u60 60),Z1817,Z1817⟩,⟨Z2646,Z7463,Z2646,Z2646⟩⟩,⟨⟨Z288,Z4736,Z288,Z288⟩,⟨Z1103,Z5269,Z1103,Z1103⟩,⟨Z1968,(R Z6816 u52 52),Z1968,Z1968⟩,⟨Z2878,(R Z7742 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z462,Z4846,Z462,Z462⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5522,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u57 Z2099 57),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3417⟩,⟨⟨Z680,(R Z4989 u60 60),Z680,Z680⟩,⟨(R u95 Z1640 95),Z5655,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u126 Z2390 126),(R (R Z7234 u44 44) u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4486,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z895 90),(R Z5157 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1863,Z6717,Z1863,Z1863⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z7520 u52 52),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4757 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),Z5307,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),Z6869,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2926 u128 128),(R (R Z7808 u44 44) u108 108),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z540,Z4879,Z540,Z540⟩,⟨(R (R (R Z1366 u28 28) u31 31) u155 155),Z5568,(R (R (R Z1366 u28 28) u31 31) u155 155),(R (R (R Z1366 u28 28) u31 31) u155 155)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R Z7064 u44 44) u74 74) u108 108),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,Z3505⟩,⟨⟨(R u71 Z736 71),Z5033,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),Z5677,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 Z2437 127),(R (R Z7279 u44 44) u108 108),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z4073⟩⟩,⟨⟨⟨Z141,Z4564,Z141,Z141⟩,⟨Z982,(R (R Z5188 u60 60) u84 84),Z982,Z982⟩,⟨Z1902,(R (R (R Z6744 u44 44) u74 74) u108 108),Z1902,Z1902⟩,⟨(R Z2770 u125 125),(R (R Z7595 u28 28) u52 52),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4782 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1189,Z5445,Z1189,Z1189⟩,⟨Z2043,Z6905,Z2043,Z2043⟩,(R u57 Z3034 57)⟩,⟨⟨(R (R Z595 u74 74) u108 108),(R Z4914 u84 84),(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨(R u90 Z1436 90),Z5600,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2230,(R (R Z7126 u52 52) u74 74),Z2230,Z2230⟩,Z3651⟩,⟨⟨Z775,(R Z5068 u84 84),Z775,Z775⟩,⟨Z1743,Z5708,Z1743,Z1743⟩,⟨Z2484,Z7326,Z2484,Z2484⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨Z194,Z4655,Z194,Z194⟩,⟨Z1062,Z5243,Z1062,Z1062⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6781,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R Z2850 u63 63),(R (R Z7663 u44 44) u108 108),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z386,Z4822,Z386,Z386⟩,⟨Z1222,Z5484,Z1222,Z1222⟩,⟨Z2071,(R (R Z6955 u44 44) u108 108),Z2071,Z2071⟩,Z3352⟩,⟨⟨Z635,Z4959,Z635,Z635⟩,⟨(R u127 (R u95 Z1589 95) 127),Z5625,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨Z2330,Z7189,Z2330,Z2330⟩,Z3868⟩,⟨⟨Z800,(R Z5116 u84 84),Z800,Z800⟩,⟨Z1787,Z5757,Z1787,Z1787⟩,⟨(R u121 Z2550 121),Z7404,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4334⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4356,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z805,(R Z5122 u84 84),Z805,Z805⟩,⟨Z1794,(R Z5772 u60 60),Z1794,Z1794⟩,⟨(R (R (R (R u50 Z2585 50) u54 54) u58 58) u178 178),(R (R Z7419 u44 44) u108 108),(R (R (R (R u50 Z2585 50) u54 54) u58 58) u178 178),(R (R (R (R u50 Z2585 50) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4699,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1073,Z5250,Z1073,Z1073⟩,⟨Z1953,(R (R Z6789 u44 44) u108 108),Z1953,Z1953⟩,⟨Z2855,(R (R (R Z7693 u28 28) u44 44) u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z404 1),Z4828,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1230 u84 84),(R Z5492 u60 60),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2076,(R Z6969 u52 52),Z2076,Z2076⟩,Z3376⟩,⟨⟨Z649,Z4972,Z649,Z649⟩,⟨(R u127 (R u95 Z1598 95) 127),Z5634,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R Z2342 u125 125),Z7202,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3955⟩⟩,⟨⟨⟨Z35,Z4450,Z35,Z35⟩,⟨(R u65 Z851 65),(R Z5141 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,Z5844,Z1831,Z1831⟩,⟨(R Z2661 u123 123),(R Z7472 u52 52),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z293,Z4741,Z293,Z293⟩,⟨Z1114,(R Z5275 u60 60),Z1114,Z1114⟩,⟨Z1974,Z6836,Z1974,Z1974⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R Z7752 u28 28) u52 52),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z503,Z4854,Z503,Z503⟩,⟨(R u90 Z1316 90),Z5528,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u121 Z2115 121),(R (R Z7018 u44 44) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3430⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4995,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R u1 Z1666 1),(R Z5661 u60 60),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2401,(R Z7246 u52 52),Z2401,Z2401⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4508 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z932,(R Z5168 u84 84),Z932,Z932⟩,⟨(R Z1869 u108 108),Z6725,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7547,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4763 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),Z5427,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),(R (R Z6878 u44 44) u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2941 57),(R Z7815 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z546,(R Z4887 u60 60),Z546,Z546⟩,⟨Z1375,(R Z5584 u60 60),Z1375,Z1375⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R (R Z7078 u44 44) u74 74) u108 108),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3524⟩,⟨⟨(R u71 Z746 71),(R Z5040 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u50 Z1718 50),Z5684,(R u50 Z1718 50),(R u50 Z1718 50)⟩,⟨(R u127 Z2443 127),(R Z7290 u52 52),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z4103⟩⟩,⟨⟨⟨Z163,(R Z4584 u60 60),Z163,Z163⟩,⟨Z1025,(R Z5220 u60 60),Z1025,Z1025⟩,⟨Z1914,Z6752,Z1914,Z1914⟩,⟨(R u126 Z2812 126),Z7618,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4809,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1198,Z5451,Z1198,Z1198⟩,⟨Z2052,(R (R Z6913 u44 44) u108 108),Z2052,Z2052⟩,(R u126 Z3207 126)⟩,⟨⟨Z602,Z4924,Z602,Z602⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R Z5606 u60 60),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R (R Z2240 u108 108) u123 123),(R (R Z7150 u52 52) u74 74),(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,Z3691⟩,⟨⟨Z785,(R Z5091 u84 84),Z785,Z785⟩,⟨(R Z1759 u114 114),Z5728,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R Z2504 u128 128),Z7337,(R Z2504 u128 128),(R Z2504 u128 128)⟩,(R Z4180 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4375,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z809,(R Z5127 u84 84),Z809,Z809⟩,⟨Z1803,(R Z5786 u60 60),Z1803,Z1803⟩,⟨(R (R Z2634 u52 52) u179 179),Z7437,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨Z247,(R Z4713 u60 60),Z247,Z247⟩,⟨Z1077,Z5255,Z1077,Z1077⟩,⟨Z1957,Z6795,Z1957,Z1957⟩,⟨(R u127 Z2860 127),(R (R Z7714 u44 44) u108 108),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4834,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,Z5503,Z1235,Z1235⟩,⟨Z2080,(R Z6980 u52 52),Z2080,Z2080⟩,Z3385⟩,⟨⟨Z653,Z4981,Z653,Z653⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),Z5644,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R Z2347 u125 125),(R Z7213 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R Z3978 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4464 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z859,(R (R Z5146 u60 60) u84 84),Z859,Z859⟩,⟨Z1848,(R Z5850 u60 60),Z1848,Z1848⟩,⟨Z2697,(R (R Z7485 u44 44) u108 108),Z2697,Z2697⟩⟩,⟨⟨Z297,Z4748,Z297,Z297⟩,⟨(R Z1123 u94 94),(R Z5290 u60 60),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1984 7),(R (R Z6846 u28 28) u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2911,(R (R Z7761 u28 28) u52 52),Z2911,Z2911⟩⟩,⟨⟨Z515,Z4860,Z515,Z515⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z5540 u60 60),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R u121 Z2123 121),(R Z7040 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3470⟩,⟨⟨(R u7 Z707 7),(R Z5000 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),Z5667,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2423,Z7266,Z2423,Z2423⟩,Z4032⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4535,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z964 u84 84),(R Z5174 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1876,(R Z6732 u74 74),Z1876,Z1876⟩,⟨Z2749,Z7581,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z332 71),Z4769,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),Z5432,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2022 71),(R Z6894 u74 74),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R Z7828 u44 44) u52 52) u108 108),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z557,(R Z4899 u60 60),Z557,Z557⟩,⟨(R u90 Z1421 90),Z5590,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u122 122),(R (R (R Z7091 u44 44) u74 74) u108 108),(R (R (R Z2188 u74 74) u108 108) u122 122),(R (R (R Z2188 u74 74) u108 108) u122 122)⟩,Z3547⟩,⟨⟨Z758,(R Z5058 u84 84),Z758,Z758⟩,⟨(R u50 Z1726 50),Z5690,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨Z2454,Z7300,Z2454,Z2454⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨Z182,Z4610,Z182,Z182⟩,⟨Z1044,(R Z5233 u60 60),Z1044,Z1044⟩,⟨Z1922,Z6758,Z1922,Z1922⟩,⟨Z2825,(R (R (R Z7628 u44 44) u52 52) u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z364 71),Z4814,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1203,(R Z5462 u60 60),Z1203,Z1203⟩,⟨Z2061,Z6926,Z2061,Z2061⟩,Z3317⟩,⟨⟨Z615,Z4930,Z615,Z615⟩,⟨(R u95 Z1487 95),Z5613,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z7163 u44 44) u74 74) u108 108),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3757⟩,⟨⟨Z791,(R (R Z5100 u60 60) u84 84),Z791,Z791⟩,⟨(R Z1763 u114 114),Z5735,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u57 (R u50 Z2509 50) 57),(R (R Z7360 u28 28) u52 52),(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,Z4214⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4396,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),(R Z5131 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,(R Z5812 u60 60),Z1814,Z1814⟩,⟨Z2642,(R Z7447 u28 28),Z2642,Z2642⟩⟩,⟨⟨Z270,(R Z4724 u60 60),Z270,Z270⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5264,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1963,Z6810,Z1963,Z1963⟩,⟨(R u127 Z2868 127),(R (R Z7723 u44 44) u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z453,Z4839,Z453,Z453⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5514,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u57 Z2086 57),(R Z6993 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3412⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4986,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5650 u60 60),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 Z2384 126),(R (R Z7223 u44 44) u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3993⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4473,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u50 Z877 50),(R Z5153 u84 84),(R u50 Z877 50),(R u50 Z877 50)⟩,⟨Z1856,(R Z6713 u74 74),Z1856,Z1856⟩,⟨(R Z2713 u114 114),(R (R Z7508 u44 44) u108 108),(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4754 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1128 u94 94),(R Z5296 u60 60),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1992 7),(R Z6861 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2920,Z7803,Z2920,Z2920⟩⟩,⟨⟨Z526,Z4865,Z526,Z526⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),(R Z5557 u60 60),(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩,⟨Z2131,(R Z7060 u74 74),Z2131,Z2131⟩,Z3498⟩,⟨⟨(R u7 Z720 7),Z5018,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),Z5673,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2432,Z7275,Z2432,Z2432⟩,(R Z4044 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4548 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z971,(R Z5184 u84 84),Z971,Z971⟩,⟨Z1894,(R (R Z6738 u28 28) u74 74),Z1894,Z1894⟩,⟨(R Z2766 u125 125),(R Z7589 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4777,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R Z5441 u60 60),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2038,Z6901,Z2038,Z2038⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R Z7844 u44 44) u52 52) u108 108),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z589,(R Z4909 u84 84),Z589,Z589⟩,⟨Z1430,Z5595,Z1430,Z1430⟩,⟨(R (R Z2210 u44 44) u171 171),(R Z7107 u74 74),(R (R Z2210 u44 44) u171 171),(R (R Z2210 u44 44) u171 171)⟩,Z3635⟩,⟨⟨Z770,(R Z5063 u84 84),Z770,Z770⟩,⟨Z1734,Z5702,Z1734,Z1734⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R Z7316 u44 44) u108 108),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,(R Z4145 u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4631,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1054,Z5239,Z1054,Z1054⟩,⟨Z1928,Z6764,Z1928,Z1928⟩,⟨Z2831,(R Z7641 u52 52),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z368 71),Z4818,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1210,(R Z5471 u60 60),Z1210,Z1210⟩,⟨Z2068,Z6939,Z2068,Z2068⟩,Z3327⟩,⟨⟨Z629,(R Z4935 u60 60),Z629,Z629⟩,⟨(R u127 (R u95 Z1583 95) 127),Z5621,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2322,Z7176,Z2322,Z2322⟩,Z3825⟩,⟨⟨Z797,(R Z5112 u84 84),Z797,Z797⟩,⟨Z1773,(R Z5745 u60 60),Z1773,Z1773⟩,⟨(R u121 Z2544 121),Z7378,(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R Z4248 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4416 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R (R Z5136 u60 60) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z5832,Z1818,Z1818⟩,⟨Z2649,(R (R Z7464 u44 44) u108 108),Z2649,Z2649⟩⟩,⟨⟨Z289,Z4737,Z289,Z289⟩,⟨Z1105,Z5270,Z1105,Z1105⟩,⟨Z1969,Z6817,Z1969,Z1969⟩,⟨Z2888,(R Z7743 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R Z464 u26 26),(R Z4847 u60 60),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u121 Z1276 121),Z5523,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2100 57),Z7009,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3422⟩,⟨⟨Z682,Z4991,Z682,Z682⟩,⟨Z1649,Z5656,Z1649,Z1649⟩,⟨(R u126 Z2391 126),(R Z7236 u52 52),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4488,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z907 90),(R Z5160 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1865 u108 108),Z6718,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2717 u84 84),(R Z7523 u28 28),(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4758 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R Z5308 u60 60),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),(R (R Z6870 u44 44) u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2928 u128 128),(R Z7810 u52 52),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z541,(R Z4881 u60 60),Z541,Z541⟩,⟨Z1369,Z5569,Z1369,Z1369⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R Z7072 u28 28) u74 74),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,Z3506⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z5034 u60 60),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1706,(R Z5678 u60 60),Z1706,Z1706⟩,⟨Z2438,(R (R Z7283 u44 44) u108 108),Z2438,Z2438⟩,Z4074⟩⟩,⟨⟨⟨Z158,Z4571,Z158,Z158⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R (R Z5190 u60 60) u84 84),(R (R (R Z992 u28 28) u52 52) u148 148),(R (R (R Z992 u28 28) u52 52) u148 148)⟩,⟨Z1903,(R (R Z6746 u52 52) u74 74),Z1903,Z1903⟩,⟨(R Z2771 u125 125),(R (R Z7608 u44 44) u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4799,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1193,Z5446,Z1193,Z1193⟩,⟨Z2044,Z6906,Z2044,Z2044⟩,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨(R (R Z596 u74 74) u108 108),(R Z4916 u84 84),(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨(R Z1445 u84 84),Z5601,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2233,(R (R (R (R Z7133 u28 28) u44 44) u74 74) u108 108),Z2233,Z2233⟩,Z3663⟩,⟨⟨Z777,(R Z5069 u84 84),Z777,Z777⟩,⟨Z1749,Z5712,Z1749,Z1749⟩,⟨Z2489,(R (R Z7328 u44 44) u108 108),Z2489,Z2489⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4666 u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1064,(R Z5245 u60 60),Z1064,Z1064⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6782,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R Z2851 u63 63),Z7668,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z387,Z4823,Z387,Z387⟩,⟨Z1223,Z5485,Z1223,Z1223⟩,⟨Z2072,(R Z6957 u52 52),Z2072,Z2072⟩,Z3353⟩,⟨⟨Z637,Z4962,Z637,Z637⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5628,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2332,(R Z7192 u28 28),Z2332,Z2332⟩,Z3895⟩,⟨⟨Z801,(R Z5117 u84 84),Z801,Z801⟩,⟨Z1788,(R Z5759 u60 60),Z1788,Z1788⟩,⟨(R u121 Z2551 121),(R (R Z7407 u44 44) u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4342⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4362 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z806,(R Z5123 u84 84),Z806,Z806⟩,⟨Z1796,Z5779,Z1796,Z1796⟩,⟨(R (R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58) u178 178),(R Z7421 u52 52),(R (R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58) u178 178),(R (R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4702 u60 60),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1074,Z5251,Z1074,Z1074⟩,⟨Z1954,(R Z6791 u52 52),Z1954,Z1954⟩,⟨(R u127 Z2856 127),(R (R Z7695 u28 28) u52 52),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4829,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1231 u84 84),Z5499,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2077,(R Z6972 u28 28),Z2077,Z2077⟩,Z3378⟩,⟨⟨Z650,(R Z4977 u60 60),Z650,Z650⟩,⟨(R u95 Z1600 95),Z5635,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R Z2344 u125 125),Z7203,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3974⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4451,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),(R Z5143 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z5845 u60 60),(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z1844 u44 44) u52 52) u164 164)⟩,⟨(R Z2663 u123 123),(R (R Z7479 u44 44) u108 108),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z294,Z4742,Z294,Z294⟩,⟨Z1115,(R Z5283 u60 60),Z1115,Z1115⟩,⟨Z1975,(R Z6837 u52 52),Z1975,Z1975⟩,⟨Z2905,(R Z7754 u28 28),Z2905,Z2905⟩⟩,⟨⟨Z509,Z4855,Z509,Z509⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5529,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u121 Z2117 121),(R Z7020 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3441⟩,⟨⟨(R Z702 u94 94),Z4997,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1668 1),Z5663,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2402,(R (R (R Z7253 u28 28) u44 44) u108 108),Z2402,Z2402⟩,Z4022⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4514,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z938,(R Z5169 u84 84),Z938,Z938⟩,⟨(R Z1870 u108 108),Z6726,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z7557 u44 44) u108 108),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4764 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),Z5428,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),(R (R (R Z6879 u44 44) u52 52) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2945 57),(R (R Z7823 u44 44) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z547,Z4895,Z547,Z547⟩,⟨(R u95 Z1378 95),Z5587,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u122 122),(R (R Z7080 u52 52) u74 74),(R (R (R Z2185 u74 74) u108 108) u122 122),(R (R (R Z2185 u74 74) u108 108) u122 122)⟩,Z3525⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z5049 u60 60),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u50 Z1720 50),(R Z5685 u60 60),(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨(R u127 Z2444 127),Z7294,(R u127 Z2444 127),(R u127 Z2444 127)⟩,(R Z4114 u60 60)⟩⟩,⟨⟨⟨Z164,Z4590,Z164,Z164⟩,⟨Z1028,Z5223,Z1028,Z1028⟩,⟨Z1919,Z6753,Z1919,Z1919⟩,⟨(R u126 Z2813 126),(R (R Z7623 u44 44) u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4810,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1200,(R Z5452 u60 60),Z1200,Z1200⟩,⟨Z2057,(R Z6922 u28 28),Z2057,Z2057⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z605,Z4925,Z605,Z605⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5608,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2241 u123 123),(R (R (R Z7154 u44 44) u74 74) u108 108),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3699⟩,⟨⟨Z787,(R Z5095 u84 84),Z787,Z787⟩,⟨Z1760,(R Z5730 u60 60),Z1760,Z1760⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z7351 u52 52),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,(R (R Z4182 u60 60) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4376,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z810,(R Z5128 u84 84),Z810,Z810⟩,⟨Z1805,(R Z5794 u60 60),Z1805,Z1805⟩,⟨(R (R Z2635 u52 52) u179 179),(R (R Z7440 u44 44) u108 108),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨Z267,(R Z4715 u60 60),Z267,Z267⟩,⟨Z1079,(R Z5256 u60 60),Z1079,Z1079⟩,⟨Z1960,(R (R Z6802 u44 44) u108 108),Z1960,Z1960⟩,⟨(R u127 Z2862 127),(R Z7716 u52 52),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4835,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z5504 u60 60),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2081,Z6985,Z2081,Z2081⟩,Z3386⟩,⟨⟨Z654,Z4982,Z654,Z654⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z5645 u60 60),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R u126 Z2377 126),Z7215,(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R Z3980 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4470,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,(R Z5148 u84 84),Z864,Z864⟩,⟨Z1850,(R Z5864 u60 60),Z1850,Z1850⟩,⟨Z2698,Z7495,Z2698,Z2698⟩⟩,⟨⟨Z298,(R Z4749 u60 60),Z298,Z298⟩,⟨(R Z1124 u94 94),Z5293,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1986 7),Z6857,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2914,(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),Z2914,Z2914⟩⟩,⟨⟨Z519,Z4861,Z519,Z519⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5544,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R u121 Z2125 121),(R (R Z7043 u28 28) u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3471⟩,⟨⟨(R u7 Z710 7),Z5008,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),Z5668,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2427 u63 63),Z7267,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z4034⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4545 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z966 u84 84),(R Z5175 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1879,(R Z6733 u74 74),Z1879,Z1879⟩,⟨Z2757,(R (R Z7584 u44 44) u108 108),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z333 71),Z4770,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5436,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u71 Z2023 71),(R Z6895 u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),(R Z7835 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z4901 u60 60),(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨(R u90 Z1423 90),Z5591,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2189,(R Z7099 u74 74),Z2189,Z2189⟩,Z3550⟩,⟨⟨Z764,(R Z5059 u84 84),Z764,Z764⟩,⟨(R u50 Z1729 50),(R Z5691 u60 60),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨Z2463,Z7302,Z2463,Z2463⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨Z185,(R Z4613 u60 60),Z185,Z185⟩,⟨Z1046,Z5235,Z1046,Z1046⟩,⟨Z1923,(R (R Z6760 u44 44) u108 108),Z1923,Z1923⟩,⟨Z2826,(R Z7633 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z365 71),Z4815,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1205,Z5466,Z1205,Z1205⟩,⟨Z2062,Z6927,Z2062,Z2062⟩,Z3319⟩,⟨⟨Z618,Z4932,Z618,Z618⟩,⟨(R (R Z1498 u94 94) u125 125),Z5614,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z7167 u44 44) u74 74) u108 108),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3820⟩,⟨⟨Z794,(R Z5102 u84 84),Z794,Z794⟩,⟨(R Z1764 u114 114),(R Z5736 u60 60),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u57 (R u50 Z2512 50) 57),Z7370,(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,Z4218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4403,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z819 1),(R Z5133 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1815,(R Z5814 u60 60),Z1815,Z1815⟩,⟨Z2643,(R (R (R Z7449 u28 28) u44 44) u108 108),Z2643,Z2643⟩⟩,⟨⟨Z285,(R Z4733 u84 84),Z285,Z285⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5265,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1965,Z6812,Z1965,Z1965⟩,⟨(R u127 Z2869 127),(R (R Z7727 u44 44) u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z455,Z4842,Z455,Z455⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5519 u60 60),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u57 Z2089 57),(R Z6995 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3413⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4987,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u95 Z1637 95),Z5653,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u126 Z2386 126),(R Z7225 u52 52),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3995⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4475,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u50 Z880 50),(R Z5154 u84 84),(R u50 Z880 50),(R u50 Z880 50)⟩,⟨Z1857,Z6715,Z1857,Z1857⟩,⟨(R (R Z2714 u84 84) u114 114),(R Z7510 u52 52),(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4755 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,Z5304,Z1129,Z1129⟩,⟨(R u7 Z1993 7),(R (R Z6865 u44 44) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2923,(R (R Z7804 u44 44) u108 108),Z2923,Z2923⟩⟩,⟨⟨Z532,(R Z4866 u60 60),Z532,Z532⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),(R Z5564 u60 60),(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,⟨Z2136,(R Z7061 u74 74),Z2136,Z2136⟩,Z3500⟩,⟨⟨(R u7 Z723 7),(R Z5019 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),Z5675,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2433 127),(R Z7276 u52 52),(R u127 Z2433 127),(R u127 Z2433 127)⟩,(R Z4050 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4554,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z973,(R (R Z5185 u60 60) u84 84),Z973,Z973⟩,⟨Z1899,(R Z6740 u74 74),Z1899,Z1899⟩,⟨(R Z2767 u125 125),(R Z7591 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z4779,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5443,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2041,Z6903,Z2041,Z2041⟩,⟨(R u57 Z3032 57),(R (R (R Z7849 u44 44) u52 52) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z593 u74 74),(R Z4910 u84 84),(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R u90 Z1432 90),(R Z5596 u60 60),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R (R Z2212 u44 44) u171 171),(R (R (R Z7114 u44 44) u74 74) u108 108),(R (R Z2212 u44 44) u171 171),(R (R Z2212 u44 44) u171 171)⟩,Z3644⟩,⟨⟨Z771,(R Z5064 u84 84),Z771,Z771⟩,⟨Z1739,(R Z5703 u60 60),Z1739,Z1739⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),Z7321,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩,(R Z4146 u84 84)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4644 u60 60),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1056,Z5240,Z1056,Z1056⟩,⟨Z1931,Z6768,Z1931,Z1931⟩,⟨Z2838,(R Z7646 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z369 71),Z4819,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1212,Z5477,Z1212,Z1212⟩,⟨Z2069,Z6941,Z2069,Z2069⟩,Z3328⟩,⟨⟨Z631,Z4953,Z631,Z631⟩,⟨(R u127 (R u95 Z1586 95) 127),Z5622,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨Z2323,Z7181,Z2323,Z2323⟩,Z3854⟩,⟨⟨Z798,(R (R Z5113 u60 60) u84 84),Z798,Z798⟩,⟨Z1779,(R Z5748 u60 60),Z1779,Z1779⟩,⟨(R u121 Z2547 121),(R Z7390 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4422,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R Z5138 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,(R Z5833 u60 60),Z1819,Z1819⟩,⟨Z2651,(R Z7466 u52 52),Z2651,Z2651⟩⟩,⟨⟨Z290,Z4738,Z290,Z290⟩,⟨Z1108,Z5272,Z1108,Z1108⟩,⟨Z1971,Z6818,Z1971,Z1971⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R Z7744 u28 28) u44 44) u108 108),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z496,Z4849,Z496,Z496⟩,⟨(R u121 Z1277 121),Z5524,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2102 57),(R (R Z7012 u44 44) u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3424⟩,⟨⟨Z687,Z4992,Z687,Z687⟩,⟨(R (R Z1658 u94 94) u128 128),Z5658,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u126 Z2393 126),Z7241,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4502,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5161 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1866 u108 108),Z6719,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2718 u84 84) u114 114),(R (R (R Z7527 u28 28) u44 44) u108 108),(R (R Z2718 u84 84) u114 114),(R (R Z2718 u84 84) u114 114)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4759 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R Z5310 u60 60),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),(R (R Z6874 u44 44) u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2929 u128 128),(R (R Z7812 u44 44) u108 108),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z543,Z4884,Z543,Z543⟩,⟨Z1370,(R Z5570 u60 60),Z1370,Z1370⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7074 u74 74),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3517⟩,⟨⟨(R u71 Z740 71),Z5037,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1712,Z5680,Z1712,Z1712⟩,⟨(R u127 Z2439 127),(R (R Z7287 u44 44) u108 108),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z4075⟩⟩,⟨⟨⟨Z159,Z4574,Z159,Z159⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z5210,(R (R (R Z994 u28 28) u52 52) u148 148),(R (R (R Z994 u28 28) u52 52) u148 148)⟩,⟨Z1905,(R Z6747 u74 74),Z1905,Z1905⟩,⟨(R u126 Z2800 126),(R Z7610 u52 52),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4800,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1194,Z5447,Z1194,Z1194⟩,⟨Z2047,Z6909,Z2047,Z2047⟩,(R (R (R Z3119 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z597 u108 108),(R Z4918 u84 84),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1447,Z5603,Z1447,Z1447⟩,⟨(R (R Z2236 u108 108) u123 123),(R Z7146 u74 74),(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,Z3665⟩,⟨⟨Z778,(R (R Z5071 u60 60) u84 84),Z778,Z778⟩,⟨Z1751,Z5714,Z1751,Z1751⟩,⟨Z2495,(R Z7330 u52 52),Z2495,Z2495⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4668 u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1067,Z5247,Z1067,Z1067⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6783 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2852,(R (R Z7669 u44 44) u108 108),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z389 1),(R Z4824 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1224,(R Z5486 u60 60),Z1224,Z1224⟩,⟨Z2073,Z6963,Z2073,Z2073⟩,Z3372⟩,⟨⟨Z644,Z4963,Z644,Z644⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5629,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨Z2334,Z7195,Z2334,Z2334⟩,Z3899⟩,⟨⟨Z802,(R Z5118 u84 84),Z802,Z802⟩,⟨Z1791,(R Z5766 u60 60),Z1791,Z1791⟩,⟨(R Z2556 u114 114),(R Z7413 u28 28),(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z4353⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35282 ok35282)
