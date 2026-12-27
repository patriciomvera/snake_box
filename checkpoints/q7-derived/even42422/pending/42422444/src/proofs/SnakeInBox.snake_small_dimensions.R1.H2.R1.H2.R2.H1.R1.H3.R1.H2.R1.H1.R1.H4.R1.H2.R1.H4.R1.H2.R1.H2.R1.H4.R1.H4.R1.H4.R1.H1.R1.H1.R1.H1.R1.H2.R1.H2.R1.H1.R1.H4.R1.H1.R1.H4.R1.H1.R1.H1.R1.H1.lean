import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s36564 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473785) (lf 57349) (lf 57349)) (node (lf 12013838499) (lf 8412724203990356328502) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 1130507971215212582) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906480301) (lf 101165002129428) (lf 15906480301) (lf 15906480301))) (node (node (lf 13490069641) (lf 1008906381418037302) (lf 13490069641) (lf 13490069641)) (node (lf 26941055082509) (lf 981901274113589332) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 138004682752062) (lf 1695823) (lf 1695823)) (node (lf 1153058410315284712) (lf 6493992588950267789338) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3288604689) (lf 1026906483658752028) (lf 3288604689) (lf 3288604689)) (node (lf 11437260579116744491030) (lf 1103463281961631756) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14161600663) (lf 1044919785072312328) (lf 14161600663) (lf 14161600663)) (node (lf 3227927) (lf 7010555471708161441828) (lf 3227927) (lf 3227927))) (node (node (lf 1269787) (lf 1008900881645305900) (lf 1269787) (lf 1269787)) (node (lf 17248542897) (lf 138004682424342) (lf 17248542897) (lf 17248542897)) (node (lf 106993846205060452603936802) (lf 7010429357724455305228) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3391821) (lf 999913478834339920) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335429) (lf 3473791) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 9150539925943575281722) (lf 125905692565667) (lf 125905692565667)) (node (lf 128106595147913) (lf 138001058709546) (lf 128106595147913) (lf 128106595147913)) (node (lf 974931) (lf 1044942875622146068) (lf 974931) (lf 974931))) (node (node (lf 42334217805837) (lf 1008908580441292858) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 9150621008329054142554) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040845519) (lf 134706147934278) (lf 16040845519) (lf 16040845519)) (node (lf 1153058959936815292) (lf 855785094605422618) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 10134659219) (lf 900805694495195164) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 1130511268005314572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549304248956297300) (lf 738665111585325064) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3277089) (lf 1044928583178731558) (lf 3277089) (lf 3277089))) (node (node (lf 8043492070650799079562) (lf 981894675969933364) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235326147) (lf 138004279803930) (lf 15235326147) (lf 15235326147)) (node (lf 130307766132901) (lf 7010456379322219577356) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277145) (lf 8191291225207982391364) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2483101701) (lf 94567328546860) (lf 2483101701) (lf 2483101701)) (node (lf 819750800901554310) (lf 8043735289215570313288) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979607107) (lf 1103492971191943216) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056403) (lf 1044919786011836438) (lf 2056403) (lf 2056403))) (node (node (lf 7527046286980775231620) (lf 1035944471588290644) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 1130480481410842632) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322191048) (lf 16846274648) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3285391) (lf 101166210138144) (lf 3285391) (lf 3285391))) (node (node (lf 10537312403) (lf 1116978477548781596) (lf 10537312403) (lf 10537312403)) (node (lf 105015911276699) (lf 1130494775867523092) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 7305703361494888349704) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 882796792335859750) (lf 3391797) (lf 3391797))) (node (node (lf 846763051944411276) (lf 1035947767908483124) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125908377182403) (lf 134704133701664) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407277777063) (lf 7453232280287582666764) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162467) (lf 130857454665808) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13221666949) (lf 119856096297012) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 8265096220299510841420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495239061920104460) (lf 138002266783818) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8121147495) (lf 1044939577221431318) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695883) (lf 1117018061242564708) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 138001058430984) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 1044916486537379848) (lf 14698569923) (lf 14698569923)) (node (lf 3244301) (lf 15569977376) (lf 3244301) (lf 3244301))) (node (node (lf 12282224791) (lf 8043681230626878980140) (lf 12282224791) (lf 12282224791)) (node (lf 34638576148511) (lf 1130493676490096662) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332287299617) (lf 7674755336560062316552) (lf 53332287299617) (lf 53332287299617)) (node (lf 3350935) (lf 7305793455477668479024) (lf 3350935) (lf 3350935))) (node (node (lf 12819095703) (lf 7822320307239519846454) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172896167501956) (lf 1130507971080994852) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 136904835916005) (lf 882782498684698636) (lf 136904835916005) (lf 136904835916005)) (lf 3539307)))) (node (node (node (node (lf 548869) (lf 3219847) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 1026920777712959542) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 1130512369261789222) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407076245678) (lf 81369766297620) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 221195) (lf 100062672109575) (lf 221195) (lf 221195)) (node (lf 1351106279510409228) (lf 1008922871877861460) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5302214727) (lf 138001863344196) (lf 5302214727) (lf 5302214727)) (node (lf 2056411) (lf 738675007189975066) (lf 2056411) (lf 2056411))) (node (node (lf 11879456909) (lf 7379517370382741323804) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503480342) (lf 1130488178260787212) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16577519767) (lf 792708304429383688) (lf 16577519767) (lf 16577519767)) (node (lf 3162395) (lf 1044931881579446308) (lf 3162395) (lf 3162395))) (node (node (lf 50031738707987) (lf 9150620983040286703660) (lf 50031738707987) (lf 50031738707987)) (node (lf 1153025970829459632) (lf 1130494776270176282) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 15504007363) (lf 7674512144379207122956) (lf 15504007363) (lf 15504007363)) (node (lf 3244369) (lf 15973417048) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335431) (lf 774704907143184412) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 9150566947541339553850) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035209) (lf 1130514568553513002) (lf 128107132035209) (lf 128107132035209)) (node (lf 679987) (lf 8191291198819703324692) (lf 679987) (lf 679987))) (node (node (lf 81000834017453136398098442) (lf 1116994971498381370) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8707709976289488437388) (lf 9150621011627589025888) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750395977) (lf 1130525565817438282) (lf 53331750395977) (lf 53331750395977)) (node (lf 210014640521278) (lf 127555698114586) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10403111059) (lf 8412670146501176623132) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 1130517865075179532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909905995) (lf 6494001586253917896712) (lf 52232909905995) (lf 52232909905995)) (node (lf 3309863) (lf 1044931881713664038) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 954875276826345524) (lf 1286173) (lf 1286173)) (node (lf 8338874188302428700867) (lf 134701314785312) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229092) (lf 738667307118886924) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440987) (lf 130857454567492) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630618117) (lf 954857688331354156) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 954873079279550536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416439491) (lf 134701986283568) (lf 120410416439491) (lf 120410416439491)) (node (lf 1728691) (lf 7305649325995941199894) (lf 1728691) (lf 1728691))) (node (node (lf 385035) (lf 1008926172627337306) (lf 385035) (lf 385035)) (node (lf 16040452263) (lf 1103466580228128776) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322158224) (lf 16443621608) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3416479) (lf 882802288551657504) (lf 3416479) (lf 3416479))) (node (node (lf 14295474325) (lf 954857684640104492) (lf 14295474325) (lf 14295474325)) (node (lf 9224227824150620029082) (lf 134702523645972) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101321435) (lf 891813890416492552) (lf 15101321435) (lf 15101321435)) (node (lf 3359031) (lf 936839987864404006) (lf 3359031) (lf 3359031))) (node (node (lf 2214846487) (lf 1035951066443415604) (lf 2214846487) (lf 2214846487)) (node (lf 125908377215173) (lf 134705073340448) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143526567) (lf 1044928581433901068) (lf 131407143526567) (lf 131407143526567)) (lf 3457381))) (node (node (node (lf 188423) (lf 126453166161972) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 981896876067078220) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323595) (lf 138003608961118) (lf 130306155323595) (lf 130306155323595)) (node (lf 7986798647) (lf 1044949472826228758) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433759) (lf 1117019160754192486) (lf 1433759) (lf 1433759)) (node (lf 12550824099) (lf 1103490769484300296) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 6493929528659879837704) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162383) (lf 6494001601647080685604) (lf 3162383) (lf 3162383))) (node (node (lf 12282159251) (lf 918828889097732140) (lf 12282159251) (lf 12282159251)) (node (lf 11732412989545260630046) (lf 1103478675795738646) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 141302345490641) (lf 1044949471886704648) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227973) (lf 1044943977012838448) (lf 3227973) (lf 3227973))) (node (node (lf 1297054836638056464) (lf 8265060179407863906358) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 98531217785703672605851654) (lf 1130514568150859812) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080093924) (lf 909804096448970764) (lf 136355080093924) (lf 136355080093924)) (lf 3441009)))) (node (node (node (node (lf 548875) (lf 3441021) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 1116992771199942710) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 1130517866820010022) (lf 48933166948361) (lf 48933166948361)) (node (lf 3014736) (lf 7674593213570546450452) (lf 3014736) (lf 3014736))) (node (node (lf 1269899) (lf 1116992772206690358) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 1035944469642133588) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 138004682801220) (lf 14027448519) (lf 14027448519)) (node (lf 2056429) (lf 747682206444732442) (lf 2056429) (lf 2056429))) (node (node (lf 14027202705) (lf 9150404801462079504412) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091735) (lf 1130493675819008012) (lf 105015777091735) (lf 105015777091735)) (node (lf 135254024700054) (lf 6125057697579801018376) (lf 135254024700054) (lf 135254024700054)) (node (lf 3326235) (lf 1044942876695887908) (lf 3326235) (lf 3326235))) (node (node (lf 85232590957989897410068490) (lf 954863182198259764) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140750106329264) (lf 138001058578458) (lf 140750106329264) (lf 140750106329264)) (node (lf 1603345245797105732) (lf 1071938084570038284) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3391829) (lf 1044943977952362558) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597579) (lf 837755301926486044) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 9150611983537613340730) (lf 1368103) (lf 1368103)) (node (lf 1044949476249747592) (lf 138004279935018) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2007267) (lf 130857454174228) (lf 2007267) (lf 2007267))) (node (node (lf 95118293049477) (lf 1008916274136809483) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228259887) (lf 1117019159479009382) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 1130525566220091472) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105569) (lf 127553684307994) (lf 2105569) (lf 2105569))) (node (node (lf 14161240211) (lf 9150566931048665137180) (lf 14161240211) (lf 14161240211)) (node (lf 2039993) (lf 138004682342412) (lf 2039993) (lf 2039993)) (node (lf 1558297154224209946) (lf 747672310840082440) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195179) (lf 909828290939273254) (lf 3195179) (lf 3195179))) (node (node (lf 18143888187405) (lf 1117004865827602484) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 138000520839200) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 882782497342226444) (lf 1892455) (lf 1892455)) (node (lf 3211615) (lf 1071971073811677254) (lf 3211615) (lf 3211615)))) (node (node (node (lf 9463472261) (lf 1116987274648551468) (lf 9463472261) (lf 9463472261)) (node (lf 3288637449) (lf 9150566955237920948296) (lf 3288637449) (lf 3288637449)) (node (lf 981896882577490058) (lf 138004279984176) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 958565) (lf 6494019608349008805910) (lf 958565) (lf 958565))) (node (node (lf 81605370723245044590002182) (lf 1035951068658057312) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 401453) (lf 1103472077786349576) (lf 401453) (lf 401453)) (node (lf 6107586579) (lf 630578716770140168) (lf 6107586579) (lf 6107586579)) (node (lf 3383707) (lf 15570763808) (lf 3383707) (lf 3383707))) (node (node (lf 1237015) (lf 7379517379178834346028) (lf 1237015) (lf 1237015)) (node (lf 1548475) (lf 1130511268542185492) (lf 1548475) (lf 1548475)) (node (lf 15101321375) (lf 7305793433487435923464) (lf 15101321375) (lf 15101321375)) (node (lf 3359035) (lf 7305703380186586021930) (lf 3359035) (lf 3359035))) (node (node (lf 4228112411) (lf 1117018059967332404) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 1103473179177041956) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143297191) (lf 855785093665898508) (lf 131407143297191) (lf 131407143297191)) (lf 3408231))) (node (node (node (lf 1237127) (lf 837769595577647158) (lf 1237127) (lf 1237127)) (node (lf 783720904639398026) (lf 8486529206778466173004) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306155323589) (lf 16846274744) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023655) (lf 747682203089240090) (lf 2023655) (lf 2023655))) (node (node (lf 1187857) (lf 7379472334386467536924) (lf 1187857) (lf 1187857)) (node (lf 1387172460461703204) (lf 1103496267042521096) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12544308436063486509076) (lf 693629111553441800) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3293455) (lf 1044926384021225508) (lf 3293455) (lf 3293455))) (node (node (lf 12416376969) (lf 8412670155297269645356) (lf 12416376969) (lf 12416376969)) (node (lf 12819292335) (lf 1130511268676403222) (lf 12819292335) (lf 12819292335)) (node (lf 140752589668560) (lf 5534689831825006821388) (lf 140752589668560) (lf 140752589668560)) (node (lf 3227975) (lf 936856486981271620) (lf 3227975) (lf 3227975))) (node (node (lf 1297089471455674384) (lf 8265096208204882935862) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 13490512067) (lf 134705745002532) (lf 13490512067) (lf 13490512067)) (node (lf 58830516477995) (lf 1044917586854330388) (lf 58830516477995) (lf 58830516477995)) (lf 3359091)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6778363941) (lf 8043699252721969889338) (lf 6778363941) (lf 6778363941)) (node (lf 128106595147973) (lf 134705745018918) (lf 128106595147973) (lf 128106595147973)) (node (lf 974965) (lf 101165002588180) (lf 974965) (lf 974965))) (node (node (lf 24740152582149) (lf 954865384644313146) (lf 24740152582149) (lf 24740152582149)) (node (lf 130304007577741) (lf 9150593986731289870426) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 138001997561926) (lf 14966972619) (lf 14966972619)) (node (lf 2105533) (lf 1044928582373425178) (lf 2105533) (lf 2105533))) (node (node (lf 1812111379) (lf 837755299711893532) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841255) (lf 1103478675124649996) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769429) (lf 7010501413119470108680) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522845) (lf 7674755351953225105444) (lf 3522845) (lf 3522845))) (node (node (lf 120409073885339) (lf 1116992771199516724) (lf 120409073885339) (lf 120409073885339)) (node (lf 5033746499) (lf 1130514567479771162) (lf 5033746499) (lf 5033746499)) (node (lf 128108474425509) (lf 1044917586317459468) (lf 128108474425509) (lf 128108474425509)) (node (lf 3539285) (lf 1044943978355015748) (lf 3539285) (lf 3539285)))) (node (node (node (lf 7158066364012550996100) (lf 85769020735495) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 8265060189303468556360) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50032947060803) (lf 1103489672657010736) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023651) (lf 7010456384819777716246) (lf 2023651) (lf 2023651))) (node (node (lf 6346382602072256233604) (lf 112159515033676) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 138001997799494) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556937) (lf 134706148016208) (lf 123709085556937) (lf 123709085556937)) (node (lf 3219847) (lf 882795691481792544) (lf 3219847) (lf 3219847))) (node (node (lf 46732801187861) (lf 9150593952646429409308) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371814629402) (lf 137998641659924) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1126021967331868874) (lf 1044928581165465608) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3391789) (lf 127555698212902) (lf 3391789) (lf 3391789))) (node (node (lf 103914386186389) (lf 116555346772020) (lf 103914386186389) (lf 103914386186389)) (node (lf 117111478853827) (lf 134703328296992) (lf 117111478853827) (lf 117111478853827)) (node (lf 13208400238163494748198) (lf 7453223273088327909388) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408225) (lf 127557308186704) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000375941) (lf 102263641554996) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 1026930673317609544) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 138001461477438) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007269) (lf 792716003695263766) (lf 2007269) (lf 2007269))) (node (node (lf 1433745) (lf 1117015861950873696) (lf 1433745) (lf 1433745)) (node (lf 97318457409680) (lf 1130496974085505032) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916691) (lf 6493884492663606050824) (lf 14295916691) (lf 14295916691)) (node (lf 3260681) (lf 999906875724562464) (lf 3260681) (lf 3260681))) (node (node (lf 1252030385236402182) (lf 9150404810258172526636) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 1548445) (lf 138004682407956) (lf 1548445) (lf 1548445)) (node (lf 1843297) (lf 1044942874816839688) (lf 1843297) (lf 1843297)) (node (lf 3162431) (lf 127555698245674) (lf 3162431) (lf 3162431))) (node (node (lf 6375858207) (lf 7527109351664846848054) (lf 6375858207) (lf 6375858207)) (node (lf 7822338331541218279556) (lf 1130500274499485732) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8781695141208057757862) (lf 127555697999884) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359083))) (node (node (node (lf 4899020805) (lf 918834388870463542) (lf 4899020805) (lf 4899020805)) (node (lf 1417261) (lf 1117004865827848268) (lf 1417261) (lf 1417261)) (node (lf 936861435992506508) (lf 1130517868430622782) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1693419988264583256) (lf 84668301180954) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5435957261) (lf 774704904928591900) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 134705744773128) (lf 1499191) (lf 1499191)) (node (lf 1098995421161226388) (lf 828747002958528520) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227925) (lf 7453250307880231714852) (lf 3227925) (lf 3227925))) (node (node (lf 12349259924) (lf 8486484153190006341676) (lf 12349259924) (lf 12349259924)) (node (lf 12819341497) (lf 137998776336406) (lf 12819341497) (lf 12819341497)) (node (lf 7181475939) (lf 6124985642184786214924) (lf 7181475939) (lf 7181475939)) (node (lf 3162443) (lf 108863999901766) (lf 3162443) (lf 3162443))) (node (node (lf 2885984291) (lf 8265123229802647207990) (lf 2885984291) (lf 2885984291)) (node (lf 15503777987) (lf 1103478676869480486) (lf 15503777987) (lf 15503777987)) (node (lf 1630361895557480490) (lf 7231817312605183361044) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3375481))))) (node (node (node (node (node (lf 90117) (lf 3506553) (lf 90117) (lf 90117)) (node (lf 15235063971) (lf 8486511180285328752694) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 1103489671985922086) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307430383788) (lf 855765297221861396) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 900799099506311300) (lf 1026920779659116598) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1351106279510458404) (lf 9150566961834990714964) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465227) (lf 1103490773510832196) (lf 5436465227) (lf 5436465227)) (node (lf 1153058410315284664) (lf 828752501724708890) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5436088337) (lf 85769020932124) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503578662) (lf 1130484879725854732) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577716423) (lf 1071941382836535304) (lf 16577716423) (lf 16577716423)) (node (lf 3277079) (lf 7305703376888051138596) (lf 3277079) (lf 3277079))) (node (node (lf 50029725442067) (lf 9150593961442522431532) (lf 50029725442067) (lf 50029725442067)) (node (lf 12685090993) (lf 134700509429786) (lf 12685090993) (lf 12685090993)) (node (lf 15504023779) (lf 7231790286609372577804) (lf 15504023779) (lf 15504023779)) (node (lf 3457357) (lf 127557308973136) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (node (lf 125905692565637) (lf 8265123232001670463546) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107132035269) (lf 1130507971483648042) (lf 128107132035269) (lf 128107132035269)) (node (lf 974899) (lf 7674737328758622568468) (lf 974899) (lf 974899))) (node (node (lf 80999653353768227677749252) (lf 1035930177937129530) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 1117012562409242714) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297862) (lf 138004682817606) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986733119) (lf 891813891624452122) (lf 7986733119) (lf 7986733119))) (node (node (lf 10403094675) (lf 9150485866255372320796) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 1130512367516958732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549304248956297288) (lf 1044925282630533128) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3326241) (lf 828759099599880230) (lf 3326241) (lf 3326241))) (node (node (lf 8043618172539944263818) (lf 1008916274136809524) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13624729795) (lf 138004682457114) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 7231817308207136849932) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342681) (lf 1044949475913236548) (lf 3342681) (lf 3342681)))) (node (node (node (lf 4630585349) (lf 819749699241558060) (lf 4630585349) (lf 4630585349)) (node (lf 1035923583015338118) (lf 8265096218100487585864) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99739700883462732043010058) (lf 1130514568956166192) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056371) (lf 855766396733489174) (lf 2056371) (lf 2056371))) (node (node (lf 253969) (lf 116557561544788) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 1103463281693196296) (lf 12819226795) (lf 12819226795)) (node (lf 8265082710607389065360) (lf 134705745477726) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3293443) (lf 91265370996768) (lf 3293443) (lf 3293443))) (node (node (lf 14295408787) (lf 819749693805723692) (lf 14295408787) (lf 14295408787)) (node (lf 105015911211163) (lf 1130496974890811412) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338139) (lf 7453277314084833198088) (lf 6510338139) (lf 6510338139)) (node (lf 3424565) (lf 7674737338654227218470) (lf 3424565) (lf 3424565))) (node (node (lf 103364630315148) (lf 119853881704500) (lf 103364630315148) (lf 103364630315148)) (node (lf 117111747322053) (lf 138002668584992) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805324288199) (lf 1044926382410612748) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375461) (lf 127558247759960) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221798021) (lf 123154362794036) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267570048622602) (lf 8486457149184428113996) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1495237412451287052) (lf 134704134553680) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121147447) (lf 1044942875756363798) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302663) (lf 126450951569419) (lf 1302663) (lf 1302663)) (node (lf 12550856883) (lf 1130507969201946632) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 5682272789415183171592) (lf 14698569875) (lf 14698569875)) (node (lf 3260685) (lf 127558247759904) (lf 3260685) (lf 3260685))) (node (node (lf 1302679) (lf 8265042159511796252716) (lf 1302679) (lf 1302679)) (node (lf 4228341815) (lf 1103473178237517846) (lf 4228341815) (lf 4228341815)) (node (lf 1585320401457315920) (lf 909801897425715208) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3547567) (lf 882802289893998640) (lf 3547567) (lf 3547567))) (node (node (lf 14966579351) (lf 8265042165009354391606) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 1103489671851704356) (lf 1630279) (lf 1630279)) (node (lf 128108608659657) (lf 1044942875085275148) (lf 128108608659657) (lf 128108608659657)) (lf 3285391)))) (node (node (node (node (lf 155655) (lf 3375485) (lf 155655) (lf 155655)) (node (lf 12013887651) (lf 9150611981338590085174) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 1103492970520854566) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040706222) (lf 999880487445200916) (lf 16040706222) (lf 16040706222))) (node (node (lf 352267) (lf 100062672109579) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 9150593983432754987092) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 134705745264708) (lf 6375989323) (lf 6375989323)) (node (lf 2056379) (lf 1044925283838492698) (lf 2056379) (lf 2056379))) (node (node (lf 14026940557) (lf 7527091322972686172188) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957927) (lf 134699569905676) (lf 101717107957927) (lf 101717107957927)) (node (lf 135254830104774) (lf 882780298318970888) (lf 135254830104774) (lf 135254830104774)) (node (lf 3195163) (lf 127555698196516) (lf 3195163) (lf 3195163))) (node (node (lf 85231410240267290920763402) (lf 1116987273641803820) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140750240579768) (lf 765696606900404250) (lf 140750240579768) (lf 140750240579768)) (node (lf 15504007331) (lf 666609716570521612) (lf 15504007331) (lf 15504007331)) (node (lf 3260753) (lf 127558248497246) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1597575) (lf 85771235524636) (lf 1597575) (lf 1597575)) (node (lf 125355399856260) (lf 1008908578226700346) (lf 125355399856260) (lf 125355399856260)) (node (lf 936859236700815496) (lf 1130517867088445482) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13651122103079349665842) (lf 1044949472692011028) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 95118293082253) (lf 918844280247222279) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 1117015860944126048) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 138004280197194) (lf 5436448841) (lf 5436448841)) (node (lf 25636356158) (lf 8191210137324945391642) (lf 25636356158) (lf 25636356158))) (node (node (lf 12013723795) (lf 954848890023739420) (lf 12013723795) (lf 12013723795)) (node (lf 1515703) (lf 1130525561656688652) (lf 1515703) (lf 1515703)) (node (lf 52232909840411) (lf 828753600028393480) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424553) (lf 855785095410728998) (lf 3424553) (lf 3424553))) (node (node (lf 18143888236565) (lf 981896874993221684) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 137999849668640) (lf 1613893) (lf 1613893)) (node (lf 9003056068993060733092) (lf 747674506507845644) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473755) (lf 1044946177512521798) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483200005) (lf 981879282806915079) (lf 2483200005) (lf 2483200005)) (node (lf 3288653861) (lf 9150539933640156676168) (lf 3288653861) (lf 3288653861)) (node (lf 8043708269824413548682) (lf 138000521166896) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9224480056518695862450) (lf 738672808166719510) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 385031) (lf 119856096428122) (lf 385031) (lf 385031)) (node (lf 16040583343) (lf 1130488177992351752) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229187940496) (lf 16846274792) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3449251) (lf 127555160375328) (lf 3449251) (lf 3449251))) (node (node (lf 14295408773) (lf 981879282806980652) (lf 14295408773) (lf 14295408773)) (node (lf 9224227824150619963546) (lf 138001058529300) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123710025195727) (lf 936849886690279432) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408183) (lf 1071971071664193574) (lf 3408183) (lf 3408183))) (node (node (lf 4228128799) (lf 123152416636980) (lf 4228128799) (lf 4228128799)) (node (lf 117111478853765) (lf 138003608223776) (lf 117111478853765) (lf 117111478853765)) (node (lf 127008828350631) (lf 7231916387398939181068) (lf 127008828350631) (lf 127008828350631)) (lf 3506533))) (node (node (node (lf 319495) (lf 136348502523956) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 9150566957436944203852) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082829) (lf 16443572408) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130791) (lf 1071971070590451734) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695903) (lf 136347495776263) (lf 1695903) (lf 1695903)) (node (lf 12550824083) (lf 1130512367248523272) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486623812) (lf 7010438362724686807048) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3211535) (lf 828753601907441700) (lf 3211535) (lf 3211535))) (node (node (lf 12282224791) (lf 9150503889449974857772) (lf 12282224791) (lf 12282224791)) (node (lf 12819325111) (lf 1130500273559961622) (lf 12819325111) (lf 12819325111)) (node (lf 140752589668560) (lf 1071971069650927624) (lf 140752589668560) (lf 140752589668560)) (node (lf 3342661) (lf 127555160703024) (lf 3342661) (lf 3342661))) (node (node (lf 10625756950164884652048) (lf 8412634131997808754742) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12027736542807803314182) (lf 1103496268921569316) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108541542600) (lf 1044949472155140108) (lf 128108541542600) (lf 128108541542600)) (lf 3457393)))) (node (node (node (node (lf 286739) (lf 3473789) (lf 286739) (lf 286739)) (node (lf 3557072931) (lf 8043681238323460374586) (lf 3557072931) (lf 3557072931)) (node (lf 48933703852041) (lf 134701315194918) (lf 48933703852041) (lf 48933703852041)) (node (lf 3014704) (lf 1044926382947483668) (lf 3014704) (lf 3014704))) (node (node (lf 1400971) (lf 1116992771199516683) (lf 1400971) (lf 1400971)) (node (lf 103915728511141) (lf 9150621005030519259220) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966989007) (lf 1130514570432561222) (lf 14966989007) (lf 14966989007)) (node (lf 2056381) (lf 1044926383350136858) (lf 2056381) (lf 2056381))) (node (node (lf 936845489248239752) (lf 7379535384781250838556) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 135802505339063) (lf 1103473177566429196) (lf 135802505339063) (lf 135802505339063)) (node (lf 135254830006422) (lf 6272631650169745866760) (lf 135254830006422) (lf 135254830006422)) (node (lf 3375389) (lf 7674737337554715590692) (lf 3375389) (lf 3375389))) (node (node (lf 102815008792731) (lf 981884780365135924) (lf 102815008792731) (lf 102815008792731)) (node (lf 1597507) (lf 1130507970409906202) (lf 1597507) (lf 1597507)) (node (lf 1603345245797105700) (lf 6051207673089068548108) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3424597) (lf 1071971073274806334) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335443) (lf 954848892238331932) (lf 1335443) (lf 1335443)) (node (lf 3691372583) (lf 9150620990736868098106) (lf 3691372583) (lf 3691372583)) (node (lf 1663051) (lf 138004682588202) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 693636808134836246) (lf 2007251) (lf 2007251))) (node (node (lf 112710479093893) (lf 109960491778120) (lf 112710479093893) (lf 112710479093893)) (node (lf 3154468903) (lf 137999045009434) (lf 3154468903) (lf 3154468903)) (node (lf 114912858317001) (lf 127557308424272) (lf 114912858317001) (lf 114912858317001)) (node (lf 3162371) (lf 747687700647411744) (lf 3162371) (lf 3162371))) (node (node (lf 7748434236364146507923) (lf 8412724189696705167388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 1103464382010146836) (lf 1531963) (lf 1531963)) (node (lf 1558295504352788506) (lf 1044926382142177288) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244331) (lf 936849888703545382) (lf 3244331) (lf 3244331))) (node (node (lf 1279039888305635348) (lf 981901273039798324) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 55531042086981) (lf 16443179040) (lf 55531042086981) (lf 55531042086981)) (node (lf 56631493189671) (lf 76971719786508) (lf 56631493189671) (lf 56631493189671)) (node (lf 3277151) (lf 127556637098054) (lf 3277151) (lf 3277151)))) (node (node (node (lf 10000343173) (lf 1116987274916986924) (lf 10000343173) (lf 10000343173)) (node (lf 162730942447652) (lf 8412724213885960978504) (lf 162730942447652) (lf 162730942447652)) (node (lf 981897982089117834) (lf 130853695823920) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 958549) (lf 828755799991205910) (lf 958549) (lf 958549))) (node (node (lf 1187979) (lf 123154362876000) (lf 1187979) (lf 1187979)) (node (lf 3288702993) (lf 1130493675550572552) (lf 3288702993) (lf 3288702993)) (node (lf 1745107) (lf 6051162634893771505672) (lf 1745107) (lf 1745107)) (node (lf 3178761) (lf 127556100014112) (lf 3178761) (lf 3178761))) (node (node (lf 10256632915856606773254) (lf 7822239236948668891180) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12685107373) (lf 1130514567077117972) (lf 12685107373) (lf 12685107373)) (node (lf 14967070927) (lf 7453367386077380771848) (lf 14967070927) (lf 14967070927)) (node (lf 3391803) (lf 792726998811541546) (lf 3391803) (lf 3391803))) (node (node (lf 6375596059) (lf 126450951569460) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311429) (lf 1130494776941264932) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805189808295) (lf 882806691430170636) (lf 135805189808295) (lf 135805189808295)) (lf 3424615))) (node (node (node (lf 1368199) (lf 900819990092513334) (lf 1368199) (lf 1368199)) (node (lf 837765199746654346) (lf 1026932872340865100) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 114912724033677) (lf 1130511271360757822) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781943) (lf 101165404782618) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140957193) (lf 7527046286976412385308) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460461703188) (lf 1130517864806744072) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 117112149942421) (lf 6051225685288554807304) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326223) (lf 828755800930730020) (lf 3326223) (lf 3326223))) (node (node (lf 12416360585) (lf 954857686116761644) (lf 12416360585) (lf 12416360585)) (node (lf 12819292319) (lf 1130512368188047382) (lf 12819292319) (lf 12819292319)) (node (lf 17181712592) (lf 5682263784414951669772) (lf 17181712592) (lf 17181712592)) (node (lf 3260743) (lf 107764488273988) (lf 3260743) (lf 3260743))) (node (node (lf 1297089471455658000) (lf 8412670160794827784246) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 13893181639) (lf 134706147655716) (lf 13893181639) (lf 13893181639)) (node (lf 199018786078794) (lf 6051225691885624573972) (lf 199018786078794) (lf 199018786078794)) (lf 3391859)))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 3557072901) (lf 918836585679126586) (lf 3557072901) (lf 3557072901)) (node (lf 110514274869385) (lf 134706147672102) (lf 110514274869385) (lf 110514274869385)) (node (lf 958563) (lf 127555698065428) (lf 958563) (lf 958563))) (node (node (lf 24740957921293) (lf 954865384912748602) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915460010125) (lf 1026940568922259546) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714443) (lf 1130525565549002822) (lf 16040714443) (lf 16040714443)) (node (lf 2007277) (lf 7305703371390492999706) (lf 2007277) (lf 2007277))) (node (node (lf 1812127763) (lf 9150422815860589019164) (lf 1812127763) (lf 1812127763)) (node (lf 100617327796375) (lf 1130500272888872972) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865737) (lf 7231862342004387381256) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178785) (lf 936838888352776228) (lf 3178785) (lf 3178785))) (node (node (lf 120409073901723) (lf 102261695397940) (lf 120409073901723) (lf 120409073901723)) (node (lf 13356277955) (lf 1103496268250480666) (lf 13356277955) (lf 13356277955)) (node (lf 130307497681093) (lf 6051225687487578062860) (lf 130307497681093) (lf 130307497681093)) (node (lf 3178841) (lf 7674755369545411149892) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1089541) (lf 85771235967004) (lf 1089541) (lf 1089541)) (node (lf 127005338427555) (lf 8486421118188385828936) (lf 127005338427555) (lf 127005338427555)) (node (lf 58829040083011) (lf 1130511270421233712) (lf 58829040083011) (lf 58829040083011)) (node (lf 2023635) (lf 7305604289999667413014) (lf 2023635) (lf 2023635))) (node (node (lf 7526974222789667537028) (lf 1117004867103031372) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 138002668888144) (lf 11879702695) (lf 11879702695)) (node (lf 114912724066449) (lf 138004682899536) (lf 114912724066449) (lf 114912724066449)) (node (lf 3227907) (lf 999889283538255904) (lf 3227907) (lf 3227907))) (node (node (lf 46732801122309) (lf 1026906484061798428) (lf 46732801122309) (lf 46732801122309)) (node (lf 1414162721943142426) (lf 1103472078591655956) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1126021967331868826) (lf 828759097586614280) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3457325) (lf 130854233096230) (lf 3457325) (lf 3457325))) (node (node (lf 86321998758028) (lf 1117009263874179124) (lf 86321998758028) (lf 86321998758028)) (node (lf 125907571876035) (lf 138001863180320) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108608643271) (lf 738667310608580620) (lf 128108608643271) (lf 128108608643271)) (node (lf 3440993) (lf 130855843070032) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074117765) (lf 102263909990452) (lf 11074117765) (lf 11074117765)) (node (lf 32438747488291) (lf 9150611991234194735176) (lf 32438747488291) (lf 32438747488291)) (node (lf 42336231399437) (lf 134703329247300) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007253) (lf 1044931880639922198) (lf 2007253) (lf 2007253))) (node (node (lf 1695889) (lf 1117015860944044043) (lf 1695889) (lf 1695889)) (node (lf 1466419) (lf 1103478674856214536) (lf 1466419) (lf 1466419)) (node (lf 1794259) (lf 7453115184498247565320) (lf 1794259) (lf 1794259)) (node (lf 3326217) (lf 127556502716448) (lf 3326217) (lf 3326217))) (node (node (lf 10256632915856606773254) (lf 8043618180232095678508) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12684992669) (lf 1130488178931875862) (lf 12684992669) (lf 12684992669)) (node (lf 53332690018385) (lf 7674737322161552801800) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244351) (lf 8191291210914331230250) (lf 3244351) (lf 3244351))) (node (node (lf 10671579287) (lf 8043618185729653817398) (lf 10671579287) (lf 10671579287)) (node (lf 8412634141899923931268) (lf 134702523777060) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076843046387410583718) (lf 7305793435686459179020) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391851))) (node (node (node (lf 9740205138888510980100) (lf 954863185889493046) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 8265123246295321624660) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062963875027697804) (lf 138001460691006) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 206716307161204) (lf 127553683849242) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 2214731785) (lf 9150359765465805717532) (lf 2214731785) (lf 2214731785)) (node (lf 34638307680279) (lf 138004279656456) (lf 34638307680279) (lf 34638307680279)) (node (lf 134154714382484) (lf 7010456377123196321800) (lf 134154714382484) (lf 134154714382484)) (node (lf 3326229) (lf 765702102512386084) (lf 3326229) (lf 3326229))) (node (node (lf 101165137297544) (lf 981879283881033772) (lf 101165137297544) (lf 101165137297544)) (node (lf 12819341489) (lf 1130525562327777302) (lf 12819341489) (lf 12819341489)) (node (lf 7181492323) (lf 6272559594774731063308) (lf 7181492323) (lf 7181492323)) (node (lf 3195211) (lf 127556637884486) (lf 3195211) (lf 3195211))) (node (node (lf 2886000675) (lf 8412697182392592056374) (lf 2886000675) (lf 2886000675)) (node (lf 15503843527) (lf 1130500274633703462) (lf 15503843527) (lf 15503843527)) (node (lf 1630361895557480490) (lf 693635712381304852) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3408249))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 1008906379203444790) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 1130511269750145062) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040902862) (lf 882786895388737556) (lf 16040902862) (lf 16040902862))) (node (node (lf 1138699) (lf 1035927978913873974) (lf 1138699) (lf 1138699)) (node (lf 1351106279510458380) (lf 8412724220483030745172) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436465223) (lf 1130512371275055172) (lf 5436465223) (lf 5436465223)) (node (lf 1121531563521933496) (lf 7231862351899992031258) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5436219409) (lf 1116978477548339228) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578646) (lf 1130485979237498892) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14966907031) (lf 738665108095631368) (lf 14966907031) (lf 14966907031)) (node (lf 3293463) (lf 7453277329477995986980) (lf 3293463) (lf 3293463))) (node (node (lf 50031738724379) (lf 1026915280154820652) (lf 50031738724379) (lf 50031738724379)) (node (lf 17248493745) (lf 137999044313114) (lf 17248493745) (lf 17248493745)) (node (lf 15369789635) (lf 7305577262904345001996) (lf 15369789635) (lf 15369789635)) (node (lf 3490125) (lf 130855843856464) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1138823) (lf 3539327) (lf 1138823) (lf 1138823)) (node (lf 94569074278532) (lf 8486484160886587736122) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912455598217) (lf 1130511270018580522) (lf 114912455598217) (lf 114912455598217)) (node (lf 811091) (lf 7674755343157132083220) (lf 811091) (lf 811091))) (node (node (lf 81000833945388945089052676) (lf 102263641948218) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488486540) (lf 1026943867457142880) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 1130517869235929162) (lf 1712209) (lf 1712209)) (node (lf 25636552798) (lf 936849887898239002) (lf 25636552798) (lf 25636552798))) (node (node (lf 12013707411) (lf 918820093004709916) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 1130514566540247052) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691900407449987481672) (lf 1071946880394756104) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3227943) (lf 7305703377987562766374) (lf 3227943) (lf 3227943))) (node (node (lf 8043618171440365453450) (lf 109958276907060) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14161633475) (lf 134701180551200) (lf 14161633475) (lf 14161633475)) (node (lf 130307497435301) (lf 693631314334793740) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359067) (lf 999906875724726340) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409392645) (lf 819749699509993516) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981061849222) (lf 8412670170690432434248) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416455883) (lf 1103496269726875696) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859795) (lf 6272631657866327261206) (lf 1859795) (lf 1859795))) (node (node (lf 385041) (lf 1117009264881107028) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 1103464381204840456) (lf 16040452267) (lf 16040452267)) (node (lf 941365585509941392) (lf 138004280361054) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3318163) (lf 127554489204768) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670547) (lf 900814488306352172) (lf 117108525670547) (lf 117108525670547)) (node (lf 102816351084699) (lf 1103478675661520916) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510338079) (lf 792708307113869320) (lf 6510338079) (lf 6510338079)) (node (lf 3473717) (lf 891803991590617126) (lf 3473717) (lf 3473717))) (node (node (lf 1302559) (lf 1117012562409111604) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 16442392608) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608413863) (lf 828755799320117260) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391845) (lf 15973810264) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1105927) (lf 125353386082356) (lf 1105927) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 954875278302806092) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1495239061920055308) (lf 138002669437008) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 974951) (lf 1044943975268007958) (lf 974951) (lf 974951))) (node (node (lf 1433735) (lf 1117019160485757030) (lf 1433735) (lf 1433735)) (node (lf 12282388643) (lf 1103489669972656136) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 6051207670890045292552) (lf 1744981) (lf 1744981)) (node (lf 3293453) (lf 15973810208) (lf 3293453) (lf 3293453))) (node (node (lf 1499287) (lf 900814490588217388) (lf 1499287) (lf 1499287)) (node (lf 4228341807) (lf 1130494776001740822) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401457250336) (lf 1044946173351772168) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178821) (lf 1044942877501194288) (lf 3178821) (lf 3178821))) (node (node (lf 14966841503) (lf 900819988146356278) (lf 14966841503) (lf 14966841503)) (node (lf 56630151028807) (lf 1103490771363348516) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835915977) (lf 7453376395475658784780) (lf 136904835915977) (lf 136904835915977)) (lf 3375473)))) (node (node (node (node (lf 155659) (lf 3391869) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 1035927976967716918) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852101) (lf 1130514568285077542) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407076245678) (lf 7674584206371291693076) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 614411) (lf 100064887128118) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 1026937270387376212) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 138004280148036) (lf 6375989319) (lf 6375989319)) (node (lf 3113076) (lf 828753601236353050) (lf 3113076) (lf 3113076))) (node (node (lf 11879456905) (lf 8264961085922410414108) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957911) (lf 137998104789004) (lf 101717107957911) (lf 101717107957911)) (node (lf 122059885166742) (lf 74772696530952) (lf 122059885166742) (lf 122059885166742)) (node (lf 3244315) (lf 7305793448880598712356) (lf 3244315) (lf 3244315))) (node (node (lf 85232590831888008332066826) (lf 900819985864507444) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140750240579760) (lf 1130496975293464602) (lf 140750240579760) (lf 140750240579760)) (node (lf 1035953273856082082) (lf 8191020978444014092300) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342673) (lf 130856783380574) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1204363) (lf 819740903148535836) (lf 1204363) (lf 1204363)) (node (lf 1026915284114751620) (lf 9150593969139103825978) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8560226109437932765320) (lf 138000118513706) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2023669) (lf 127553281654804) (lf 2023669) (lf 2023669))) (node (node (lf 112710479126669) (lf 954873081225707592) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719403) (lf 9150621013826612281444) (lf 3288719403) (lf 3288719403)) (node (lf 6510223437) (lf 138004682850378) (lf 6510223437) (lf 6510223437)) (node (lf 17249018081) (lf 891797394520850458) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161207443) (lf 9150539909450900865052) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 134705744805900) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224275530) (lf 7231871349203642138632) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3457321) (lf 882806693175001126) (lf 3457321) (lf 3457321))) (node (node (lf 18143888236557) (lf 1008918473160097844) (lf 18143888236557) (lf 18143888236557)) (node (lf 46734412161093) (lf 138000118136864) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074083391570215076) (lf 101164465258508) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490139) (lf 936857580050448454) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630683653) (lf 981879286095626284) (lf 4630683653) (lf 4630683653)) (node (lf 2617548809) (lf 8265123239698251857992) (lf 2617548809) (lf 2617548809)) (node (lf 927853687049044106) (lf 1130525564072607792) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007157) (lf 828753600967917590) (lf 2007157) (lf 2007157))) (node (node (lf 647199) (lf 1117012563684425818) (lf 647199) (lf 647199)) (node (lf 8781505959783715651750) (lf 134699301470216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 5460866824533992112136) (lf 1728595) (lf 1728595)) (node (lf 3482023) (lf 104465953177632) (lf 3482023) (lf 3482023))) (node (node (lf 117108525670533) (lf 1008900880973856812) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224218816401005428890) (lf 1130507970007253012) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025195679) (lf 127555697967112) (lf 123710025195679) (lf 123710025195679)) (node (lf 3424567) (lf 127554489614374) (lf 3424567) (lf 3424567))) (node (node (lf 6375612447) (lf 1117015860944044084) (lf 6375612447) (lf 6375612447)) (node (lf 125907571875973) (lf 16443572256) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726941383) (lf 792710506137124876) (lf 135805726941383) (lf 135805726941383)) (lf 3539301))) (node (node (node (lf 581639) (lf 136348770959412) (lf 581639) (lf 581639)) (node (lf 102816082649251) (lf 1008918473831350348) (lf 102816082649251) (lf 102816082649251)) (node (lf 130305886871749) (lf 16846225592) (lf 130305886871749) (lf 130305886871749)) (node (lf 2040055) (lf 1044957169407737878) (lf 2040055) (lf 2040055))) (node (node (lf 1695919) (lf 136348770959466) (lf 1695919) (lf 1695919)) (node (lf 837769598262853778) (lf 1103492968507588616) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12544308436063486623764) (lf 7305586267904576503816) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3244303) (lf 7305658340891777351716) (lf 3244303) (lf 3244303))) (node (node (lf 10134659209) (lf 8043735273822407524396) (lf 10134659209) (lf 10134659209)) (node (lf 12819325103) (lf 138001058545686) (lf 12819325103) (lf 12819325103)) (node (lf 15101313232) (lf 127552476348424) (lf 15101313232) (lf 15101313232)) (node (lf 3162439) (lf 130857454403632) (lf 3162439) (lf 3162439))) (node (node (lf 1297089471455674396) (lf 918834386655871030) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 12027736546106405347334) (lf 134701180977188) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 136355080093896) (lf 127552744783884) (lf 136355080093896) (lf 136355080093896)) (lf 3482023)))) (node (node (node (node (lf 548883) (lf 3506557) (lf 548883) (lf 548883)) (node (lf 6778298403) (lf 900822187169611834) (lf 6778298403) (lf 6778298403)) (node (lf 12101460473106039078920) (lf 137999850078246) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 24696717360) (lf 1044928581970771988) (lf 24696717360) (lf 24696717360))) (node (node (lf 1663115) (lf 1116992772475125814) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 1117009263874359380) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 1130517868967493702) (lf 16040730831) (lf 16040730831)) (node (lf 2105589) (lf 828755800259641370) (lf 2105589) (lf 2105589))) (node (node (lf 1204243) (lf 7527109337371195686940) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 1130494775330652172) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568218308758) (lf 6493992579054663139336) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3440925) (lf 891802892078989348) (lf 3440925) (lf 3440925))) (node (node (lf 102814874558611) (lf 1008906378532012084) (lf 102814874558611) (lf 102814874558611)) (node (lf 4765294659) (lf 1130511268944838682) (lf 4765294659) (lf 4765294659)) (node (lf 13134604253569890156580) (lf 6272568601973985820684) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3473749) (lf 7674737355146901635140) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597587) (lf 981870490002604060) (lf 1597587) (lf 1597587)) (node (lf 6912598055) (lf 1116994970223198266) (lf 6912598055) (lf 6912598055)) (node (lf 50033081294923) (lf 134702523875376) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007219) (lf 6051225692985136201750) (lf 2007219) (lf 2007219))) (node (node (lf 112711552835717) (lf 1117002668079775816) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243499) (lf 138000521404464) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573325) (lf 134705745363024) (lf 123709085573325) (lf 123709085573325)) (node (lf 3187075) (lf 792723697592205344) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 8486511165991677591580) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 1130485979774369812) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 1071947979906400264) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260715) (lf 101166210547750) (lf 3260715) (lf 3260715))) (node (node (lf 1279038238836817932) (lf 1008922871206674484) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926090784102505085681668) (lf 16845832224) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1612353544697692230) (lf 127552744325132) (lf 1612353544697692230) (lf 1612353544697692230)) (node (lf 3318163) (lf 130857454583878) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 100064618266676) (lf 11074084997) (lf 11074084997)) (node (lf 162730942447624) (lf 1008916274808094792) (lf 162730942447624) (lf 162730942447624)) (node (lf 1679437) (lf 134706147754032) (lf 1679437) (lf 1679437)) (node (lf 958517) (lf 1044928582104989718) (lf 958517) (lf 958517))) (node (node (lf 1187975) (lf 123154631311456) (lf 1187975) (lf 1187975)) (node (lf 11879702701) (lf 1103473177297993736) (lf 11879702701) (lf 11879702701)) (node (lf 14698586323) (lf 6124949611188743929864) (lf 14698586323) (lf 14698586323)) (node (lf 3211529) (lf 936856480001851424) (lf 3211529) (lf 3211529))) (node (node (lf 1252017190627065862) (lf 8264961094718503436332) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12685107357) (lf 134705744871444) (lf 12685107357) (lf 12685107357)) (node (lf 14967070879) (lf 7674728314962298044424) (lf 14967070879) (lf 14967070879)) (node (lf 3440955) (lf 1044931881982099498) (lf 3440955) (lf 3440955))) (node (node (lf 4228112407) (lf 1117019159478976564) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 1130496975964553252) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870068535266394310) (lf 909828289194442764) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457383))) (node (node (node (lf 1630343) (lf 900819990360948790) (lf 1630343) (lf 1630343)) (node (lf 837764100167843978) (lf 9150611993433217990732) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306155323533) (lf 1130512370872401982) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023607) (lf 855768595756744730) (lf 2023607) (lf 2023607))) (node (node (lf 2214731789) (lf 8043555121041219354652) (lf 2214731789) (lf 2214731789)) (node (lf 11363716796102272647188) (lf 134699301928968) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 134154714497220) (lf 6272586614173472079880) (lf 134154714497220) (lf 134154714497220)) (node (lf 3178773) (lf 7010528450110397169700) (lf 3178773) (lf 3178773))) (node (node (lf 101165137297544) (lf 9150539918246993887276) (lf 101165137297544) (lf 101165137297544)) (node (lf 105015911309471) (lf 1130514567211335702) (lf 105015911309471) (lf 105015911309471)) (node (lf 1859683) (lf 666609712812425228) (lf 1859683) (lf 1859683)) (node (lf 3342663) (lf 127556503666756) (lf 3342663) (lf 3342663))) (node (node (lf 1335331) (lf 954863183674900534) (lf 1335331) (lf 1335331)) (node (lf 127007486189767) (lf 138004682539044) (lf 127007486189767) (lf 127007486189767)) (node (lf 199018786078762) (lf 828747003763834900) (lf 199018786078762) (lf 199018786078762)) (lf 3424627)))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 1138821) (lf 1138821)) (node (lf 6778429477) (lf 9150503897146556252218) (lf 6778429477) (lf 6778429477)) (node (lf 128107132035271) (lf 138004682555430) (lf 128107132035271) (lf 128107132035271)) (node (lf 958515) (lf 1044939577087213588) (lf 958515) (lf 958515))) (node (node (lf 42334217707533) (lf 981886982408585274) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739076749) (lf 9150612001129799385178) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 134705745281094) (lf 14966972615) (lf 14966972615)) (node (lf 2007229) (lf 792718202718519322) (lf 2007229) (lf 2007229))) (node (node (lf 3422773267) (lf 8265042150715703230492) (lf 3422773267) (lf 3422773267)) (node (lf 105015642742935) (lf 138001058463756) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769417) (lf 7305649318299359805448) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211553) (lf 130857454305316) (lf 3211553) (lf 3211553))) (node (node (lf 120409073868947) (lf 1116994970222805044) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624713411) (lf 1130517866014703642) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 6125012663782550487052) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211609) (lf 909834882774548548) (lf 3211609) (lf 3211609)))) (node (node (node (lf 872488965) (lf 1116978478823964700) (lf 872488965) (lf 872488965)) (node (lf 127005875298467) (lf 918844282260521032) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979623499) (lf 1103490772168654896) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023603) (lf 693636811892932630) (lf 2023603) (lf 2023603))) (node (node (lf 7527046280383705464964) (lf 1008922873824018516) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 16846274677) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556881) (lf 134705073340504) (lf 123709085556881) (lf 123709085556881)) (node (lf 3252619) (lf 127554354970656) (lf 3252619) (lf 3252619))) (node (node (lf 10182836931262867980292) (lf 9150611967044938924060) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105016045559979) (lf 1130493676355878932) (lf 105016045559979) (lf 105016045559979)) (node (lf 1126021967331803290) (lf 7010555456314998652936) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3522861) (lf 1044939578295173158) (lf 3522861) (lf 3522861))) (node (node (lf 103364630364308) (lf 1008926169741606964) (lf 103364630364308) (lf 103364630364308)) (node (lf 117111747289283) (lf 134703462531104) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108608643239) (lf 1044925282898968588) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490145) (lf 1044957173300052048) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221601413) (lf 109960223064116) (lf 13221601413) (lf 13221601413)) (node (lf 58827831894059) (lf 9150620998433449492552) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388872717) (lf 134703463465030) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023543) (lf 127555698081814) (lf 2023543) (lf 2023543))) (node (node (lf 1302667) (lf 1117015862219309152) (lf 1302667) (lf 1302667)) (node (lf 3691421747) (lf 1130500272620437512) (lf 3691421747) (lf 3691421747)) (node (lf 1728707) (lf 630578720528236552) (lf 1728707) (lf 1728707)) (node (lf 3178765) (lf 127556636950560) (lf 3178765) (lf 3178765))) (node (node (lf 12282159251) (lf 9150422824656682041388) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 137998775877654) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 891787498916200456) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277119) (lf 127555698294832) (lf 3277119) (lf 3277119))) (node (node (lf 12819095707) (lf 837769593363054646) (lf 12819095707) (lf 12819095707)) (node (lf 8412670170696942895236) (lf 138001058660388) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266164902) (lf 7453367388276404027404) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3441003))) (node (node (node (lf 9731907717) (lf 981884783653765174) (lf 9731907717) (lf 9731907717)) (node (lf 26941055131661) (lf 8412697198885266473044) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062962225558880396) (lf 1130525565012131902) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1693419988264583256) (lf 6125057707475405668378) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3288473609) (lf 900805692213329948) (lf 3288473609) (lf 3288473609)) (node (lf 34638307581975) (lf 134706147426312) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967005383) (lf 7305604282303086018568) (lf 14967005383) (lf 14967005383)) (node (lf 3162391) (lf 1044928583044513828) (lf 3162391) (lf 3162391))) (node (node (lf 12349259912) (lf 9150566939844758159404) (lf 12349259912) (lf 12349259912)) (node (lf 12819308721) (lf 134705744887830) (lf 12819308721) (lf 12819308721)) (node (lf 7181459523) (lf 6493920523659648335884) (lf 7181459523) (lf 7181459523)) (node (lf 3260747) (lf 936859785516154954) (lf 3260747) (lf 3260747))) (node (node (lf 11208532131) (lf 981884781439172662) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 134702523793446) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676941) (lf 1071941383641841684) (lf 15906676941) (lf 15906676941)) (lf 3424633))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 9150593966940080570422) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852103) (lf 1103490771497566246) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040902830) (lf 936830091722489876) (lf 16040902830) (lf 16040902830))) (node (node (lf 106507) (lf 1035927979182309430) (lf 106507) (lf 106507)) (node (lf 1351104630041640972) (lf 8486511196778003169364) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6376005711) (lf 134703328460868) (lf 6376005711) (lf 6376005711)) (node (lf 1153058410180968632) (lf 7305649328194964455450) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 9731940489) (lf 6863008536317934354460) (lf 9731940489) (lf 9731940489)) (node (lf 11437512780695877238806) (lf 1103466580496564236) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16577716375) (lf 747672307484590088) (lf 16577716375) (lf 16577716375)) (node (lf 3326231) (lf 792723700276658212) (lf 3326231) (lf 3326231))) (node (node (lf 50031738740763) (lf 9150611975841031946284) (lf 50031738740763) (lf 50031738740763)) (node (lf 104466222612656) (lf 1130493676758532122) (lf 104466222612656) (lf 104466222612656)) (node (lf 15369789603) (lf 7453151215494289850380) (lf 15369789603) (lf 15369789603)) (node (lf 3178833) (lf 15570763864) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1204359) (lf 94567060045835) (lf 1204359) (lf 1204359)) (node (lf 125355869642914) (lf 981886980462428218) (lf 125355869642914) (lf 125355869642914)) (node (lf 128106595131529) (lf 1130512369530224682) (lf 128106595131529) (lf 128106595131529)) (node (lf 811059) (lf 1071967771921301524) (lf 811059) (lf 811059))) (node (node (lf 81000834017446539126980612) (lf 102263910383674) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 9150612004428334268512) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223439) (lf 138002265997386) (lf 6510223439) (lf 6510223439)) (node (lf 25636552766) (lf 101165405241370) (lf 25636552766) (lf 25636552766))) (node (node (lf 14161191059) (lf 9150503880653881835548) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 936825696159399948) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 6272640657369000624136) (lf 1794139) (lf 1794139)) (node (lf 3260711) (lf 792724799788285990) (lf 3260711) (lf 3260711))) (node (node (lf 8043618172539877081226) (lf 1117002666804314164) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235375299) (lf 137999715434528) (lf 15235375299) (lf 15235375299)) (node (lf 9003074085041039229124) (lf 1044919785340747788) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391835) (lf 127556502880324) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483134469) (lf 837764098019508268) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981531652230) (lf 8486457146985404858440) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410282221763) (lf 1130517867491098672) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859763) (lf 6493992586751244533782) (lf 1859763) (lf 1859763))) (node (node (lf 647185) (lf 1117009265149542484) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 1130485978969063432) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322190992) (lf 138004683014238) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3350935) (lf 130853024088096) (lf 3350935) (lf 3350935))) (node (node (lf 10537312389) (lf 918828887084269612) (lf 10537312389) (lf 10537312389)) (node (lf 9224227824150620029098) (lf 1130500273425743892) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12913153249393756454942) (lf 1044931879700398088) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522869) (lf 1044943976341749798) (lf 3522869) (lf 3522869))) (node (node (lf 2214846491) (lf 1026943867054456884) (lf 2214846491) (lf 2214846491)) (node (lf 112713432342661) (lf 16845045792) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407143526599) (lf 765688908372852748) (lf 131407143526599) (lf 131407143526599)) (lf 3424613))) (node (node (node (lf 73735) (lf 126452897726516) (lf 73735) (lf 73735)) (node (lf 96218878664867) (lf 9150539935839179931724) (lf 96218878664867) (lf 96218878664867)) (node (lf 114912724082885) (lf 16443179096) (lf 114912724082885) (lf 114912724082885)) (node (lf 974903) (lf 1044946174291296278) (lf 974903) (lf 974903))) (node (node (lf 1695879) (lf 1117019159478976523) (lf 1695879) (lf 1695879)) (node (lf 12282388627) (lf 1130511267736879112) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 6124994647185017716744) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326221) (lf 6272640672762163413028) (lf 3326221) (lf 3326221))) (node (node (lf 10671546515) (lf 9150485875051465343020) (lf 10671546515) (lf 10671546515)) (node (lf 4228309039) (lf 1130496975025029142) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401054597152) (lf 936823495189987336) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195205) (lf 891809489148756016) (lf 3195205) (lf 3195205))) (node (node (lf 999903581552459926) (lf 9150485880549023481910) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12027628456416746422278) (lf 1130512369127571492) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 136904835899593) (lf 1044943974596919308) (lf 136904835899593) (lf 136904835899593)) (lf 3408241)))) (node (node (node (node (lf 286731) (lf 3416479) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 9150620988537844842550) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120437257) (lf 1103496269055787046) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407076245678) (lf 828753600833699860) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1155211) (lf 1116992771199516679) (lf 1155211) (lf 1155211)) (node (lf 130304007577771) (lf 9150611997831264501844) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448523) (lf 134706147917892) (lf 14027448523) (lf 14027448523)) (node (lf 2105595) (lf 7305658335394219212826) (lf 2105595) (lf 2105595))) (node (node (lf 14026940553) (lf 819740901202378780) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091751) (lf 1103472078054785036) (lf 105015777091751) (lf 105015777091751)) (node (lf 135254830104726) (lf 127552475889672) (lf 135254830104726) (lf 135254830104726)) (node (lf 3277083) (lf 7453367401470543560740) (lf 3277083) (lf 3277083))) (node (node (lf 85232590957989897477251082) (lf 918834384642424884) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 140750240546992) (lf 1130500273828397082) (lf 140750240546992) (lf 140750240546992)) (node (lf 1876069) (lf 1044916486805815308) (lf 1876069) (lf 1876069)) (node (lf 3375445) (lf 15973810360) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335435) (lf 819740903416971292) (lf 1335435) (lf 1335435)) (node (lf 125355869642884) (lf 1026922976736215098) (lf 125355869642884) (lf 125355869642884)) (node (lf 1044945627757707400) (lf 1130525563669954602) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2056437) (lf 1071978767037743124) (lf 2056437) (lf 2056437))) (node (node (lf 112711552868493) (lf 1008916276754251848) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719399) (lf 1117018059967381604) (lf 3288719399) (lf 3288719399)) (node (lf 6510223433) (lf 1103503968455868496) (lf 6510223433) (lf 6510223433)) (node (lf 2105593) (lf 1044943975536443418) (lf 2105593) (lf 2105593))) (node (node (lf 12013756563) (lf 981870487788011548) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 134706147459084) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224275482) (lf 7305658325498614562824) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162411) (lf 891813892429758502) (lf 3162411) (lf 3162411))) (node (node (lf 15944730714125) (lf 112157300195380) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505183301) (lf 134701985955872) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041038983332) (lf 855760899175350284) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3162463) (lf 1044949476047454278) (lf 3162463) (lf 3162463)))) (node (node (node (lf 4630814725) (lf 1026915282100977708) (lf 4630814725) (lf 4630814725)) (node (lf 3288653833) (lf 981894677043822664) (lf 3288653833) (lf 3288653833)) (node (lf 981897982156300426) (lf 134705745100848) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 991349) (lf 747680007421476886) (lf 991349) (lf 991349))) (node (node (lf 647215) (lf 1026943869403299936) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 137997836353544) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 5682227753418909384712) (lf 6107603027) (lf 6107603027)) (node (lf 3547567) (lf 114361557975072) (lf 3547567) (lf 3547567))) (node (node (lf 954848892909928580) (lf 1116987273641361452) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227823600260169882) (lf 1103489670777962516) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101321423) (lf 1044939576281907208) (lf 15101321423) (lf 15101321423)) (node (lf 3522871) (lf 130857454321702) (lf 3522871) (lf 3522871))) (node (node (lf 2080595991) (lf 125351439925300) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 16846274592) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726941351) (lf 1044931879968833548) (lf 135805726941351) (lf 135805726941351)) (lf 3359079))) (node (node (node (lf 1122439) (lf 837769590141796359) (lf 1122439) (lf 1122439)) (node (lf 6862972516324592599178) (lf 9150593979034708475980) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713566560397) (lf 16443621560) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130743) (lf 738675003700281370) (lf 16712130743) (lf 16712130743))) (node (node (lf 7600842271574581133446) (lf 774704901304713244) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 29140480991253) (lf 1130514566271811592) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308434414017740820) (lf 675614716802023432) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3260687) (lf 747687704002871332) (lf 3260687) (lf 3260687))) (node (node (lf 12416376981) (lf 8265096202707324796972) (lf 12416376981) (lf 12416376981)) (node (lf 12819325087) (lf 1130507970141470742) (lf 12819325087) (lf 12819325087)) (node (lf 17181712606) (lf 130857454075912) (lf 17181712606) (lf 17181712606)) (node (lf 3211591) (lf 909834889216999492) (lf 3211591) (lf 3211591))) (node (node (lf 10625756950164884652048) (lf 9150503894947532996662) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12027736546106338197510) (lf 1130525563267301412) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136355080077512) (lf 130857454108684) (lf 136355080077512) (lf 136355080077512)) (lf 3506545)))) (node (node (node (node (lf 548899) (lf 3539325) (lf 548899) (lf 548899)) (node (lf 3557138469) (lf 9150485882748046737466) (lf 3557138469) (lf 3557138469)) (node (lf 114912455614661) (lf 1130525563401519142) (lf 114912455614661) (lf 114912455614661)) (node (lf 24696717360) (lf 1044931880505704468) (lf 24696717360) (lf 24696717360))) (node (node (lf 1155085) (lf 918836587893719098) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 1008926170412744794) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198023) (lf 134703462678598) (lf 13893198023) (lf 13893198023)) (node (lf 2105581) (lf 765696604954247194) (lf 2105581) (lf 2105581))) (node (node (lf 1543675923) (lf 8043618171436002656284) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 1130496974353940492) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332425) (lf 828752500516749320) (lf 53332287332425) (lf 53332287332425)) (node (lf 3490077) (lf 1044943976207532068) (lf 3490077) (lf 3490077))) (node (node (lf 120407060603027) (lf 100062672109620) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033730115) (lf 1130512368456482842) (lf 5033730115) (lf 5033730115)) (node (lf 1603345245796859940) (lf 6493929530858903093260) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3490133) (lf 891820484265033796) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597603) (lf 1008892087766876188) (lf 1597603) (lf 1597603)) (node (lf 6912663591) (lf 7822338331533634011208) (lf 6912663591) (lf 6912663591)) (node (lf 58829174317131) (lf 1130507971886301232) (lf 58829174317131) (lf 58829174317131)) (node (lf 2056439) (lf 828747003898052630) (lf 2056439) (lf 2056439))) (node (node (lf 112711552966797) (lf 981896878281670732) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243495) (lf 138001460928574) (lf 4228243495) (lf 4228243495)) (node (lf 123709085573321) (lf 138004280246352) (lf 123709085573321) (lf 123709085573321)) (node (lf 3195139) (lf 101166075904032) (lf 3195139) (lf 3195139))) (node (node (lf 46732801122323) (lf 1008892085552283676) (lf 46732801122323) (lf 46732801122323)) (node (lf 1414164371814629418) (lf 1130488178797658132) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245001371) (lf 6494019600652427411464) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309867) (lf 999900283486847014) (lf 3309867) (lf 3309867))) (node (node (lf 86322065875085) (lf 1026937269984591924) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681079912863791333380) (lf 138001460477984) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1612353544697692198) (lf 828752500785184780) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3342687) (lf 1044949476315889738) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221568645) (lf 100064886702132) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 9150593976835685220424) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 138004682637360) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040053) (lf 7305703369191469744150) (lf 2040053) (lf 2040053))) (node (node (lf 1302673) (lf 1117015860944044039) (lf 1302673) (lf 1302673)) (node (lf 11879686289) (lf 1130494775062216712) (lf 11879686289) (lf 11879686289)) (node (lf 14295916739) (lf 6272523563778688778248) (lf 14295916739) (lf 14295916739)) (node (lf 3227913) (lf 107758045659168) (lf 3227913) (lf 3227913))) (node (node (lf 1252030384766599174) (lf 819749697295401004) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1548461) (lf 138004279754772) (lf 1548461) (lf 1548461)) (node (lf 1008928926708908190) (lf 882780299661443080) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473723) (lf 909828291207708714) (lf 3473723) (lf 3473723))) (node (node (lf 6375596055) (lf 136347495776308) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172896167502018) (lf 1103478676735262756) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9076870068535266394278) (lf 936849886958714892) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539303))) (node (node (node (lf 1122313) (lf 918834388602028086) (lf 1122313) (lf 1122313)) (node (lf 837765199679471754) (lf 9150621000632472748108) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062963875027697860) (lf 1130514569895690302) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2039929) (lf 882790193923620890) (lf 2039929) (lf 2039929))) (node (node (lf 3288473613) (lf 8412490002516081475612) (lf 3288473613) (lf 3288473613)) (node (lf 1387172460461588500) (lf 1130525561388253192) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 134154714497172) (lf 6493947543058389352456) (lf 134154714497172) (lf 134154714497172)) (node (lf 3195157) (lf 7305676355290286866468) (lf 3195157) (lf 3195157))) (node (node (lf 10067542152) (lf 8265123224305089069100) (lf 10067542152) (lf 10067542152)) (node (lf 860289795624386718) (lf 1130517865746268182) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6913040483) (lf 6051198665889813790732) (lf 6913040483) (lf 6913040483)) (node (lf 3424585) (lf 936857586492899398) (lf 3424585) (lf 3424585))) (node (node (lf 2617548835) (lf 9150539923744552026166) (lf 2617548835) (lf 2617548835)) (node (lf 15503794375) (lf 1130496976098770982) (lf 15503794375) (lf 15503794375)) (node (lf 199018785882154) (lf 7010456383720266088468) (lf 199018785882154) (lf 199018785882154)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 954865382698156090) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912455614601) (lf 1130500274902138922) (lf 114912455614601) (lf 114912455614601)) (node (lf 974947) (lf 7674728321559367811092) (lf 974947) (lf 974947))) (node (node (lf 42334217674757) (lf 981886982677020730) (lf 42334217674757) (lf 42334217674757)) (node (lf 6936768500368374268044) (lf 1035947768177016922) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714439) (lf 138004280164422) (lf 16040714439) (lf 16040714439)) (node (lf 1941693) (lf 1044931880908357658) (lf 1941693) (lf 1941693))) (node (node (lf 5570256915) (lf 8412616103305648078876) (lf 5570256915) (lf 5570256915)) (node (lf 7010591510958326464662) (lf 1130507969470382092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549291054346960968) (lf 7453223270889304653832) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3244321) (lf 828755801064947750) (lf 3244321) (lf 3244321))) (node (node (lf 6862900449933387776138) (lf 954873077803057204) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161584323) (lf 1130525562596212762) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132933) (lf 828747003226963980) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227993) (lf 936856480538820676) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1409359877) (lf 94567060111404) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 9150503904843137646664) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979639883) (lf 1130512369932877872) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056419) (lf 8191048005539336503318) (lf 2056419) (lf 2056419))) (node (node (lf 7527046286980976582794) (lf 1008922874092453972) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040468655) (lf 1103458883646619656) (lf 16040468655) (lf 16040468655)) (node (lf 123709085524113) (lf 16443572312) (lf 123709085524113) (lf 123709085524113)) (node (lf 3260675) (lf 792724797103849504) (lf 3260675) (lf 3260675))) (node (node (lf 10182981046450943836164) (lf 9150620974244193681436) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916399648923) (lf 1103473178103300116) (lf 103916399648923) (lf 103916399648923)) (node (lf 1126020317460381850) (lf 7231916385199915925512) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3375413) (lf 7305793449980110340134) (lf 3375413) (lf 3375413))) (node (node (lf 103364630364300) (lf 1026940568519524404) (lf 103364630364300) (lf 103364630364300)) (node (lf 125907840311491) (lf 138002265882656) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777095) (lf 828753600296828940) (lf 131407277777095) (lf 131407277777095)) (node (lf 3514795) (lf 1071978771064275024) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 116557292929076) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 1117002666804592712) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495239061920104516) (lf 138001998348358) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 991351) (lf 8191210135125922136086) (lf 991351) (lf 991351))) (node (node (lf 1433739) (lf 1117018060974129252) (lf 1433739) (lf 1433739)) (node (lf 3959857203) (lf 134702523547656) (lf 3959857203) (lf 3959857203)) (node (lf 1728659) (lf 1044912088490803208) (lf 1728659) (lf 1728659)) (node (lf 3195149) (lf 127557308121120) (lf 3195149) (lf 3195149))) (node (node (lf 1237139) (lf 7822320301741961707564) (lf 1237139) (lf 1237139)) (node (lf 34638576148527) (lf 1103472078725873686) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332689952801) (lf 1044943974328483848) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309887) (lf 1044939578966261808) (lf 3309887) (lf 3309887))) (node (node (lf 14966579355) (lf 9150422830154240180278) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172895966150788) (lf 1103486373316771876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870067985174806694) (lf 7674728317161321299980) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457387))) (node (node (node (lf 13490004101) (lf 1008906381149601846) (lf 13490004101) (lf 13490004101)) (node (lf 24741897609229) (lf 8486484175180238897236) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062963875027648652) (lf 138004280098878) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 206716307144792) (lf 6272631660065350516762) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 5435957257) (lf 1008892084880834588) (lf 5435957257) (lf 5435957257)) (node (lf 65425170161687) (lf 138004682309640) (lf 65425170161687) (lf 65425170161687)) (node (lf 14967005335) (lf 693629115311538184) (lf 14967005335) (lf 14967005335)) (node (lf 3211543) (lf 828759099465662500) (lf 3211543) (lf 3211543))) (node (node (lf 12349243528) (lf 8412724198492798189612) (lf 12349243528) (lf 12349243528)) (node (lf 17248542905) (lf 138004279771158) (lf 17248542905) (lf 17248542905)) (node (lf 7181459491) (lf 828743704692031500) (lf 7181459491) (lf 7181459491)) (node (lf 3342667) (lf 127556906319946) (lf 3342667) (lf 3342667))) (node (node (lf 11476967587) (lf 9150566945342316298294) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 138001058676774) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 738671705165398036) (lf 15906676909) (lf 15906676909)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p36564 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8bc86f82c7183a0a54870c24f18ad437e86d822f052a1a4c347868b06ee0cac1c850dd90121c2a86dc22f216e436634986910d160a9415480930586435285fc22f0d261a4434580d301b20b5c85f82a521af0aa486ac1ff04ed42fe11782d718ae425c349868f020e0e4485f8afea00f1154344902f08de11ac6518c91197601b424283950802434466384990aae156480350d3900e1db2868c48500da074c867c0d10dda1af43b883e6a19b1c2c40486ea845f08bc63850cb8d6a432638d81eaa11f1a4c347908ea1830344360871aa1771a2c34490b18122068a853d0a7035a023c59850a98d261a3c3458377057a0e42117c22f06fa315a117d0a9186608bc13d8bf504fa2cc48588bcf21762bfc033810121020ab404590c103ca07840ee8cc717022e8c85190c78236431606886ed21871af43808154a1831a2c1bb90bf861e42f61278c1ca177016c0478693020e089405c803302e606f485cc1dd20fd42c606c80df215230cc11782bd18ae09ec5fa827d1662016c05c82c7183a03a402d8225006641fc858824f02e62bfa859c7030fc61c9a858c6930379256e37e88070da5212e38e86b990121bda117cc7106fa315c117895b0d16089c5fa824b183a1ae41878376845f42cc11746b992b60b1c15e8c1d18ae092c1138bf4845f1a24426884b045e42a461986410c6e035c0f281e103ba331c5c08ba302361ae485850b786fa31c2854c68b012642a285ac1031975422e235844ea033045408d908a8e53025480c46c58d8a1ca2859c6890c8218dc0f281e103ba331c5d1852b216332b4857d02f0a2942b640e90ab901e1f6a3bec68b0d121df2854c2c304e508be8408bce844f089c010822ea10307143458689038e07245d18b8120f302443be505f8aae331a4add05f210241e23bec129034d1b0640386e88d732e8c5e790a721460224349868b0d1214ac4bd895b04ba23d40c681bf037a1c2c3878059017a1ae436084550dd61df422180d1072e040c64884731975429e0d481ab035a2d6459890a580b202e2851c689091a122c850cca3205e32b2840c68b01c603941bb5079a0be425c1ae90a1058e0af460e8c57049e2bfc844808320f24202850d05f0d16427e1bb909d83ca078484c509ba1222fd284cc6412001425e345909581ae03641bb509380e60b1c848c1fd04811fae30986cd8d9a1faa847c10d07214226348863f0c5e015402b85aca0f7197c3538fd39fa619e282fd07b20be42244c5508d804600dc1124ff780ae3fda844c68920f625f41ae90810c8218dc84486110fca1b443ec88190d561a9c2a0861f0be6143c29581e102d2422e83f8ba2a11321444b38cc10d221a242528407081a104c2558ca319222bfc4b5902f00ae11ec0838082a1032af484085e70bc62624843c665210b1a9c841c8190da2202e405868ca1031a4434786890c7e18dc31785a70d020f141dd898b12fa214c4b58451087a32b283fc68b0d1241f604881a6a0f70d7483ccabd1fab197c7ea5077861e31c283ac6410c6e144282fc68f0c6e18bc82f50738cea0cac0b282e50645132e28e84af09951d3e32d83c309e91b3e367874ea0a341443a850718cb61a0a104c2070412192a837c359208541b60b28324a0d702b423f50698cc219e2833c7f90da22064832c65f0d51418e3fd8741901e1d0282bc68d0aca415c40650618cde195c357905f865a1a0a82ec20300711b263d386c9103a416e33386a88e93206c3a450598ac61e4482bc80f0f71415632d84d3029213da829c81920a3206c39f501b85e61d0e346901b0e85413e357904d8cae19b419886828feb1fd431547938ffe1e4a825c05f045141263c787a590361e92365c6cb0e9a0c12823c68b06920d2c17482708e2b1c54822c7ff0e85410e05681bea0830d64350503f858609ba81ec2c104e140ee2fe83cf08ed40e635286111032206c3f244cb8cf2158c3fe87ff0f75130626080db099540de32c84f4a06b007c01a83d8a06708040ff902ca0630d24816809303fe0b0c13850038746400a817c095092e0e8c22946878d5a1a1a1a6c68b06a60d32816c68b06991d664038758a0570d5c350502980ea19c41fe5027801200140008485080e0f9c0aa90258ee6408e3f187028b8701d424b85bb87fa16ec2e1864aa04303840738038a03f19442cb901d8d1a1f1c80dc7ff1021080e10082030c951436338850d00ea125c1fe50198932114a80bc66d0d01405625080eea02718e4322850ea02319ac34247af900e1eba807c06f0852020a806c4930991402e037810d0105402603784270105401e1f384b10eda201c3c35005857e1832801c095092e112a800c6370a1d144e289863b0a193ffe34785729ffb15a43504ffb95de14ac57b4ff1812a0e747f84ff9892201d420b839b07f93fbe2488fee9fef01bc0878ff5884a020a7f9c06f0922107c1fe4ff188ce123c2254fef883e13227f6c35b0d413fae21e852d1fd31a343d28fe79036202a7f2c20504dd3f8e21e85f69fc3193c33d85931fbf1fec3e2c80f0f893f76141868d0e761fb44094fdb8c021a827ecc43d0a653f5e25b84bf01dd3f5633d86a71fa71fe47e8c81b10313f3e09881a09f9b191431d85db0baa0b241204fcb8c9e198c33e44d989ae136401c4fc9840a0b041244253846e094a33cc64f0cf13f1e25584af14dd) (ReplayFast.packedGroup 6 0x400614a82d8978f0aec1204b878cf62db634687fb101e203259cc1e921861c7a396c7ed0e592ade2e285148cfb1d4417d83630cf928be31b86410a151b0606886c100f519f648c875106ba1a4c347838b170a1df4517867d159d2ace00f80510386069233ecb390c5e1a3c3208331142213dc5e389f509d2146428d8bbb140a19f44f24a2f923201dc0bb491992321df48bd4a1f945e281248cc13517220cc455982fb1232265c50882df22760bca48cc2fb06c61d423d3c6930d1e05cc1c542fb8ea20d7417d87a716b62464349868f02de0e2a48cc7a7166e1a2c48c8ab7143d2466349868b037a246409c899a956f18bc32084f6945f1a4c347838d0ae228ae15f91548f4f0bec34588a70d121df43d38a1503451e9e3be82fb0f4e048c83f8a1581d22296075860b17011e9e82a877d05f62cd4345868f143e2db41988a3516f2146428d84e902ee28ac50a8b710cfb10942b942fb8d1627743338689144e1d441ae864102a20bf48488331133628d432a82fb114a415450f84cf200219f43fd880f0f4e2adc29748a58d16229c344864122d6068a17dc68f0d261d441ae82fb0d16229c4ee838d13360bf4452862f0c822e2459b81bd05763fd448c8241170e44fc09c8021043a042450f8a2f01760f3c27c50918d261a3c1c542fb8d161d441ae86930d1e0bec51a833107150bee3a8868b13ba0bec327909122771d1c3b1880522f1400634588a5114e1a4c31b868f0c82146428d8a2b142a40042b985110aa2153c1c683f71fae401415d8c1ca12304d434582f313353fd615d90908ea31d4489d916f17261a2434588a702a245ec5a6917d034e007c0d188a50d2618bc347864118f613dc50f84e918e645fc51581c302ee15cc0838ff4a2ff18bc31b868f0d16190428c8517146a285434084190a2145f60a8864122d545ee320812320fe45ae0ef9000a2771a2c3a8899b227645ac0ee917106ed45ae34586930c5e190459b81bd123204e427b8a1ea277450c89d8b90956f15048004751956e45ac3a850518caa0b7c10b9050a2d745ac8b8c2cb045d45ae31b868b0c8245241bb81e50a1d1d468b8899722e20b7c19c875110361fe48bd916b142145ee32a9178956f31648b88997156e45c416f83390ea2206c3fc9179066228428bcc65f0cf545de8618732a2eb0244344868b034e068c3498033003e048c1128295038545ce40787a6a2e345c48b9874aa2e30b84333830502a245c482d881d22e7203c3a99158a2e318dc32085410a1d1ff63ff87fc8de31bc4068516f97261df45b7516d86560e2a5b6cb6d0efa2e423c8c80f0f2145ae31786370d1e1a0a8b4c65505be0bca8b3c2df067145961be8b90a2c7175c2ed849f0c1545862d88604a2bf0b7c178515d83ba0dda3bec1db0ef9456e04886890d1600f401f8b1f169a048c0db81a4a2b30b841b18338a2af0b2c8aac4950c151bde37b88090da93fee7fd8acaa2a712843055151a2760b3c35a514f892a03ba8a6c2ad055e2fda89ed13d06ed452e2e88514a2931a2c0f0831106ed451e1288bd2a20f041c88351458596182a8a1c123217145060fe8224a14b035c06e90a4a27f44fc8a08b0303562c228a0c1b1035a2cda89fcb39170a06bc58651378caa44da89dc22f05961a2c84e913aa27b03ac305513b86560dda89ccbbf03922dd289bc2df20a1446688c8b5b038e2d72895c1c5175a071c0e48b8d0efa2d9a397c8070e5d445e8959117162d44d63448c29205e309a899c689089e447422a9131807a0292897c7f70e4944b60a98b66a2570a0413e8bd4a2531c7c36bc7f70dad449e0348154a24b01a48755123820a0342828c2f120a20ce2890c81b0ea1447e0758376a23b1a2404a902f089e2c8c2358c94a237040407e8acea23307240e78b84a22f09ec588511590121b7a7f3c62b0d1a3f9c3f85113a1061aa240cc64f21064192368c6d110321aa2888cfd10f85443e02d80b8a21b2024398510b838e06b406880a522131ba440386dca20f023c02880b8a20b1a4c0b681bca117123c84546c78eea034436386f28d7b1af4881c6ed01a144063fb8770a1ff01ac0368c08a117023c344908aa1fb0e641f750fb806609da87ccc43205e30fa3bec0910ef943de8178c9aa1eb015480750f3812a123c07750f1a1da0342877c7f70e0143b638087f70dd943ae06886ed21d31af4380815aa1cf073c0e98b7aa1c702240458b8ca1b7201c37e50c780d2431a85bc0d10d831b043695081858e01cc18782408e1f1f8c38746b58d261a3c1c8422f8d261a44345822f21b6023c35a9081058e42dc150820504ed437e20b83daa17f07e4045847308d63244656804f072e0062840c6b517ea436c85f86410c6e30741268aff18e2332c03780510106108483bc1710a211ad686d822f05220a546198c5701160ab435a81c503ca07840ee8cc717022e8c5e790a300d2040486346b58d6a06a485d8ba321b608bc14a8c5720ee30741278aff18e205cc5e781ab16b141de03982c703fa41dc120505f839e054a35ac6b5179d40662f1822a8d6b436c117829518ae1a24840810121be03b41638c1d00d6438c17c8c7106222e04660901902a61bf435a871b03d615642ae905ea1c7437c1638c1d21c62bfc03590db045e0a5462b8101210242a40b881e917021c6c80c90e58d6a1bf40aa50e3a1b6)) (q (ReplayFast.packedGroup 6 0x122465651af8dd203428bbd08b18ed459655b82b11845285607580e90c162852628cc510b7e30fa87bc33514452ce6344848b091a31dc8178c74942b2ce40f08a1521cb307415b8c80942b31ec59c81e1142a03a406e868b183a2f3c6408cc721ca30cc13b81ff049a2fd2872c8a5174602240e280672146034437588090e621c2c07580d701ba1a2419a81fb04be09e4853818b031e0054002852b195a40bc2278453194611541ce910b19222cc4202908b21a232ea84cd0f719512fbe0ff824d17dd2f661268bd898f703ec5e74b39a132285659c81e314292ce659c8c7b21ca22945c2824d049e0bf415b81c501d603a40338bb1235e07ec19a83690eb61fdc392823918622f3a872cb39176e2ce463d824f176a0df45d847f3901e1fcc31550af83f60cd484ec27904bd31ee5d58b39a13a2ce25f0c60b045d2f4e08d8154971f09e48524b4da2ca2e3a59cc0fb114a07140338b3917a6093c63d8b93186e046c8bc89190dfa06a40d68807169a2c7c369807b05f601045f04c7b97a62ce445280eb01d231ec3058ba298f7071415b824d01d603a403386930d1e45e438087f70eb60e341b4860b066a27b25e9cb39114a071407480671712300408d917918f624643808b15035206ac3fb8b410eb642948578bf7056a0cd41b44b39914a0714074806716722e246008089023631ec58a90e5035206ac5a090a504f242bc5fb82b5066a46a417d8bd303f245dc12f51a98d261a3c1c6513181d603a430550afa32a0a4485750e598f62c544528b89038a03a406e80670d1631cc19a8bf704ee46540ff90afa28e2fea63dc8a51712022407d81c501d20374033868b035a07a46398721066a1f8c5fb86e304e609e401e80a298e7046c04490ae9673229407d81c500ce0bf45c9811b18e606a459c4c7385fa05445a68c73007a010458f8be105f6093c8d14c73914a2e4c08d80fb038a019c03d90e50da52d361ff913118f22d34639841118f544c62098c7a969b22945c9811b011203ec0e280eb01ae019c0aa86fd100e1b7438d8b4d03d61564261845508e644c458f4b4d81ae03740d581ad169a2c7c02c90c388e602ea857c18b18ff430c3864c318b62183a4f6cc33230a2fd2452cc7f03be1df407580e9230e46a44f68c31114927b634486370c82022c04690af185122960ef877d114a461c07580e90c6e19044f68c32956f0ad41568c36914b077c0ee877d038a03ac07480670c6e19048d588a501a20ad44f68c80914b2adc45281c500ce46d437651ab81d603a48d551b58fee1c040ac51a983be03ac074860b198d468607580e90912326c6638cc58ba2183a55bcab703be468460b8cc52352331a55bcab718ff468407580e90c16307255bc0eb01d22adc618c60b21452ade0ee8ab7190246a463f4ab7a30e2adc61891a918652ade55b87710fee1bb40e280eb01d2019c04582b501a246ae07d91aa956f46d417c81df0efa03ac07480e301ba1a2431b86410482091c01b8453156e32aa8dac2f92369426e17c80e901c6426a8dac0e901c6019c12385b121fa327c65191b38b8a332a64fc5d12352327a8d8c5b1048546a607580e9234f170430751a1914a01dc8d391a101f6446c5d851a1a34e46a40ef81c501d603a4033824f049a2f648d087e30e0607148d6c06702b1469e12691ad01d603a48d391b10c162fd28d8d18501d603a43058c32a35f2eb48c28ba6a35b035c07480fb01e62e9c8008b0ca34f46a40ef81c501d603a403391a10fc61c0c39091a72357182c5e751a7838a037403386890d16054c0f48115234d46a60ee80eb01d2229417e860b1901229607488a4a34f06a40d251a5969a045c0aa51a3986e0bf45b551a1856607ec04586ef0e4e034411c85b10c1e467e8518cc6a33b1a2c15e915ca1ab43bc38647378f6a1cda5ecc68b17b2307c04990d4a337466c5d1518583fe46128cdc33518651da63fb8768a33307fc15251978ec21dd28cac08f0d160a341395193857e182a884d10901a1464602d8291231f07fc112518d8dd60342866c33501a243340c5413d807e019c07d81ab00f61bdc09e518b838a42ec88c5189983e0cd461b51878126086a8c2c68b01260a2c13a518383fa42028c0c05f228145fe31f863722c545f619a818a968f019c079917c967b00f401f8b3d16060bec5a3517d814601ec8bdc6d70dc145e608d8152a2d70cd412f514b80e63fd289dc08b04bd443e3279178a1230ae413b421b8d16086a59bc13502ed287e3be86430c6e05d48a1832293db452c3074957903a1d4e40787529233019c07d81c903d2054c445d0ef0e3d22263c687518ec21b9a372c7370f6a1b9233ec1a306562e42265c65f0a86132a17dc08f02120a54887421b840a0b0413b42139712093c5c741a385f61d441b186931232068c0de8b370c5e19044878997027213dc4fa41a38436077c83f811501221a2434581a303521d4417d89190cfa084c1b188890efa072c31b864102a61bf4403871b03da1564361c557093a144210dc77d2131084e1b183650d1227f43be835d0426086c0ef8b7b0a86287c5c0421b8d1e1a4c1ae91750719084e34489fd111622243be80910d1e1a4c1ae838d0d162d844cb82130436085c4ab82d5114a068c83f81c3016e00d408a828d13da11445b38b7504c210e439b80190f6a1b0a452c77d1149) (q (ReplayFast.packedGroup 6 0x2d865b08c0ca13b0cd4246852b0112019c3448be9094a125484d8c29175a229404a844f01f600f422a910b0556182a84dc495193f0b143054be98a56085434486910d162ed404a849b089e114c01b8393073a11fc04b8be918fe2294162827698ff0224639c0ff081243425f4c68b05560ac407782770212307a5dac68b1852024c10d82c5171f09dc60681ff16c309345f44b519662422c65d4a1598fa31e458f852b22ed22966178b17185614ac8458c2884c70df45da4215a356285445280eb01d208541318b97198a473a50cc3350321098e0e28b8f03ca078c898826316c231ca131d131171e078c0f28263042a229450a918721c6071403386890d1631fc5a88b811902046c19a8a2703221c345e78b3d0fee06b424184370d761c0459891791976286485f909a96a331fc89880e901d6285410a8b8f03ca1ccc13188a5230e438c0e280d700ce034437588090e161cc45a84c7fa26231ce50a8bd5a30e30ca5c7ca15171e44c407480eb042a08bc3994b8fa262285410a8b8f04c622948c390e3038a019c068822f0dd62024398870b21c607145ea818f18660cd46404bd5838a035c6198b51979e3204853833504f20644009825e8de71bcc068443596f614ac5ba4263842a28540e280eb01d22d440f281e304c6286c21a8cc516c3320419a8b8100ce31ca21ac1e303ca08544528a15230e438c0e2806716e610d408d8c7e9437461c6138cc518651cce39982b518ea33146404733a30e308c6138cc5177510d65b98c2718ea046c8be426396c244c45e78a15230e085461991b7114a438c06b8067035a033c0c181850d162cf48538b31090610fc21a8279052a32ec50d826317ea42fc3998b958fee1aea5b0cb5103ca28548c38b9516c22e9e5dd8c8096c32d445ca88a5142a461c87181c500ce034437586ed10121fdc3988701179e060c0c281a903c646dc4528a15230e438c0e281ab035a430c59a8b0505f62d825cac215142a03ac0748c9f0c1d2e3e07580e90d12182c8518c9b234246e25a8c21522622d0e663852b167b1a248504b2b8d1231d463e902f0a5631da590d1350a5630ba10ac21503ca08540f091c8842b08548988c80842b085489891ce842b229450a918721c6470c0e2806722622eec06886e9100e1c6c10a8b21239a2eb2590c215114a28548c390e32386071403391311776034437588090e621c2c8db80d701d20cd40c5801304be09e416c4b1188aa113a10ac8a5142a461c87191c3038a019c8988bbb01a21bac40487310e16035c07480e301ba06a45888215227e2c8419a91d70322004c08c825f16a209e402e80b896432eb40d58b42842b2c440d48215114a28548c390e32386071403391311776034437787e30eba1bac40487310e16035c06e8b2b066a2e540c88ba7002a004c590825f04f202e48ea840916512cae0d48215114a28548c390e32386071403391311776034437488070da646dc6158bad081206b458b82fb17aa010403d4b118352229450a918721c6470c0e2806722622eec06886ef0fc61d7437588090e6246dc1678185172a2e9c595800700822cf45ea8b11171e097a595ca15230e229487191311776470c0e2806701a21bac4048731030a1bb43fb86ef0fc61d745ca8ba7030606a43808b2b03c64274852815516b942960d590c3166942764528a15230e438c0e290c316c32d9c5828b61214a07e484e50c380ce05525d3c1ad175a2e9c0fc827f04bd2cae89891c3114a28548c390e3038a019c5dd80d1042a06140c181a90dd6202439886b706ba03ac07180dd0c5e1a24348864103ce430c0d581ad16b204845908b2b238a13d41de8453007211ec0fa90a5003209e41cc825f18514716090814e965703ac06b80dd0d12113c05d8b250a562caa590ca15230e44c45dd91c3114a438c0e280e901c6018402c91d71641430e8988bce972b28548c38bbb038a03a407181fd23a108564528a15230e438c8e181c500ce44c45dd80d10dd2201c38d8b95239e476c6148bad238a47341cc86eb10121dec35b86e9100e1d948e191b7114a28548c390e301ae037403381a903560bec5a18bd500b2010486180bb184a11542028443076e060c10a8018a3b744c48e788a5142a461c87191c3038a019c5dd80d10dd62024398833523ba097c13c91daa3bb44c48e78335114a28548c390e3238607140338bbb01a21bbc3f1875d01d2038c0fa9187177647468e88240a3b746dc8ecc0d701d20b628eac8a5142a461c87191c3038a019c8988bbb01a21bbc3f1875d0dda1fdc3b880e901c647528ebc06701a21bbc3f1875d0dda1fdc3b88405072a47561f491d38b62091c8e8c2f906d1473e4528ba2a187035c06e90c2a39b07140f451c5942a461c5d688a5171a071458b81ad03d12eee15a8c32972b44c450a918701d60374344844f08a6119c84584551866470c4528a15230e438c0e280e901c6019c15a80d1238a2e54590803d22162eea8e5c54123930f8c8e3c6370c8214528e2c6ed0fee1dc41c9803700ce10148d883e8a38744c41f18a15230e22940e28067091a12148da8ba3186608bc6638cbb211632040f18b31066a2f3c5c081ad18e547062298c28a37f1b5c3c451bd835a244a132c2b5066a005400b8191088209928ddc3e7080a32428dcd02f195146de07580e90c1608bc8d451b59946) (ReplayFast.packedGroup 6 0x102c2d8860f1981452624984a11975445e0339116a17f061c344868b217e025424c8453006e45241ae86930d1e30cc8529177857e0e328a4c21b214209dc15c8c42985b461c1cc806707ce102c616511788120f9a885c067181214145e98b6496d7019c8d1815916d54386344868f093a155c07781110ae542fe0c38c8106ba190c31b868b186632b4049821b183a42fc8da843f0a0a0ca45c0811b05fa2f3c4ee8185123142fe6198093043630741ae90e503a2022403380d10dda1fdc3b890bf1946141458d8b80a17f0e6485f90d18816330285fc06707cd427661980930436307412689ec990312846408ca98592182a640c4a1182e327c6344c2585620adc5fd4c178942464a58dc11b16230bf489248a5857246520c3c187198e22940c38c1719022c840e98089184a0aec58d8c2505762c42612cca9056a4274588d0a3056a019c06886ed0fee1dc437488070f0e1b74344902f1946315c61280950d122d4465d827d091e2c4461d509d842a31fc851806701a21bb43fb87710dd2201c3c38689205e328c6128cba9903061c60b8c81012a1a240768453073a0e4c155902f2146074c0448067213a32a4068509d8dda1fdc3b890a300ce46ec6514c81830e32045904c7f812a1a2463f4c81830e305c45281d301123204654c0f301fe2d42640c2b52146019c06886e90dda201c3fb87870ee2310c344902f194602548518215184a32ec63fc48f022231ce6398452984b019c20480950d12150c1f384b1072611542284bf586ee0c7428a4bd59802093c61b48a5830e2294590c22f1901229660b8095030e428c0e9808900ce1a4c344869117aa03b4155844f08a6115401b802307260e745fa918705762c846128c1f18fe010c20280fd114a034404b86e9054a201c36e8765014e0edc88b858f04512fd65ea8bf5057232a258dc0fd01fe2c6c8458c469953061c621d0e118392fd60c38c3297ab305c0c38c4317aa2fd2621c095042a1a2c07880fd01e603fc4528277005203bc2478c47232a2ca25fac18706ba439460b90a303a6022403380d10dd2201c36e8bf4987700f40534bf5812a022410a86890d1630cc139827704f200dc0ff845117ea11548038041014e2cc260bc1870a5632b235ac24f18c20df46214187830e1ad460b90a48d6b061c60b9155030e1ad460bc2bf05922fbe626824f182d1ad635a860a8dbf120c03383990dbd285603386df88120fa235ac187195232c4070849f1936285463e86b5185e1b7c5f790e68dbf1a2c10a83770812061c65483990906019c36f82f91952120c07f808900ce1dc43b987f70fc61bb438180d10566305c18e9179086928560c3849f193610241cc80e1090603fc044806703a21ad461782b501a21bb43fb87710dbf0fa435ec5b10c0d1ad6345821b0d69061e50a818705920afc15580ed01be14ac0e980890d122d84817844f2116119c2298393163618142d886df00ce123435e8c3a963703f40798b1a9877019c3b883e9080a30141278c3a98d3307c5f4c24f17ed2d8616482bf031128560c382c9057e0aac07680df0a561a240c4902f08a60e4c50a8c11049e311a50acc7f0dbf302412dc24f187d0626621824f1819061e30581870a5618dc320849f0936427428a4187a2aa42940c482b516c214ac0e981870112019c21a8ca5023603fc24380d10dd21bac376880710121fdc3c3870b0e621dc4392818b04b6183c2d88be91926331460682fd03f608e212dcca5090e03fc07080e701b6127c6498409142a1b7c12f41898a561a240c4825b012a126c015845296c34554038818704b60ad4852852b03a602240338ca501fe121c06886ed0fee1dc45b0860f0b622fa464985bf19552fa62438b8f80ce10241f64b61811214ac65280ff03a6019c24380d10dda1fdc3b886eb10121cc438586e9100e1e1c03880e101b6127c6498409142a097c36f818b167300541f34a1580ce07d400b81fb07d246c460646df83521a4413c86df017202fc02e84768dbf32942438b250142150c258425b8a5606248508be9226906263458c290126086c5c74187830a062412d8187142a0b2c36f8c7c942b2dec10a868b0dbe31f41bb82f912322f2a0c3c185030e02240338b6118d2129485f82ab057e0b2c1628a1518462ce461b80f3007a09f488480a298e700ac0774c6996c20224344869118d2025424d844f08a60e4c1ce847f012e42fc15582cb142a31cc59550bfa14a31a65b0852b04b606240c282150d1610d463b82cb06ee0be448c8bbe96c314ac344868b066a2d8401480250056039407382772381096e12d86df18fa0b2c5f7d14918d11b7e3458335185e024c10d82c50d6b09dc5f78c1684b701c45b0825b16560b2c85f425b80e22d842958189030a061c04480670d12123435a90d1094a12548ab8a1518ee03cc01e8095089e114c22a8393014a1b8436f87f710121aec375801904b60342868c52b00e22d843448691213a025424d844f08a60e4c1ce847f012e42fc15582cb18fe285285fc52b213a429624d860aa13b31dc165909c8d6b1ad424a909b228a308a35ac071042a1a2434890a5012a126c22790a108a6308c1ce82cb229211fc07781090d6942966148c77058642768a48c6096c314ac3458335213a2c84049821b058a09dc0ff8b6121431a2c04982c504ee00dc344849b08a5)))) (q (q (ReplayFast.packedGroup 6 0x22403380d10dd620243bd87310e16060c344868b1976427459e8111066a07ec1328443113e063c12f8455014206a413c80bf166116ce31f86370bbe328c37588090e1607440c180890d121a2c6638abd213a0cd40c88a250d46047c08e85b31fcd2ce63a88b3921ca47728efcca3092232ea8eec1d10112019c06886eb10121c2c0c186890d16331c55e8cbb213a123c656833523b7289c0c885f10d4645e608f811d1fcd2ce607681d10ea20224033849b092a127c6528c11192a0e6415b80d10dda1fdc3b886bd07dd1d4659c875122f2468a8eac76f23a320243bd4b3996721204242848323262cf259cc751094a0854344868f1672473e2b98556a217024c15c80ee990b02542274be780ce10243ba4b3983a21d440448067093a128424c90e501a21bb43fb8771167230248858c0c96732ce42049160967302240e8806701a21bac404877b0e621c2c250849d0932060c59c8c93190a2f9c2214b398112074403380d10dda1fdc3b886eb10121c2c0c1909d066a2c8e59c81908ea31d445919099239e468a84cc689090e120c84c51cf9646464c872808903a2019c06891cf082633028e7c6eb10121c2c37488070da607440c1808900ce473684e83350322001403d50f7821203ba591c751164631d424f8b2096471d4403381831646120404481d121ca0344857c6eb10121cc438581d101122cf484e82650dd620243bd870b03a2120406d80e10306022459e909d08860cd422a845708b2063c6488b310352017405d4b2383a2120407680e101121a2c24d849f1926302415b80d10dd21bac40388090dba1c2c398877b190a110c0048265184e22941398b2304f2029a642c2b701b60384044845508ae11646428b23114a017461390af01792f9e0e8808904ca309c126918517cd1d460448067090a10243a8919321ca473463e81d321ed47363a8919321ca1024242808900ce074487bc0d10dda1fdc3b88774976b1294347857103061a243458cc7179e42742af90f68eeb0f9c1c9839922fa32b23a8c75118fa30040e98b2101da12140c1808900ce126c63b83990eea1af436f47758ede1dc440487f70ef61bb422180d108b20acc58f88a518451d46242808900ce07443a890e501a21bb43fb87710dd2201c3698409090a061e03381868ea3126c0e880ed01c21024242808900ce1a2c8e180d1056a0adc5da8bf70732229413983e7162a09e43ba84590ea230ea8e1c0670dd61bb440487f70e161dc41f391c183a2060c04480150732064419a8bb4a37b085432186370d160af41bb837d20d946ee8a28b20a357034437486ed100e1fdc3698771030f01ec00483e68307061c0c191ab19522c828d5d1ab030e060c59091b98c160b2c5ea511983021a2c0e39119176e46de18e8376a363042485f51ab830e060c8d1d193164145f63448453812a114a0c3c183030e45e62508b20a23b093c608510b8812019c0c4500781a21bb43fb8771081206261cc83e68307060c07d80fd1762062480350bf80e60aec0775007a3262f3a644cb29114a30aa12dcc33114a2cc20c4c18301fe45240c34183830e08540c484990306096c64c917896a332a459e425b8d12061c24c902f18122d448c9825a96a310cc59e41838306061c0c490bf066a0ad42428b5109320d74349868f23260e325a8c0950d12061c24c8453073a08542ab844f01120604349868b1922401c5a88cbb080a12e45e781bf2379060e3448187042a062424c85570ab20254229839d0726113c22a902f217e0ad40e8808900ce034437486ed100e1fdc36e87870ee21c046448c850086060c8858c99187e44cc88e827d014d44ce20784b0993302543448453073a00ac2278691057631fc077810908fd060e0c480950d12061c24c8453073a40bc10a8557089e11541c990bf056a02240e8806701a21ba440387870dda1fdc3b88c89190a010c37588090d6e1b742ac81fb0032060c8998c99082612c2644c06707ce2d862058405191106260e88187042a019c34481890902155c2ac8b6122fa324c2828b750236055437e88070e3607c45df4cc5859233128bec187217e06245b08689042a12042ab8559066a074421f917d195246865e986fd100e2f3c38d81f0a2fb1a2c240835d0c8618dc8bc9193236a45f460e850505fa0ca44ee517986ba46a25b0c3e3091212148da8ca516c245520c4c189217e0ad404481d100ce034437687f70e02061c8b08bd3195245e25e9c06717a645f28cac2bb0c1545e60c39161217e0ad404481d100ce034437687f70e020cd48858b1b22fa45e4628c605049e31428bcc2bf22f145f6651850517012c6e0e88089163545e68b0835d042a190c31b868b0c16328c03a850521c20ca45c082fd10e1458624e84a11945445e06d80ed05b106260c38189222e32b42508ca8a22f42fc15a808903a2019c06886ed0fee1dc437588090e621c2c13291a1059245f20c4d195222e06223edc7db101e20743525117a17e0ad404481d100ce034437687f70ee21bac40487310e16095c1ae818704ca445c8a49179059a45841f751a1a17e0ad404481d100ce034437687f70ee21bac40487310e16061c132911722f146560c39195182e32b28cad0bf056a02240e8806701a21bb43fb87710dd62024398870b030e099488b9179057e45f686883e6a2f3019c8a483e707de) (ReplayFast.packedGroup 6 0x2cf45a8914503120d94817850518ee303435a8c8086cb12141b246b586522dd4227c33505fa276a0c4c68921f1047608e822f023a1ad48c38ba70112019c2278b2103a2034437588090e621c2c0c081888d6b047485e844e831330cc8cd8188889f005c08e8c56823f14145b5411d823a0854345811f05960ddc2278ca9061e2d82227c0170d6a113c8a246b5987e127c8a2411f823a005c0c1808900ce1a24345811f0d6a461c65491650942126c24f87511572324c64d8c750e66309a35ac11d0d6a07440e7875118ea14145b746b5823a047c22780170d6a314460046b58112019c08e811f0562034437588090e621c2c35a833503111ad608e811f089e182c1628be8889f127c1b2c24f1811047e00b8c3f093e33146288bfa823b0474117811d1426047408f9187002e113a08fc11d023e022403390e506ca284c06843658dda1fdc3b88be6823b047c8a28017023e32a408e81d12371047620480170112019c08e8ab701a21bac404870b0e62063c0c48335049e30020c7c08900ce005c55b80d10dda1fdc3b886eb10121c2c12b818323122c8a08ec017023a063c61282af1801063e08e811f0112019c0688be921420b14618818e823b005c61b8c1f2142047208fc11f1426005c1b29187023e08bc227cc57174e022403380d10dd6202438587311866062419a8b208313060c044819100260b4412f411f86ca03b410a868b0942047c3a891b721cd047e250836501da0f8c10a86370d1619045fa849b002e0224033811f156e034437687f70ee2102403391c3031231da08fc49b06ca461c204811e86cb005c621801709420d940e98bee86cb005c227825706ca1a8e8a682b317f50d961b2849b0d461ad460646a38112019c803444f8d1603b40708017011231a413b81ff0d46113c1579146889f03b400b844e8edb1b4c403876d07cd1a8e076849b00ce034437687f70ee21a8c30385b1049e1b7c60646a381da113e5ec8bfa86cb126c00b8bd5023b102400b808900ce309408e411f802e02240338c1f18460ac408ed1c301a1005e10a801700e60aec08e8481023e286c3058b212146060c10a86890d16331c19a8ca3113e438208fc11f09020aec1f1848906ca31fc8c991b486cb3264652411f890212142418b3d198a3264649411d802e0aec10a844f023a0d9400b82bb230e01cc0c182150b66182c5908c330d121a2c08f45b3a3be125424f8c94823b04742d9811d002e085415d868b06ee0c74351822e8ebb03448e886ea8d470f8c31b86410eb9047600b82bb023a182c590801705760d9408e860b00e6060c10a86890d16427408fc335113e03bc0888cba823b04741b2811f2292331a08fc4a1092a32c208ec365002e461c0c180670eea2e9c590808900ce034437588090e160d9400b82bb00e6060c344868b213a0cd451391d703221a8c648811f023a2af465d8ff1195a17c47f3477581121a24345849b092a329463c8abb0ef630aa399c3350ee90d9600b82bb042a0d94227c1d122310d96399801705760d741b2844e9193157c464473386ca005c15d808900ce286439980d10dda1fdc3808bb519522f4c6634a1986ca005c8c3808900ce102458e8ba701a22c8437687f70ee21bac404870b002e060c044821500ce32641f38a25002a28625dacbe1164215045da4be186ca2c768ca8016916f116445b436586ca0df458e822f16c3127c62f4b39911607c258ec365045e19041b28017042a0aec3458377063a18dc1f1875d894214521b2c75d06ca07443a8849d18e90d961b28b21002e461c1b28ba70112019c06890af0ebb0d943ae8a1383a22c823aec3651642005c8c38365174e022403380d10dde1f8c3ae86ed0fee1dc437588090e16284c15d807303062c7419a8191002a474c50a4b1da30e30bc24c8a258dda1fdc3b89187185a30a2509c40906ca005c044806701a21bb43fb8771144a472c5098c58944b022403380d10dd6202438586e9100e1b4c20481832399284e15d8073062a091c2d883ec86cb005c8c381830112019c344868b0942126c24f875106ca31d455c8c271936324c3bdc335056a1dd651380d10be21a8c37588090e1645e40c8475183a2074c63e425d894a1a3c2af857104b90d9624d84a1002e461c044806706ca1d440688bb7056a2eb21b2c4a5002e461c0c1808900ce1a3c2b8875101a209742af8c7d056a30ba12ec6890d16288c54b825d06ca308a3a8c01705761af40c7c6ed0fee1dc437588090e161b7c50a91c118ed005e0c78017090216ca00bc017031e16ce15e8be0889f182c5904017802e08bc0c74017831e0df424a8c65031e1284227849f06fa005c62f444f83a6071c5e54017831e0df45ff818f09360af41be8089002e0acc35e8c6107321b7c1be818301121dbc404877b0886116461088a51639005e10a82bd0d160ddc17c806701a21bb43fb87710e4a113c50a80170471113e15e86bc831f063c8d18751031e31e424a8b20831f1d4410a868903a2063c24085b30aae464c2ac91a10d12120410a85570306060434583e3236a32ec04a844f18fe3fc425c82b916c2466c50945b3a33e12048c9418f83a21d440448067031e45248c990e501a21bb43fb87710e02019c5e990d10ee9063e59c9193183a074404480670ea22ce48c990e501a216cc1f1818e84cb0444885418f83a2)) (q (ReplayFast.packedGroup 6 0x155c36385728bd718dc31f85df021a1a3c663852b199617ac2d9c5710dfa32ea251c36521c601c40c186a3094614142498155164232ec19a90ff0902036c60e8bcf03f6040c06886eb10121c2c398825f04f2429c0c5811902da2d62251c4a307c61244656868f0ae2331c29585b316421bf6344868b066a288c2af8bce8947036c31f86370bbe128c363cccb0bd710a42f5908901051a8e00b8afe86cb04748c94215994a040c5df421398f2040c5db41a7802e2b3c0818af28307060c619418f80a204340388082830728ac61582bf002e2b640868b8d185201c4344868f175a047460b80ef0ae230bc29588c882ab055415a82b31801055650d8c22802f05540c1821302aa08bc0aa82150d160b2c1bb82f922a61a243458091042a069c08a90bb03521df400b818f1232075c5e5418f96ba07345bd401782aa005c0c1c2150d160b1c1bb831d061e1a2c0c1821502aa0ddc03b8a1e83071b1c30586370c8212840c7401782aa190c31b8365002e1df40c1919d06fa0c9200bc0fb002e2e121b2c155042a1a2432186370d161bf4155837705f21c9c048877d2176069c19281a9006604541be82770d460d92393c155002e2e241578b4c8dfb055411786fd090245140aa46fd82aa084c8b886890d16024410a81a7022a00cc85d81a90efa0554033837704ee0be41b2808b01a21ba437688070fee1c6c38081e902a62d72109c213237a0552360c49b195105560aa91a88427005c109418f893e14520aac1551642055410a818f0dfa0aec36086c68dfb1dec0aa90e5031e0854344868b0d8e02443be90bb034e1b040d48027006a045409182b900ce2e045ac8c33183a328c0ea82fd007e07ec3ba8cc10dfa1c0c40387e30dea1c9c09f823909d216c464883fd0832332a3bdc3e302aa18dc32086c70efa1442360c6930d121a2c3bd418f831e039c0aa86c70efa1a2434580e1042a069c0198115217606a45e382f90d81227604591248d832e0448c8bce86cb2d9c48c8bac831f1b048a485b30c6e0f8c36080ed002e0854320836518fe063a1b2c0170436055487280ed01c20854344868b0d8e1df40d38033022a09dc63d83648d83120407680e701c2055400b821500ce1a2434580ff0d82458410d889d230e2eec363877d034e00cc08a8243143210cc817913516e6022c0688bc70dda0be48744a19894a46cc251489d802e1b048b0821b02aa439407f848101da038410a80670d121a2c363877d034e00cc08a827706ca10cc817913518122dcc04582fd21d50d962408067113a0d923b6c77118390d9624080ed01c2019c1b28bf716ce023417e80d121da44b2360c0ed01ce03840aa82150d121a2c363877d034e00cc09182771776286412185b10eda1264512840901fe120407680e100ce047c1b28b53011600fc360476d82aa1db43634a198d1603b40708689042a069c0198277022a1df450c8a2583aa2e0250ccbbb01fe12040338c33113b022c06886ed0fee1c043bacc1d00ce2e043b8c2fd02a51db63be91c88d8f005c5d14155802e085434986890d160afc515877502aa2e4c63c80912176069c01381230e66005c5c9915b00ce120424d849f18ee31d41cc86c682ab0afc0aa860a84c71a243488091011e0254584847b116e2e620aaca2b002e18dc32084a1093e098c0aa818f831e2e72131c0170942086c24f848101ce03845158775057e085403386890d16098c5cb808b056a1df40d380d116e6045437687f70e02054c3b882fd1811055600b84a1093e126c31b864102aa2e640c7c77d0a2905563b69187002e128410d848101ce03845158775057e085403386890d16063c3be81a70066045412185b10dbe047c3b982b50fc62d9c3818154831f1db48c380170942086c2408a2b0eea0afc5c682b5031d1db600b84a10436126c24080e114561dd415f82150d121a2c44e8c0d06ca2e6415b808b0ed9227600b84a10436120407082bf042a1a24345889d034e00cc13b8a19056a286e15b8bf694330e64046840914561dd403390ce913b005c250821b090228ac3ba82bf17120adc0c7477b812242ec0d3802702461cce39980ee8eeb03ec07f8bc28ee3005c10a80670d121a2c5cb877d034e2dcc019811502a60be45e3476d8efa069c5ba811516211cce08481c28d8f10243b6807a8d6b434c3694263802e0854344868b172e098c6134365802e0854344868b173230a4131d0fb034d086e0ea81d916f61df45cf418f8d7a047e033808d0d8e1b7a00bc01701f603f45d8811f002e03ec131411f823e31ec00b411f823e12548c98017030703f407d8bb0823f005c07f80f301fa03c40c182150d121a2c6238c791652322415f8335011e2274077811d8942127c5174017802e08bc00b811d0902451208ec017045e005c165811d042a1a2c1bb811f04360ab40c7915505f20224608831d16ee046c0e791248437047c08e801722ae30ac049821b2239005e00b91a8831f093c08f418988aa131208fc01718ae047c1ae811d002e311c24a91ba823f005c62b8017023a311c24a8ca9023a005c6238495186e074455a81830112019c344868b184a2fec06886eb0dda20243fb870b0e02063c61f8189193e047c60f918923b631320c7c017186e074408e8c472136307c0c7840b1895047600b81830d12190c31b868b023a120424284832132) (q (ReplayFast.packedGroup 6 0xcc0d281c302e63162068c08d176e06048b781c90efa1af40aa8b21145631e4109848301a21bb43fb870118b2072400b8ae302e646920c7c099031e4394349868f03460e2a0d3c1230071068e0d3810d02e6068c10a80910d261a243458ab2842b01bc3be86370c82020c0e2c41f0a21068e0d38173042a07140b9877d0662068a0e2c6930386071485d41a380a209746558b8103aa2d642d9811703450976086806f010618bc31f86370d22060c21385df0b5a17a210ac1a702e604348ba80e9200207160e2877d01221a4c344868b087e070c0d28115195a068e35e808d1702183c06886ed0fee1c043b6418f857e02640d380910d261a24345818f114a09dc01981a50f4e070a0c7c0990efa190c31b83290d261a3c0aa838b034e05cc515877d0d7a063c6069139177e08545ba8ca516a6329c17e81170ac22ce40a9418f834e043415f8a2b04ba01bc3be81810346024434885f10e1601440418725017a11dc20d818e8e4b0434037805101060cc40b98a2b057e06040d1877d0c16181c075917f2176109c2f180b70e4a1cd421e875105fa304422b8c048ea31a244ff89930e6227ea39ac68f0ae618bc32084f70e6a0bf46088b41182a30142748a610ac22eaa39ac98f13de27ac398c65f0e4f08747f047258d1e15cc317864109ee2ddc5ae8b3516f22dc42b084e908ae2982385c1a702e61df434986370c82070c85d870383be143a35ec06900d62d9212ec77d18522fdc5d6912b16ce30ac046806b05fa120c08180d10dda1fdc380872502a601ac08a801320fe08e40758c30834f1df4048801715ae2bbc5678ac7056e072c17e8aff011a01ac00b868b057e28ac57981a70906034437687f70e4a097411c81f503f609dc56c425d857e1af204cc09904ba2e8c16486070b822e8237ec03707bd1bbe15d85c10c0d0976347869304ba0e32375c16d0a211b1e0fe822a8cfb07f4114460f890632ea2f5c1630a2116ce85a8bce889f078c288425d81320974351810d0576461c03986930c6e1a3c348864105b20e2c22782a700a2020c1958171048e128e1fb851084bb097404c82bb22a510fe21f8bc301f22c3221fc10301ea2ca212ec099230e438c3a8843f18ee31f42958b2118fa122c5db91871456128c63c821318ea09742af806d01a21bbc3f187b30a8d10fe04c843f0b6632b221fc0990bd61a8c08682bb230e1a4c34786910716113c21f860f054e0b62307c10d057601cc31f863700a2020c1958429083e1754123443f998e10fc61945eb813216ce51784a3893e3312227c07306563fd2220c6671fcd10d6162860e86cb01bc02a808284e712742ef426382361dc212dc0930d261a4434590d704e5086e37780d0823b120c8914099a352026408e91311745047608e84351641047621a8cad0d16026407480dd023a09dc21a825b0d46086c665411d8132190c31b811d065210d412d80d701c61a8c131841f06ca190c31b83290d2606fc61983350d1630745e78b3117020bf40d6890684c71a8c06b80e304c601440c18cca887f14ac2d94435a2620262131c6930d221a2c23d81bf087e0cd4131844105fa30445d58435162911063458b5d16ee10d4582443f98562eb45fb8b1716ce11640d682fd121510d60d684591229098e344868b13ba276c21e89d884b7026407591931642096c04c80eb2326035c07186370c7e177c00b86c715fd096e04c80eb232643940e2811d236a022460e8b8119762f3c17e811b0206449208ec09901d6464c349868f0d4605c41c54099823a2e8c08e8b21023a0264351421b821a00a401081838842020a04cc09901261a2c15c82770052060c010810d01de0fcc041418383a2022408e90e50d16026404982b904ee00a445291b50306098c12f821b181a2dd46528b2501f22c6a10dc09305721a2c139827904ee43fc0fa825701122e0465d825b13da328c08d821a84c702240e886370c8214540c1c11d236a43fc345809901260ae413b802904e609e44529185145e097c0c1817118e1097e088849301dd047604c811d0572182a10dc399008e116407c80a700322e543704183802e2bbc00b8ad715e62b4c56082b7008e116407c815ba212029a04cc09902b6284c5d1415b82b62e4c60b821a82b7305c3a84099a1c6060c1318ba3086a2c8465686430c6e0ca40aa86a3021a026460e82fd1701026619a86890d1621bc43889db13ba10fc5c08441023630740fd8b1b02b61c0c38087e30fee1afc39a870d0032097c0c5803b013209e40d480b9166110d61318c3286cb014404142638c8618dc0c18329002e1a4415f8a2b086a19f45c98b9915962e245ad8b9d00de043417e818f093e03bc047836504c510d651581830d121a3c251818f00ea0f8c24f91cf14560afc321863706521a24348844f021a03bc047847b086a31dc5958c79116e2c7a21ac6890d160cd4438889f114e225c21a843d05fa3032227c6430c6e0ca400b86890d162b5c5638ae31ff6113a251ca2b057e190c31b8329002e1a243488ad9184630a45fb8b6700de043417e818f093e03bc047888d10fa0d9623d843d10f1063e31b8641182e14520c1c18306ca2e8c25185eb0d462c845d183350a0a0f8c344868b179e2d0c2d9841f220a063c48b81ad166116ce663868f0b6517ae3518b21195a18dc31f85df021a01c4344868f0bd6) (ReplayFast.packedGroup 6 0xcea5f0cb6d0cf12f663d487fd0cf12f562bc85f897a7133c2994bcf85860d0c8ae4bcb803e08925e3c69f08ed2f0e0f48b1b01452efe02e80ba9777017c1154bb79776073c5db4bbb977638e40eb8eaa977707540e881d91c7d2ede0e981d11cbd2ed688a876e901f01a4407902502a52ec60d880a286d30ac41b44bad8cb208aa5d5c2b10de20e3c1b44ba7808610141f48ba18d6a01ea5cfcb9d1ece10447b04b9d880a102c7b14b9780a202ea5cac2bf092a18225c9c55309b614e25c4c1db0252067a5c2c60108f92e0606d80d90c152dee0518b1b03d52de60868b7780ae40225bac4db0a9214e25b9c0f9009211740534261a22a44341304b7185b22dbe07684c496d7044416c45cd8b8e17343254b678b1a192a5b2c08b056a43325b0c3a107b12d7624883fc96b7134c27a4ab785322ada5acc41907f92d4e243877896a31d0c17a4b4d80e207840774b4787061a825a1c07b168345ec0524b3d8222131259ac36f01dd2cc615e81e504bd2cae0f28b149653134c3a74b258ac212c2591c39507cd2c7e03183d88e0307840388700963b07ac0528b1ba22a1c7258bc4a1158d2c56165901496231be43704b0d85be0cda584c45d01492c16087900e95ff1b4c86d8ab495f70f6c57bc03704552bce38d81e895df15840f54aeb840608aa573d127216608e214ec49109850a6e14e829b0d412b8e890880a95c30e6c1ec4add806e0f6a56cc55d03d62b5e445912695a71de48644acf89d204fa565d03304492b1e165860c958300a41124abd840608b255dc49f07360ff2315c62b0e7d2ae61ca83e8956f11d405e4ab5839e0a8e08d9126853f0a8c34f829e95670e6c20c83dc945f1e1c2584a27a03a1652512c5a307b90986051800704c1288e0e386e30e4207a250fc10b08e602f250dc39b07b90e861d0839f0c9528661818a158e921cfa509d0830d4927b640687bd0ac5206e3c2880c902f133c1d684ea864f19d4194431f863e18f4193415b810e056a2ddc0750b75047e244811e8a1b143428745c38746170a40ac08b22d5204e07f913290230adc58d480f891643f209ec119027920260438b46900f1a2c818418380ea060a3ffc1c921851fde2428a148feb021c61d47f180be089203dc06700f516563288594831702240c540a7810e029a130c08b04c10636044818c832302240c843eb80da0faa1f4c06d07d1028e04380a287cf01b41f343ef80da0fba1f6c06d07d908e6035823882af01a40ab415980d205620a9c06902a5110e0468442814b021c05240a9810e02a23f6c4ad08bd0bd632a82f485e7195417942f78caa0bda278c65309e113be32984ee89db194c27642f18caa0bc233dc64f0cf519fe327867e89d7194c27545978ca2165a2c8c6510b21164e32885928fc7195c80b47df8ffe1fd23e9c7ff0fa51dde3ff87768e9b1ffc3a6472b8ffe1caa3e3c7ff0f8d1efe40787f08f03203c3c04739901e1ce235dc7f70d751e7e3fb879e8df31fdc37c4581900e16023bcc807235d1ace40386b28ec7201c3bc47478ec61d1a39ec7630e791c663b187188f7b1efc3de47ad8f7e1eb23cbc7bf0f2d1e163df87848e2f1efc38b47d98fda1f7a3eac7ed0fa91e0e3f687828f931fb43e4462b903618aa3e7c81b0fb11ede40d87ce8ec31d843db47a38ec21e8a3c6c7610f191dae3b0876a8f671f8c3d947a18fc61e82390c7e30e411ade40486b68ecf20243b3468d902e1a32406c8150d191fc6406868c8f83204c34646bf90221a32315c7f10c5516063e0858080331afc00c46bb8d76006235bc6b700311ace359801893d70cd40e882b506d1277608d806920bd276e0398bc693b319548af49158cda41c2485c0932079241e049903e8d0f195c34348c98cae404245bc0632011229e0878fee8897025422540c1811e030205ec08f017916a632c85a8848301cc120444d812a1132228c09508a109260398248848b01cc122424380e6090a123c073048d09de049827684df024c1374271812609c244bc0931fc909d6049827486931a2c1a446818cae1a0227bc65b09ed14ee344853a8a7b1a2429e453f8d1214fa29cc6890a710ff603a83fc8177023c05d40b9811e02e205fc08f017d169e32c85a68b5f19642d745ab8cb216aa2d6c6590b5913ee32d84fa89eb196c27a44f98cb613e2041c06f01051a1632b86848d07195c341434f8d160d3a1a5c68b06950d1e345834690df02447e741a1812206820cfc091033d069604881a4842b10cc10a418f8126063a3dac05520151e9e08790f48eff01cc7e4477b802e2bda3bac01715e51dc600b8aee8edb005c575475f802e2b9a3adc01715b91d4600b8ad88e77005c56b4735802e2b3a392c017158d1c2e00b8aca8e13005c5714703802e2bea380c2cb229d1bb62fe86a08dd31d1435ec7ed0e7518be30082a084c70744131888b03d1183e300847684c7074403582628b6743bc3ad443f8aae136c29f438f8f6a1d7a1c3c38f0d320e1a10ac099057a1a2c84f86430c6e0854836425d8ec21dfa10ac37d0131084e36e81a3900e1c2208ec08701ee0a0402380a281a30404046811d0ac2432c37440998d1e1a4c1c686930d1e0e2c068807301321df431b864106562f1c019870320fd063e345909082ab005c57040d18132063c63b801715c6024434986890d16034445282b904ee))))) (q (q (q (ReplayFast.packedGroup 6 0x198c33d44a38ce2128a45cc0a11171430e6ff81ad1aed1d563aa8338910f198c3308886a17b1d0c4ec4df7905e20ac33182171bee276285dc663170f193c5c347558eaa42d63fe867a9197037c06e809506ee026241dc8cb10753bd621e85f29dcf3bd472282fd1dcd414626784ec9ba302540488dd09d432dd443e4835915220c441a8847107a061485a4e0389da0bcc3ccc7470f31374626a853e906b374441a905110d9374641a889501be00bc0488e030482374410b886c9c0709e400e802f044920d644a82e101be00bc4298357106a090443686551c06084471ac74305e1380e047809301220a9c2ff88e1043a374673e82fd1c6920d61ab808f012621b489b8211043a0a9c2ff88e09063037c06e8847106a20c41bb8e03199e20f404780911ba23a82701c3311c0620f285acdab1199413632a886c9c0705bc7014831906a20c482690a78d5e429a826c831106a41325c5c7c10d9a184219dc09301220cec5c58ae2a1672eb415350af84b20cec2fa87578fb21d5a3f5c7eb0f81413682690a786c62252851c7c10f92164284fc7d90be942662c1864a9d9b00746d7c02f045536865fa85f4900b201433d48cb830a232a430c5790b2520de6d78da0906b03746d588471062037c4308837106a0ddc6d5887d06c6380e04790991b5f3b3470181af1b5d426604780911b4120de4308c2d108e20c40a888370d6215bc2a090990cc60b841b190650d971b2c40f4da19b4239d284cc64f105e21ec0c28f8d899e226e7f4852e906f21846168847106220dc417889b030a3e3241bcc2d106e05441b190989f1b023c0488f8d1bf520de3278837106614647f248058d9e201284ec7b50721426633182e1030a0ce436587549f1b39e40d88da490c3037406f837710c1230e4018fca90c304d46d5883102a23e3443e88c310c13e3684c8831026a3e3284cc16f108e20c40a89099030a02441b18ea0a137132423d5099826a230c4154f8d8c9e215c75bc2df203539c62a1852e9b5702540488a1589b614fa461c36311851fd601e807b22f61fd246ac359037d230e33182e105e6285418248a19186146446a489f86b20e2a44dc87b0a322202423c359011e02440df4831908e20c40478091037e211c1ac88308d0719b434148479136211c07080df01ba0254048868f0d6210fc30588a10a7a227c2a18f8c90b71f7c40f484790e2226c66788a90cc60544423835d0cf61fe43a4830505ba216a6d3c6cd0f8133c662584ea99a3193c5f048479136334442d801d005e0e2c1ab8847044a085c75b4cd1811e0074017809107160d5c42d8847044a085c6db81ad1d05333e3368cbb8d5e1a0a44dc89b066222a244dc8710cc6216c16e816f02e2037c00e802f012209046678cd1213204e40d7889b19e239c427d824d1cde32ec73d4cd190b6023c00e802f1aea33446d58139049a226c6d48db5197613ea667c85b199e06ac84c4ccf90b6023c00e802f0122426409c81b11136367466784fb049a366c65d8da6a1330bcc6fbc747100a19ea6d0cdf703623682766c1ab035a36026d9c1af1b6537466e881ad1d9942461608205048542264ad8152a0e30aec80b505f80ba02f281fc6550f7d40f612c880b22420cda81bc20b041a192a818c08b055a1bc280bc1fd0485405662b835b01751ace03581f70d652d661cd8b58a023023424587789f4b03dc0808cd09db301648084ed79dae156c2b08ed89daf3e942af8ed6a023042414680bca01f07741a1819ea0171994353500985720b62803c3b1203d4006267852e9ff7165c7ef867a861301c41844ff58af216527f7c45908ae360a7f2cb6d1f953f3e3098fc98d9a20027b3c3990912102c5d0cba107cd0c2603a851286030c0431183089ec700f422c80a49ec314ac22146e584fa028c372913a9d57073c08d818a959f01345674e5f81260b0c0774e3f858e0902663c5590a3d1bde20884e90dee01ea662c117023635ca37bc6f7027d330603490c49977168c1154cb180c600e2656c5890ce6192a655c2d706ae180405782a4995316b42fe85ff0181329e07680db048600840414c71892e31c2652c1c921e2056264dc5f519330d7412b8346992b1eb441187ab0fb217cc649c61f0d49324608480bc99130dac1718346990302dc0e14c7f857a0dda63ec391166215ca63dc5770b251ede2db87b70f8531e6091819e98ef179c3f14c7589ea19142d34c4789aa13d2473c6530f81238e47188e70d5e311a638c3a307f931a62b9856f07222cc41c54c618b221f1c3ee43e18caa1f021ebc3d700460f8262fc6af0d4131663e086cd0c2d315e08580bc98a30174237839d07b1313616e874705e1312e3cb880c988f238c82688e698870cc43414c3f89aa13da61dc7910f8a164431284ea986f135427c4c338cea0c8a618c3c909f530be3e087d90bf130b626984f698570f3c2d64c298eaa41148b44c278cea059419148e38c9e0234045880b0f9e17dc4714c2586ba0d223dcc7b90ac5308e33a81650a1d30860cc853a983f0f2481b4c1d8b0e00e260bc5430a6130563cb88030cf1304626787a90f2613b2376c6590dd91eee3dc87bb0f221ff427686210cf105360a684f8981b161c2c280389813135429c4c058332300626d853a97f70d4c3504bf7829213da5fac7d90f812fbe40582df17d3448419d4be785be) (ReplayFast.packedGroup 6 0x3542648f9e9c4717748b588d907fe039c06a807500de3c4c7a188bd0a3635747cb840f1c453c4e2ee902b1e263d0c252916b11b201d40378029117a146c8e091889e2740ac07380d507fe13247894f438bba45ac46c917510c619d4887887f0ff61d048664f1380ea01cc03780291e863c4c6ad51c19aba3c4e8e08e1f049a3c4a8c4c07500e63d148c48f429e273c542098f12a3833ebc2098fb2a37b1fec3c884f0a3771dcc88090232206003489345dd8ab2177289ac4c91acd17762ee83ff01ce03542649134a2cb160c2d451618c8a18e42884d33a2c234ca89ac4af22d6039c072806f1ace44d43068d6a9c2317bc2f685830b59231629b85568bbb231420584051c22177425783ff01ce0354039802909923d247cf8e1f1e37093478d4e1f8b462eea462d16b1c3e147428b88c522ea21ac32e8675112243348b2873e9c3f12bc1ff8e1ea26b147428b88c50ce245d270fc0e701aa01d47114e11895e384470f4e2389923eb270fc3ff01ce035403a84c91f5d384620584af07fe039c06a8e0d89923ee22eec4af07fe039c06a8e0d099238aa2ecc5dd0c721762706c4af07fe039c06a80751c1a13247114e0d895e0ffc20291351c3e38348b585ee9c1b01cc70885a3049a3832512c02b00362892588c1b1162146e632f86a4a36f0bf415b8ca4a36b180405b847ea3670f3c2f751af8732110a863c1cf218d46a63fd91a58e820bc28d1c7c52343087c2cb519f8b3e0f6a588c0a5162204fa8aec35522b9467611b8872a3371b4c86983e6976b2ed405246858cde0cb43424ba7872a2e9a8cac07500e601bc69791939dda0944792518980ea01cc0378407082634ba8c2c07500e21442315c62b05e145fe125824d1a8945ee86b82f0a2e3039c071807500e245c28bcc66d22eb01d403884d30a2145c628884db0aad45be43f823711a145ae18480e701c601d403885570cda136c28851659fa21a928b0c24b1a8d457e00d80290bfa18041164c8186b632028aec1990379456e3a082f2a29b045c660514986a20e323ccc79922d1451e127824d1dfd44e62ff85ae9877160c2ed47b998761ee289ac0e701aa1322859c69d216544ce0108240830f1b643b98409030d0da60e58368a25b1914324820ea2570b8c87dc3530691084e07c81d3035e14ac584821321f5448e1ca840307cd447681083fca233127c1fe51098b8a405a762cecb049e3b12882c2c7236d43fe23790fd873a112a87dc119035e063229ac53520f943e61048240a1eb0d5435050f18a560642372c2ad0dc943b629b9002a1d70acc11c50e980c210c41ed50cb888a2e4a85ec107010506e60dc8c788ad715ac1848fd6a14f0d6c0df81c3024641f2826c7c10fb217ca81ec7d90f5532261a88c88a05701c403781769eaf01cc121802f01dd16463fd87c50b213a8634583510d413a5e2698e958cea192a729c6b1205538de26b83da9c070ec4700c5790b2137de33a850e9beb18843118e029b8b37143e485930c3e189c33d906305e937163a2880105ea188c33d4c618a86318431286210fb71f6c2f94cbb845e0b2c3034c618a8632544504c3b8a2e0ec461d44e78c4a139c2ca4be18d3e06fc0de8059017922362c1888c91730284459c7c10f061192454c57918c217ca450c5430a59206e40d87ec910f15ec2f9488186b6180405b82a490e30eec1e6803890d301740604857859e1fae32a87ea8e5b195485e45659a563cb42028f2e84a720d41298cbb0cda094e06f856501360d5c41a80e1011e024c43885e90bfe182415282a7059e084406f802f0482094c4748895046e3cea129c8870cf61fec40087410e5a276442b825310d121c606f883501c218247c7482f8f8e1fa23aac58307ee176a04dc09b0acb1d5445490bb10e10cee7ac8dd904fa3d7204dc82f05c2026c41a88cb012a024c3aa885311023744466833b11761594476433b91da214c82682591ba2233432d87c1207a0cec35e835d214e061441e83590d420e242fe82cf10da238410f82829103026c3aa8853105e231c44088ec911b178c2d348818ca60b8441d487d8956184243dc2b30ef121e62578b8a90eb00bc120482f813622543aac835199d026e04a87550136211c85d882f11023a84327880b0f9e061444682590676189c2fa483b86c640f2419c4b90ae51c667e886a68acb096421e8f5686bf1e5c275409b811e024404d835f21961d5404d8df686bf211c1af86630c9e20cc1b0c51917c10d7e047809111aa20ba04dc7550c9e20d441880930122212404d887b0d1a374438c887d030a134c1af8e9704b222321afc51d10ea1d3c43c80a1036a04d40bc409b906220d43aa86630ab2193c04a808f010a024c048880d0f7e1ef43fd86790a3a20ec1708259207a3a547298dc51eae0d841af809b035a431c241848b0ac920ee0d4808f012222844598dd109a620ec3a788b91b3d213633c903f0ff5212628c88418c9e20a63df87fb0cfd1d5641a87551092211c414808f005a00740488841029e04e4422ce011bea06b46bf4755906a037c047802f01223744426824121d221141708663106202440c28e371d1a0bf43aa50e99052432e1ac90caa1cf2b5c0f848358662438c41a50e587861322871c65f170d438632c85ff0d41435e3e48744a1a30b3c30950cd85ba0bca865c1490381432609a81c0a18b)) (q (ReplayFast.packedGroup 6 0x42f244bc2c1112d232e34588caa3e747cc8fd80bca3ff321422684d523fb0e7427c51fb8042008c13880ed089947e60cc853ca3ef14ec8fac649205947ce06c80db04e200dc22651f1893a03ba8f7c4a1058a03ba8f6d1ed1a3e093c78251ed849609346a151eb895a158a8f4c3430719479e0cc9134a3cb1e9429951e383fa09028f0c7c10f0611828efc2e30641477610e8592a3b71e143f747fd8ffa443a8ebc21918f5474e15d8246a39f00cc00f822aa35746ac001801117414736019868b069e0d1c104835509b606828e5c1fd048947263248324a3871b4c03d514180aa45028e0c39507d502fe08580be886b126c21a51bd894246560f28556a1d707ec8754e7980be053a6d9c3b31fe936966d28db31cf1464e088856ca31319cc2c185d4a2f340b41458806a2eb2a4c1d98a76905f20bc3094535826214d258ac06f020e2c528afc051085242f25cbc107172d08a614585a303fe08a289ac4d50a7544660ef8c78a1cf192c1d090d58b1600e27bcc65f1ef143061cb8457088541d61bb8351205933762df911892170814485490186222f3a47bd193049e3372462c499118923be48088ef043a23da480c21704322402303c6710ba9181630280ed0c0d40c6353881f0e9a1f4c18186270b6d40562bb87b718f53f6e31c86310c7e191410482bb04853f4e86a81908b2319842bb85910cf53e9616e8fe69f33039c072860a9f23133c2754f799fa61a9268dc0451a353dce09a8c2c9ed7070c0d04f4d8a6e06827a0c1c91e813d260e490e69e8f44ec39b9030978706c407a8bc29e8b19647294dc1810e02346e04da5836206ac6d24f418202330279fc35d10313c960e48f15822e449a711c1d7224d38362338ff11a8b30fc1ec4d3f83ae054a5bad11501452b0600d8ac0966f2dd40d041b9966e06e2697c1b11a5d1ade04581fb0d6d34be07a80a4966f01bc0388b369a5b1be43864213809a084a68dc1b11639325e22d80a4990f011407a8b109907191427c45158ce214525cfc281014d2e762c185a6968f0e145a348bd80ea01c432286390a2921de1aa81a08bbb1d1c17b41b9837215041844293a0c60bca0dcc8bd03721ac414988770ae60ffc202840b0bba1ac400b807100de2e7468686a1070605f25cec5dd01ce039406a8f731a5a131243bc1b90526102c202807310ee3d041278b9c90ef06e4149840b00e621dc7a6824f1ed521de81581b90526102c039802910ee3c9c70f824d1e0d21de81581b90526102c039802910ee387c1288eee8b2f435c2cb4877849e06e22eece23190d0a4e45e86b10ae601d41498fb3037201d414988bd2056325c0398f451ef21ac400b80290bba093478a824f0fe22eec5cf85ff168d177603a8293205606e40398f450052387c1268f14852701c4037817d0372104445e902b0d62005c1ff80d500ea00ac00d8c831f3232741958d0d0d4217741ec90150292379c14983791f210a4e03880751cca01cc7a382fd10ee093c416824d1ed2028478b82931085177603a80731e8e09342ee8f169a1b039c06a8e0c990706e420888bd0d62005c1ff80e701ca035403a84c51a1a320c68d8b9f1a5b0e0c7ed82d89a3701d4039824f1e7d343606a83ff01ce131445e902b03721ac40148e231c3e11c468682cf049e4652686c0170d4201d403983831e4a33761268f02944b1ac42b741b9917a06e42b4c6b10ae506e6038806f02fa0ffc07380d503721312234c5491fe106e645e902b061206e4234807500de2bd4574840315c911a651284550ad2351c1ff80e501aa01d4038806f00ca00a468d8d5d19de34346908d570392013c69686a108d2180423a8d6305b209c466e84891a8a44d407a8f1b02b534b60378d2100e634c41c1824b1a89346e51285691a8e01d40378d1b1a3a34b47fe8d2f07063502697c07300ea01bc1258d2e9a5b01bc03a8d1d00e634bc07280d50c020b641258d409a370ffc07280d500e601bc2018d2d1a3635647a486a10c020b641258d3e9e931a7c7088359004e006c8bc814e944b351c013801b0052457c3f88bad1ffa0d6c408cb5b029d1776013801b00521fc45dd835b079e053a0dcc5dd205622f4184845508ce11cc23883ff1c4606e440848278a920682408c5691a8e3a844088a25104d351e03a807120e928960148e530fe120460378a251ffa0e0c6a341b987fe388c238847308ce115445e902b061215a42ee80e300ea01cc038806f0052387c7508827144a3ff41bc8383037234f46a08d291a1233a46a18cd919ee122407a8810944b01bc512875a904f0b3c4138f4386ae0aa2413cf4300de3e94072807500e20194014826f104e3d2489a91751a3a33946828d1f039245ac24490c0a2eb01cc038806f008e029c37187210496341c673916b839207c289ac07300de0abc1568d269e9301bc0398cd319ab092c66a4f4381ca01bc014827904de3c6c669827b19ad3c6e13e82811a253c4e13f8d369c4700ac00d865b0cb20f72706c47109892896073807300de00ac8be8215842a1dc2234c0e701aa11a42624863843a218a45ecf431c4617748b588d907fe039c06a806f117a146c5128e0d1aae100489a4e0d8bba45ac46c88bd0a360eac8de867e944b17748b588d9117a146c71183ff01ce03542048f131c1a039c06a8073144a132478d8f489e27101420483ff01ce) (q (ReplayFast.packedGroup 6 0x195440587a50d7e41142198e071141135e2fe802b012a191426b85ad08a6036c247847f00b602e426c8355206606dc27d4cd1955640bc54dc4d32455296632a91a925e62d6c1d5839d08a20f0c54d92f10d7e1f1c32f8cd12342147452c4a9b92f62a6c527851d234619fa979d2d308a20e941ce84f4a5e3132c4b2414d879e13e42fe802b0c8e161c1d392db08a6048c075848f029a0682969c3cf16b546a68d492d29b8b04d46e252eda21e3f843fd862723494b4e4c08aa5043e371409a92d3075613ea969c21f1ff64684311917aa35319548d48c8508a203b401b83a5073a09c435f8c89208a281416e92d305e546a62fe91a908a600dc01183a7044a30aa8d4c5fd079e03b490b8c89140a4bb48d452ef80b202e28d4c2dd0bfa30ac10891a8a5db191427a52eba4562aaa974c5432225468e8d187faa5ab29b449b92d51301479640591e525c54b9e10f92cca5cb4b2c55452e3a5962a82970c6730b16192a96fc90b068d4b760c09046829b02540a68039073a11fc0db84f8a5b740b41a482c304e14b6631488a0a2b704d48ad52d786ba0d2a967c64f0d7e411496790cca5ab203405087170f0a118c0da83ab25a704d427c52d1910e2aa2967c13509ed3096832818118494b3632a8c4ca597221c856900aa42f485c13847cb910e42b491a435f9c020d7c3e552c9a03a380291ec65312f648f44c04a698ca629b491e8a68a58f194c54d923d15493e962bc86531f4a255290bc587242d4afe3298aa306c22a5a950c65317b2491a87ac68b21e917ee26786530af6199444385fb0fba20743ef92bf0d4d19be95089b08bf715ec267865322e642ac3f98bd30cde17ea962c4cf19e14b0e10c8fe089cf139c7f352c18a324ac295fc35d05b60d1a95ec0ed006e09c2337c2570cdd4aee0c0834aa573087c942466f83020b6c816432185c632241b5866f065a242c19052b78042276a60ec5af0b520f4c60e52b5a54627d2959d0d705ed4ac632f884ca55f136c95452ad86aa066429d86450c92201c2d6846f037d426633a909899e3194c6784b5196a22842955cc990d4d4aa633883f70a154a9e330867aa54b016c06052a385ba0bc2950c3b30ca6203435f8c2f0f0a1f1c231827f1b654a7e10f85dd8bba1a3294eced50f814a6e1a88c5e989b31343464b5185ba2d4294cc74705e94a5e1a882e306d60d2294ac0a1101a1e142314df5827237d2947c05b0175382e94782f4921b14644864df59bea382a949c139252320343a182f30f2e4a3e31484eea43b20343cb921ca51b042c05d528b84220bc21b0c65f06c14a26247844ca50f0e8c24b844ca35346a488752858af240742c95283816a0a92826c57920994a062c1927f8ce2192a93ec467091e13d426b84d508a52fee3458bfaa4a3036406d9250a4f7025426c84f509ee0e740a28038a4f341ec4eb527788a6123c23f41a7812a13d427b839d034d05361e8814ca4eb0d5c62f52738c9e19444e852719c2216ba937c0e901d64942936c10f01052f9e0c08be6a16b17dc85a87dca4d712bc3085269878a46d292ec4bb01dd00ae015925ca4cf195c35686a0a4cb137401c52638c8a181a922d245139949865e981350302070292fc193037d49760738452a4b719c428552598ce2177a75bc6551d6d495e3cb87caa0c745a4831910ea4ab126c1629250a4a708340ff85a8a4a309dc01b8452a46726cc91989b897b3197c28c8bd924511ff63fe881ea49f137c01c4a558a32146c52a524d878a2232925c1db02520682705c6790ff61d043c88e0aa49318a42765247a47a2a8a922cc611389490e8668a10a48314647e5466b8bc2160c3355049a09213ba5cec5e1173948fe62584eea47b3fa4914523b83020d743ef82db21f548e685592378fce1842916c5e1245948d633286a4a45b1a14916523398c226d2918c57923b948be63d8613049616da916c2410bb148ae336850a8cd719ac2ea5229899e2282913c03905d6489626f864aa4472aac2a18aa2a443008c115521f8c5a1a8290ec51909e1486e01480e504ed486616b82a898bf195c62f5067a0ce19e22fdc57b0bf5485e0ff85ac878f0f1c23f521587a6484e11185aca423193c32989baa41f0f4c23f520d8f7e1fec8874ca580d23292905c32b063d21760dc885ca413145c28c8922a40f145c28c8a5aa40b145c28c8a5e97eb2fd42fb48ad837222b2901c651185d480610282c104ed3e8620e85df0bd13b5e091814e979307fc115495792ae1a9a5e2cbc50ab615845e44ed58fb2221a705c4ed1c0f18a41794c2f8af230ba65eccbd0ab6158476b84e91c1532f67038fa10aba3b525e2cbc50abe32f2714c5170a32269a703c4e91c52157470351fb9a8e2d1a5bdc0f516f52b660e68ad896cb07445b24d1b81ea346a859c69b216516d633285b4830f03fc0c346e581ee1b92882c4db184543c607d81ea901f075c407411f81fe047a58ac08f16292e7e0238b9e8d6f01ac35b50c183a643c274bc65b1d2d2c2607c8b08976301145d84815856a2052404c03d10113f563278fd48453018c11450a189064302462c1df118934be0ef8f4c974701146974b9983c2441255bc10b156d060e0868182971b02240468b9901162e348508ba29fb71a2434581a5006a42c4075845303ba026229ac1df0a6916f62de8fda8d071ab434150bd80a2) (ReplayFast.packedGroup 6 0xd742fa852f12c3095c95d493b829213ea49bc149038524ae3e0843d0f062486255845e91d718147c248a1842e0bc2424c43d1fc60c842f9825706ba18941a581811fb11e4e24a860509961322299c43d17ea1f0440582570fb23f441a3835d064114b67e7910e829b0bac325409d81d20794823402b813a10cc0158c05029a25b4630896e829b0274015814d0a5a40bc1aa865508660cbc357846d12d2321401b80ed093648b43e08ed514fd14b604e802b029a0d5432a8433065e483454144cb8bfa4932236c6590bfa43d20a6c3550caa1a2c219846d0bfa317c0a6446d94f602542198c8514c203b43e0880b0fb23f443d285f3064218941ae92dd1fb10536545814d13e20b7488787fb10021d0485586cd05e211b42fb414d8cbe322412b90b48057479c8178a9b0a5a05348f3802b013a14cc4be84cb086617f41e7910f0ff6200485586cd110e18444bc84af111a2582299c43318c114b604e91e70caa10cc3e0868d0fb21b343a38bf525a617cc2288627074a0e7427c813505ea11b613d8612865f202c3d287c10fb2150c60b88a10302189431085f92226069e12b92d6829b479c04e81a70caa202c3d28fd10d1a1d1c3e087d906aa10cc23682dd065e0b742fe83cf029a4a2c2d6446d88da27e20d3cc89034e321495e8450829b19140a641a7879e17f401592971912485c076826d08a6008c1d281a68997114401b802324f511b62fb83210be6095c1ae862506960604299432f85e6114409a83a523f90c862f9861f0d4d0276265846d013a1954219852d12420cbc4c286bf10161e94914897b043a0c82197c09d08da132c29689210caa0cbc475821f0d7e0c8682287c70f2631ec190884902720bd470582dd0762283495789e490934a8c48743218f2641141908849027229cc17a851924912126424894091d7195449d81390d7e411426d90cd18462822197c09d08da132c296892108660cbc47549218caa260449b8aa502724a7a296c65512e62a3410f86bf208a4ad4190920d15290a1e32a86bf0f82411435e82f5050e025c86444cb980a10cc04e846d099614b4475832f2479232609a81bc865f195496386bf1016087c1d887c70f4a31ec9148a9f257e293c2f2865510161e9491492cd13fa0cbc46448eb88da10cc91e843319a24b1a296c655180a10cc8178a811016150c7e887a511d614b4266925a899711b48d18a0488db132c236839d0756027432a8433147a1144532892b086619547038139243a2482532c981126e4a545364a3d899611b41d5809d0bfa0f145328a3d15122a4482792049523195435f8793075613c409c904f12812a264248a3d8caa1a2c5248a3d14d314744144a658caa2a249498936924b2844426c217254519ae331884c899711b41ce809d12d217f49568925073a114c24d902f0cb217f487a83c50caa10cc26586af240a20a492344cb949219ac2658a80924b0274236839d12d219544924969980a1142492ca8906aa0eac21985fd08de4ab454b84cf0d7e202c3c987a524c213ba236c46d013a1954219881b12d229a449592c112434a1c32a8433101a1e144908a6509b648aa490c941124a381c35783ad18ee2482532c98b14f212b40508460925725cc532892b095a02848f04a69813a11b440d85fd0fda29a4345835118be25044c581390caa441410b8b5094d317f43458a3da5362a524b4c81b08da027454489370caa1afc8228139219a28f240dc46d013a10cc8178969190a114406d849b006a008c05c814f14d21fb440d4a699512260449b8a6d027202846c849698bfa25a4817865508661fb4534904f248d29a654a866b173a18124b4c65508662a2454b89370d7e202c82287a517a606044b44a05a09e2aaa4b4c139219a4a5c502446d980a0274219902f08da1fb44b48c850936206e32a866b14d2202c923881b0f4a1abc1d6922918ee293a335c65521062a5433588ea92d311b41aa86590d1617f435084330d5e2a549508aa291d72a044758a9088db40bc1aa865508662a2454b880b0f4a2f4c0c0846d25d61fb632a920c88db191432483a5100e11442fe85ac87871a2c01c82e921cd027632d865508660f0c4b4809d1eb60eac2368603101a1e143f691a114f1381e40d892488db0eac32d846d1c0e46863578ea094e719544c5929f155d02764b4809d13022a9410f8c47075646843e68747187e04d417a82dd147b44145024969878602748f384d50a76195421989691eb60eac1e79287103648ac53c49698302135432a843314b24b521e1c09d09aa10cc51e91a309ea0eac1e186550d7e1f1c40d8a73234225a21e1c3c30caa20a4967851d184627928d1c981154a40ce10f8b658cbe4bb251ec09d23ce135429d81810caa10cc5b292d51eb60eac1e488291036147451e4f5b988e02725b2c4d514b30f3c27a409d96ca0eac52c809d205e134c9158e0793162abc668c21f203d2d9652c809d205e334426984f916ca04d4219922b0caa262c557821f0d7e202c82287a525b20bd2668ca5919a1027604e83cf09af0e74228409da05e10cc66884d7190a11440768481091e00dc1d2809d16cb48ac551409d84e21954915809c91d7150c91a409d901a1e1440587a5131623ac53c84ad0a86228460b84611eb61884268809d01422d9488944d799a240bc26b8a9b1545135e26b84f9026a)))) (q (q (ReplayFast.packedGroup 6 0x13ae2a091b886ff421c2bd8c9a865f0b7477f418b86aa0cba09bc80b1fa2197c27640ad805604dc82a8e29015a062c27589b1134e26ec4e289d7099e10f41bf44eb826e00ac82a80ad031638a490884eb0afe3f944c9457fa42215fc33f8fe5131919fe26783ad06fe3e4421e87971186265a2bfcfe5131d13ae09b9055015a38a49088b6d1f9626420c5ce29135a268c4ca89cd136a062c4de4137815a00ac09b437f875a12a4275845f0f061e520c5c3ad0cc6062a09bd05506aa0dfc09b865525821a3440587470f9e15fc52889ff154625f45358517075a12a416e8cf111661894178827f0be915fe32a880b1fa220343d6857d0afe145c495457f8e72297a2bec9ef0cce13b62a186a4826f0d5482a837f035204da0c5cc151f2104de32a8333101a1e143cb87ad09da281c5378a5711b6235c7ad8a991556133416e83ad0cce3fac7f3843d08c63b840e9857f0afa011409b818b0e1e0062276c65510161f3c7e8880d0f5a13b428d8a551472212452644ed8caa20343cb866b13d2278c40b89f886ff1954276837f148229a4541437f8caa21e432a837e89db19549068a8a815b41540568e29005619fc4c2921109d91ce621e922889db0b8c345880d0f7e1e5c3d687fb09da1ce44e244ed86aa133c0a684ed134306044644739935626841d6906919e21ce44e04985935a268c4de892b875a4b1233fd055135226cc4dc843d246502b601587ed015913365378f5b15323f6455540ada0aa22f432a8355101a202c3cb87ad1fa21f3c49580ad1216133433f84cf037a04d427692050a2e212451f44cd85c60d0c193c165064d02b632a880d0f5a0b8c345902d068e06041ae814d14d6294405683ad0a2e17ec2668cf0925729bc52b8aab075a24aa45ec65506aa2a0c5458879952a26145334803899e3f623c9c021006e0f6239cc4cd0bf7196484c437f9052147451b8a41130a29220a6c4cf1ce100ae1aa802b203617f40a683c50b5a2b2c059805f03810536015906f06aa406c2fe9055029a136c865853f09920dfc56585ad18a206fa1bfc5fd0166483a0a6c5fd1c1600ac1aa901b20aa1ce456585ad0b520eac1df85ed0ce206f409a814d099a0dfc2fd8653247d17ee77989ba86ff17f41aa802b20361ce456585ad077e3e141ae8fd4829b1964345814d16a100ae2fe81990e7217ec01580910b4e0efc7038c890b520d543c9909306da200c236837f0c0a3e3a401c67122c51ce62fe802301660f4c527467f8caa21e4528402b805602442fd88bd077e168c1e283ab032a066482a85ed0ce22d4426687391c522fd427587950f2e1b34401867f134e49ac4e64bf5936626ec4da8a898a863de239cc199032617ec1aa8091077e2fd4338819516a228243248347151213341e283ab20aa195439c8ef319e241cc3a48f890a2e29444b3854305a2085c62c85611d753e2616e865513063bfe10b8e349de719545458a4b12ea32f6257881b85a2316239cc5fb06aa02441df8671032a2d4432483471512095c1e2905525621ce428c851b1b6e258a39cd0731036443c3fd87390e8232f428e92a313c136de168852c997b25bc7e18a7385a20a0a504c6710aae13f425085de90373f0c28e881a917b17f41aa85ad0f27463c11282e9068d1e3e33390308e93281c28b89e6815b19548438aa0805702b41e283bf07560dac1ae85fb032a024482a85ed0ce22d44266802b1c521d24275878f0f2e3f44401867f0dca26623a4d07b137500ae05683bf01220f142f686710bf606545a8846d06fe00ac32a84cd07560d543c981c3026a48fa372c6670d4d00ae056846d07020dfc1a1802b077e02441e285ed0ce217ec0ca8b510b4617f482a81a9066622b453981f5225a17047c4879308f63fdc3728fc3103614743a4481b842e257a3c9c1b7217a05fa3a4c21712e91b9677f8ef31b6e345c01e86e48057231401540ad815a17ee0ca8193033202442c38585204222f453940ad86d60db40c98199012217f42d68225212600a401b8a4f015a06dc07787930bf60fec92c45fb8bda0fcc25985fd08ee23142198343033241541aa909b0a2605443a49233197a27244de85fb13951d26462843306d60d740cc8181103600ac65e92e50cbe19ec3fd87f922e642ac3a48bd314120c144fc509b88660d740cc909b24f241ec922509b918a10cc1ae81990302195440d802b20f64b8c26791e48f2717f43c990a508ed406e323858725b53f0e10b896e9f0b0d541a4834b004a0ba45444f5b9532133c5454ee189de2a2a714ce29134e273428b89ba9c533b84714851d133d3b864d1851b13693b564f8851b13c505d685e8174813b037404e4e0b811e025406980e121350096048802514fd381e9298a8899a33ee4770855f1f852fd6039890b173b29b41a3426d8052083c13680ee96a319644bd83c3204201cc03a80e50c16177a544ca8914e52a96048802f25b52a7e2bd85f4952f199c81c4a91895a184245ec55711792a26072827094ff0d241a5809314d929ee0488093069529ce1aa8a6d0072065496d492b92562a62536c2e905d600e2532c587041d298632a901a949f49dc23e4a3d84ae0d2a506c13f109607aa504c6270be528161e789fd873a11324c2c43d065d25ee32c868b05d2161c325492b8caa29bc4958a5692f310f4630496d8af6326c80549698c42) (ReplayFast.packedGroup 6 0x197c328821f22261afc406835d208a1eb41a482f1030218a6314852e91bf19e43fd87f922e63f44612852e90a3086464948298af24b0a1b0c2870ca2201c82a8360900f139c1aa8a408cdf197c83344e7a0aa0834143865f0cde1c9c28c84e68e4f13ac143466f841a270c2bc894b0cbe4b0a273c4e7150113ae328882889cf15e43934287a0aa062a136c063157908361aa8aa50419062e827802b06aa062c5538a8f155e194c136864905c61efc40e828708c7282c61085410f2d09b60c5904f00562a9c5478aaf06aa09b4143ca39153909b646f835503320d2481692db006e301426d809d0aa614fc72f90430899062e8278287130627340c5821f05c64b34503418ba09e0a1c4e68aab0af219441368f5b10161afc3e7890b140e062c644426da09e23741364287a09e381c3288355050e253c4c5857909d61924171895908c625f4267890b0cdd118e827898b0af20d540cc8c210a7e150404e85530866139c429885106aa0d741b6905b01de2074837878112d606fc1d9809708c513ae827898b06aa13ac4be84cf0a86201c0c0814d0f521eac3d687d9104625b44c4890b12b20dac19586731829242e16e86670fbd201e94b834912b20d7416e866710b6416a275d04f10a609b61aa820d833240b440392db12160d540cc902d041a00dc1a4836f180a136c2a9853f04da41bc22642879c0e0a1c17182db0c921944492904f0ca20d544eb89990af2199c27589c5099e1f7c337c7a90fba207c4b444eba09e275c2bc83550332308429f8541013a154c219866f10d621b41aa906f01de0db4273ca3d1c150a1e703904f0ca20d5414384e71546150c3df880b103a1e940a68181252e0d24508835d20b5139e2738c8904ae26aa273c579209e19441aa84eb043e1a3440587c10e8e1e943e489ab04ae29244ff82dd0cce139c17a49ab8ca226aa275d04f06aa26644e2854309d606040a687ad10461e5a275c5430af240b412b8e0a850f19441aa8199252e0d241ae84eb13ae284410f828689d70d540cc902d04ae0d241ae86510af238d43df8a37185e2074311843309d61aa271ac355033240b448592db100e2a9471a81bf23e6285271ac199252e26641aa902d041a095c1a4836f20de09b42228e3523f122f645e821f13891b262a186c9029938d62a08e0a850f066433382dd06aa0a1c88982570a8247da705c797215a17d2703d04f152a2a2c1aa8e0714822a0a703d04f13760d540cc8975043e2a54328880b259a1f3c4fb82e3205a095c4fc4889911212c26f0c6470c0d36ce3d2900099e30ab47a34c9b9fea13a417b4c938cf23f7c43047c38f863fd2639c655065d1c6638c87e4918708644614c1585c64b7c8ef462b85ba18aa5fad1730a5d2f4e05981c296db025463949c183320d5422389c08f73145c3dc4b518cce08645a847e38bca1f8a5a8c6a5159744444304a6993f242b43554a559492095c526cc930be929262a18347205a0d740c091130c4318842974a398a86194c3df8a39103a324a520c6510f7e202c40e87a50f9e25a62a185790d5625a43524a398a861efc405881d0f4a1f3c355814d0bea25861ae8960946f087c1434a098cce444a4fcc5790be927a63118a60938329b40a380b3038126f610f89b3a2f621823dcc4af0f7126ae3e08579213d26a62bd898f8cd208dc2db498582de06f2259c4b324b924ae5e9903d0be513be27792571c01249610f8e3491b741544b9445f887a117a46bc3b1258923262568c588f871e943e148c38ca24a1245ec653203a36ca361c6c30a1d22861d68f9f1f3a11646f04893859243e2447c5a700c60892015d04f005521e626e83f10751212624c8c84902f0b4430947ed89ba192a3cac48f1909187e35c876e899b42ac7e8896c89530eb4254851720b23e421baca9712a50b4e3de87ee815b01740e0402b815a066401582d306ea27344d884ad129e30142a0929713321e5c41086cd09990dd682a82d324221efc40e837501590b4e01580ad03324a5c60285410fda1e5432a83330f7e207440b879710161f3c3df881d0fce27bc4478959112612b482b86ab0d4a18540e5861f05a62eac21b85f2902f28443cbc6670d491e5632a8a070f07199c5094739919229822bec7bf103a1aaa276c499089913ae2a091f886eb13ac602418b84ae17d2056c02b20aa02b41ba818b135626cc4de89c50a3212b42be89c10b06178c33883f70bb6181c48582c90c16178c2c183f70c0e1284338835509da0d7483d457d8c223f24834418b86ea15f44eb802b136210f44e690552422062a33fc5830cfd15f6015837520aa484409b857c86c30d844dc457d86aa272c4d6880d10161eb47e887cf10910dd601580ad0fda0dd4535857d153113b627683468aff181c16482408afb25f432a87c10d9a12b4266c2d10c290dfe16e8a6086eb1e0c3ca84cf0caa202c7e8880d0f5a0d54266857d101a1eb40a681810e720b8c1a48375205a242c80d880b0f9e1964345837f0cea29dc3258a090afd133682a880b0f9e20343d6835514de133421e8feb03024b442a0857e8f2b195435f904510163f4440687ad1556262c1aa814d0a860604492898b05c60d241ae86a90c4622822bec7390af91e0e82a88bc8b57160c2d5470f8656309a33fc3f70c0d15fe80d85e307ee19c42ed850b121647d2276c6490a15)) (q (ReplayFast.packedGroup 6 0x2a225ecc1e506912db63448b6c97ab2f547a98dcd04fe3c1a166c2cd01dd2f565ea827b0502371a5eacdbb04fa3bea5e5c75b22a202625b6c97316a112d60cb84b496a3136c74a443f887e14f259ac0630b4d2c260248b08911f191c100888e957b05f40b281e106ed2a960ee907c952f00cc5e54a8d9a8e06fc0e180911482048c8a1806101322a261ce8038950311442c2839d0b5929f611b8a8694ab449c006877894930b0c13b49839306253a520c03700661a2483e90b901d628f68be809894730e9422549c19daa14744e048bd8c92191c45e4a378caa484250fd171061127ee0b288c318662796163824293c312741fe49c3888e11da4e0c9e113c614644f349bf8ce625cc32549bd807e01ea4dbc1c919811ff63fe8d17228e3baa4c9c21713b126360f28512861b0c342884983933a09644eb49818cea48924b9c2e512e525de02e8a1e92a3259c4c1851712e91ff64a887fc92e70b9c01c44c38926130a4b4cf5f1a9e093c79e49658592090a4aac16502ed2546128824b1a55250e6a68f5d049e3ce2492c87111b719d426f82e70c95051626c8039028a13da0f3c16303cd230e33a906c915b02dc23d485182ca0c7a414c65517dd1d263a489f68ffb3c8c8a38d3a8fbf0bb41d0478380da46aa356c74d103d14ce09281270c9514be2558c588a5302ac0df44ef81de02ac85344b589c614ea220c1650a210dd63fe91b8841b0db459a409d89d600ac10686b10ae612e44a18441013a197c1ba851b137224944b9437592ca279497389a4813b00ac358856f013a15042b984b9096a12f42528943108e0d54277851b0a6622b40d3836d0a520b6c1ba44ef80561ac42b788c3013a15042b984b9096a12f4252894306aa3cfc29482db0c6a43d423a81bf0386060409a84ef137a1ab2294c38d068e0ae4294910a888300ac35885730972250c220904f152a262c4eb895514bd110601586b10ade230c2b9809d0a8212e425a84bd12860d5482787df05b618d422090f50f0611d426781bf038621440c081350762412429747df8056230c1aa88db105206043c184cf10a214bc3d487c71c051ab654b895089df15e432886ad0a66133c29784ef0f520ec43ef86671319255610f900691b70d2496d88db2059252e33885d68b2f165c17849438d1600ac32d83550d621a842b9847116b5249610f92ec91bf066429f48db8052397a106d05504191f0e3e18fd891af262410f89d4917b0ea453647db89362db2294c02904e113ae015835f8d620d541b5916c841b13ac106428787660a1a106c20d209e18d401583550d160d7c30186b10d410d7e17182db0056230c358844110660d7c46b8aa286bf00ac46186b110660d7a220c651152a27dc5418579088219443df904d103a14a43cb4375937a0dd2356c94b16a2264a299ca9713210836328802b041a1f6c46185330d5a29e455183b318963e42356c02b041a1f6c46185330d6219442b785410d5a06047c6897d117a29aa299c20d0fb600ac54a8a6711862a0c32883550a65230e2a48c048fb700ac1aa868b0c06499a106c02b209e08344618a9515461f6c25c88d791ae297a461c20d005620a43ed84b906bf1e0c267835f10a3230c4b348298ca225d495c89ba8fb715a401547838ad2129425c8a511c061cc63e292368da3194496446ad80561ac41aa92db037e00842f8cc570ae502761aa819301390d7e1d8835e88c71ab46214361903a1a9a143c3b1147d069e25e84b501dd062e2a086d08057069c0158137209e438c5534137834e413c0158137155e062c28c90551519062e01581a7026e413c4208aae826f4154015873105c60b6c0c5864f034e0a1c09b836108c6150c26785f0850f00ac39882db0316069c1aa8199050e146439c89b6850f062c3988c050a8236ac32f86790c92066429f83550ff23f44354835d0696411c0df80e5050d17c632f864f0cf22f643fd87f921561fcc7e885f114991cc682a83550e620dac33a832b18291cc6106818b0c9e069c0158731026f146409b8a7c8e630d842a1865f06aa118c26788de88c726dc33589f286c327ec33589be831700ac0d3904f13a219541b0864905b60b8c505818b153a150c3c1418b834e00ac827818b06aa066461084630a7e154c40e915b12490d860d3904f0056274432a8355041a2a742a187bf0f82202c40e87d90f4a29520d3c1a706c2272c8278aab0056468a1b0c3610c922fdc41487310316069c1b082e30fb621444b7895512ee198c2678fa48fb720a439881a706c20b8c42883610c92066429f8433184215040c58579034e0b8c4aa86630fb5214646d92e713e120a60c581a706c20b8c4a689950cc620a20d3c3610c922fdc0d3836105c6062c3988519137227d497389728e6313ac0c54287938247ca0d3c1a70e620a1a0d3d055050e069c28c88c31291069e0d3828710a22a244a548518cbe21420d3d055050e069c398c5790e61069e0cc83610c9214fc2198c050a820a1c1718355118625244a192410ff61fe48558fd117aa069c832492589f2070423791fe86c341541b0490b8ce2192c393c58921a90d8639383611216260410f8b650315242e2bc818b0e621c9a46dc651043e1afc82287c719351c9e1b087271395201e0cc83488e4f0d84461894c89cf413c4e6436186aa0a1c27383610e4e1464403854311b6) (q (ReplayFast.packedGroup 6 0x3e242ac84e5166e038c1c8816f0436338c71e8fd50a4b3fd436c421b8d623f7c34f80e3072230b41c6856f03ca0d74030856908e215040d480970122048c63c900f06da0cc410d8fd70a4a17fc57d829e8a4b20647d2421b88e2025c0148d0d07922eec14f860281c7156407a8f89185a018459b85691fbe11c434f86b10ade124c0d681a9010e044426283b90846105c0718fd50db21c840f881cb0a4a024410d816f06fa3982292c72103e2072c292837d1fd514968038ea684370e2c0be82bd1699038e0718cfd19da0244038816f18d1038e358856f092604442ac84e501c60af41be8cf901222d340be40e387161494071911902de338a071c0250436038c0ef8a7e8a4b05bc675421b8222124c85f81cb03e21c7c390879f04360aac15b825f00e2339a10dc06d0a82086c2448d6306ea14926b1ccff19de1bdc6b14b37985a06a47c4855909ca3f2c09186b10ade34bc0ef8b369f9707240a881ad01ea3f9c7e5500789ca3fd63d0851e9fbf1ac407a8f89035a30b42b781a90cb63a8488c870b0d4215642728fdf1faa1b6439087a103e2072c0e48ff50a3e38660d48e189feb0de47f5c16f1c713f7e35880f51f1206b4616856f0352196c75091190e161a842ac84e519fe3f7c0e58fe783e21c7c7f2c79f0a3d3f861cc848907d13f7e67d837919f13f5601e807a9f9703d467f8e3d007a07247e4c29303e13f0e06b80eb098927f624789fc9f4b259c0508a3e9f23007c7c84f9d85c20ce27ccc1df033d36ee0318039078236ea7c8c03507b51f7e01b80350fbd2ce60e48b3902a53e263588f859fee15ca3b5c76b0dcd089602a822b044a17fc2d34aef82062bba7acc20505820902763c111083e020a2dec5bd20e216b2592c40716493b0e1ce84ec9c3306c40d68e1922323a9a727c16502f908b603186fd045936ee031822c90b7057c28846a990b61aa269ac499089533c6324863d0a1d2d0e2a3818d21ba1ec2472c73110c123663ea882091a7137c28848d186560e1a0ecc5790f921f640ec8592919f48e42f948c180c62a22365c6670d96416a457c355069218d41a5809321ea18048234019872e013c00c48a38a0613f481b4899836e0682443c20904891a1e34384c890ff17145ac4867807e04640d580fb031a36ec03d486583ae3c52431c48d2245217e242912290b3024c16080ee904b12241cc83e6900f04640e3818c9003104422d8b428f7715740e690f08def04a46974679891e11ac337c0bb0046113232fc03f0ded17961ca84030bb313a41da430983960c222b1c1990c920d22196c35506910c7e09c90cc861303ec0f48293a25201ea073cd4701c6009c75086a106b2067a032c66d00ca039c435866d0cea224416e8c2d026a2982073c0650ce219d431d831f01ce4b3c44240e78ce2019418f81b901ce19d4439863b259d039e33a80e701c60c246168557026a311c1d583c9065a0b7414992a6865b1644441431f81ce038c43383090aae311c1d5885d0792164443240658cea19b403280e701c60c242a08557063e2154435885f0a3218f4038806f004e006c337835d06c605dc2b18858863f039c07183090aae150433886750c7a0194038806f004e006c18f832d110a230428c866f06ba0d8c0bb88a30ac7053c296c351100d0cb60dc83090a8219d432e863d00ea01c40378027003605dc09a814f03520d6429685190f7619e419685630ff612943c884f1075610ac8ce452d9032418c1ae880711310c7e815866d0cea224416e867111ca0c242a0865d004e006c0a781a9046e14b418f83070d9e209491a452d81ce0394039806f0c1a34d218fc1b901ce0394039831f0c1a3b1a196c07300e201bc7278d311d860c7e07d81c903d21c7c36b90ef00f6001489341d993f2084412b82a080cb3e6403288d9037222bc35781d918ee233a0ecc1b9115e076446886650a5a402c1ae831f22de218c7ac431f80e601c4196831e8a5b15dc40e881f10421f143e986cd245d076603a80730bca1762032c65f11a2198433d87f91fa2200436687d50ff642ac0398071246a402c0ec835d1b6e01941b1920b10fd019603288d30cc2221c2bd85f50c2214b424585b703f633c232fc07500e6197c92c4cf1820a33c232fc65f037222bc03980750bb2178c467806f0aea3f842968251049634d27afc3c911193d6e2e889649eb3199480a4187890a061a7a9c0b71709009600e80249857180490a4b9f8bfa30aa58ac1e5162903de07b8b9e976303d45d84d3b8bfe34ea7a3c65524e529063458a4099471a24651822f205e026279ec2e923993c1603591b698d31ac46344bab83962eaa77fc06923752c460228b109df7103c021807a9743061c20490230ffe00540028ba09df30b5c16a80ee9de704e48b447158e2a45a2770c2a9054e0b5413b4ed58a86416a75dcc8906d60a2c1c64e9581564862748ccff1d1209347484e71811e025423e4e3582d214444f0850e9c0f25cc4c04e0382ba0c926e6c649186504ce31d863d0265371e3238639064536ee86e86d49b730d640e149c18ce6176a3a4c9c10e91353e22880989a77161c11085a89a2f00e40ca8a7e8fdb19d43f6428384b20a0a64dc5490add324e2a48c0098973c2c6ec827f1eb1310e8a8875a985f19c49124c258122024c8164c159b723c1413e8ef897df41f40df4a89812a) (ReplayFast.packedGroup 6 0x102c7a8421b804a19dc67d855901c603d40f9871d222a43741bd86b1185a15cc2b7849309e63e2432d86910d3e11c410d8391071a0c4c199836b06da13142cf8383023a180c75582cd0686166c67c46039cb233a42058e56870711c42498061098a0ccc34890dd09e603d432d8383179e0b347558e4b19ca102c724459f80c2169457d4383a22a180c1ed859f17020e0c55e80a28c07025c14f83c10c05148601883da86271ac42b7869f0cb615cc249869104360e341c884f306250f0e01e80a28707025c1c18bd4862711c4249831309890e0e691840b1e2d0c4e06c81e506ee0c4c28842a3985a13cc5fb402599f61ac461685730ade124c27980970cb601d41cd90291ff215442a48025108e0f0c46a40258cb6009400b8cfb07361ac461685730ade124c81484f31ff2018407a80e30ab207cc38e9115007a029422a83db0b06192c16d8533014601d41bd81351f12025c0be83830a42206c15180389037228c1018bd48a4307cc38f879f094a1394290864f10350a8e530882a804b30b4358839b00ea156407180f503e61c7c3cf90ef06f615bc2a080611f12139447e8091005e00b4151852102fa0cac67388351e7e009247ec6b1185a15bc2b98cfb0a9215447fc839b092640a403a855901c603d40f9871d222a1c7c877837b09e63e2432d83c30286025c46a839b092640a403a806101ea00e448481c911f924261cd807500c200e424990290e4a228c1018ce502fa0e0c67c48fda24e001408d80a31032228c1018cf504fe33ca151ccef19fe072415143c380c2048c1e1907c8cef03d42ac80e303e61c7c36b8fd519f61e7c7c484e511fa163c48486770bde25a2484c0e319f60dec6168f89121123f607a855901c607cc38f86d71faa33ec3cf837b185a3e2447e890982fa0524198892291fb04d40be832b0292242447e891f0cc61ac42ac865b09ca19ec4b487fb0b3e1d047509169122533ee2ac80e301ea07cc38f879f0dae1ac42b98f8909ca0ffc2118fd512d3147c6b644698d6215bc234857284c703d44b48e5b04c63a7a675c03d014609f4790490781ea225c8c78907169a33ac6888eef1dda102c7ea4ceb849e3464672826319e52d367238f011d02098c774490781ea047447b8d3d19ee33a41318d2891ef3f5412688f708163c9a1bdcc2d01c603d47c4855903e61c7c38e86d70f3e44540b786b10ae62d342b781e3024201c425284f300c215641bd838b070e0d641678907057e097c4158ce38caa3162483c38707160d5c1a8811106b201c4249865b0a0e059441887df0072080c48384c508aa0f3c05288ef157b00f4692490789ca0ffc1e48fd50a3e23bc690437b8d6215cc5a6856f0242141403884f300c2025c32d8ce306ae0d441bd8507120e33ac55e837105960b1c3ef8039040633ec01e88f71faa028c2058bd499f7349467cc047023a3c4c0514ceb82ca026a671c6b10ae615bc249865b0d420e442388b3d07fe108c7ea8d4c969b1a2c34486931fe202645cc816f042a0e4259bc4990a6e43f22ebc40b1c5912f610285c10485038e0718c2c85ff151c08a82758a4e0682071c2751f1206a40d6881901c60ffc2b486b10cb613cc2b7849303ca0bfc25e83511d420db41b58391059a048c413459b812e0ffc5c0859b0b3e16942eb8f6904a23c5a2ebc40b1f89166e03083db0c0600dc5dd829e859b0ffc238849300c22cdc166839b20523fe41ed90f90b3e166c30585d6966f124c3058d02897b1ac40718f89035206b413a856f223212f41bc817d0a0a2cdc67c4907a06e241a59bc1ad1c32102c75144bd8d6215bc0d491190cb615a407183ff01ea3e240d6881904ea124c17f80610ab21a841c8847102de12f40e481f10e3e43bc59b42cd80c20ffc5a682cd0816167c67583db006e387a5a6ce9b169a093c8c18e8e966f11c40f2849307fe056417c837701b2131225ec3ff166e0e6c8cf8e4085ff0dec10d427581c60ffc2b481ad03523e24358827507160e1c1a88c2d0ade124c88c868305fe0b340be85051d450bfe08891b3098909d6358856f185a1ac432d856901c60ffc7c481a9035a20642498383071a0d4488c81a90d62196c2b480e307fe3e240d6881909260e0c1c6806109e60d5c34f81b90ab2139413a84bd07820bfc67d8cfd152e16a467185831ff133f61ab869f1032339c2c385a92302080c8148cfd1d36093c7474cfb8ab23e240d481ad0ad2038c32d86b107fe20642498383071a0d5c13a84bd0b46139417f816f19f63ab443f8e9099f706b407a855919f61c7c0f8916b1a03072c71c4cfb8ab213943cf8ceda1c6148217fc0f507c60b342d1816f166e07240f8871f21de1e7c675840b19f6056429082ff170d33ae67f8e9d04a23a22671c1150242338a673c35100720cac41a44bd80c206e41ff83db006e00c401a839b1b760cc45a685ef059909d627980610d62196c2b480e307fe3e240d481ad1032124c1c1838d06a20d5c0dc83bd079e12f413a8331065617bc04d8039059a339c74f8eaf049e40a41048e9299cf0ffc2f78d00859b3ac42058d0084eb0ffc2ac8033005a0454090812519c6124c8148ff90c9615442e385cb04ea0b32671c0f51e922cda5a6ccfd1d0e094474d4b3799c638f42058e3a87070e0c10d48199fb61c2a10dc6a108e22cf2071cfdf0d3e1ac461681ad01ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1964318869d0d2a195c2f481c5071a42fc15f9258838b1964318862d0cae290c1638fa0809718b434a8633009613a40e28b1118d6322c0b88ff716fa15cc65a8f25039243bc38f8aef0352247420d85109623012c274862d0c662c3c210842720ee316a48ec6570cb638a409c92091272146c48e41c58cb218b432d863317662f345dc817100ae2acc288404b8cb218b432b863300962ecc5e681710a2210842f7404b809607146758561162205c46358c6308522c3a588cceb0ac218b431985110a1e2d7c85e8b0f165a32d45be80f5021e130c08b845516212d7e210841f19692c3e32c86570bdd071667981c517e22f6c0b88b5f022e3c9437f87070d721e8c62e90bd161e01140d8813e98bb0ffc214851f0ac22faa0e2c62d0c6633d41ff8c5d18d605c45be8f250e0e1e8c28f8561038a32d262eccf50cb2015411581ff044e1e9c6778c5c99eb196402a822b03fe089c34e869b217a1ed41524c5d87fe109c67a817118b6318c62e8561090a147c8918cf7a1a61e6a67ac62d0c661442679c6590c5a18cc5d98bcd174a05c41138055045607fc2888cef8d3a1a6c2108183217a0a92025c6950ab215cc0258cef179a1e9c5d24cef821e33cc1b290bd01062f6c587803b02e203d40d8862116bd012e34a85730ab2196432b804b19de33cc85e85ef18d62cb40b880f5036218845be4cf387fe10a428f8c6b0f3605c486d8f2516f933be32c8657179a10a42f74ceb8cb2196c542821d136932be31686330aaa05ac2874a398d2a28e40774a438d2a2cac165856a923b290c09c891c978b2f146578bc099d3434c3b24caf8aba15846574ce788de0f7a672c473177d308e20b841d191524a632c8657125224f260ac13913612ed607c882508b22ed25ecc6590cae274409c893c97072be420c8ae496cb075478a4b4d8aee428a59ec0ff1df52c6e34a85510add2c2e49c813915152c1e32b865b1c5219644a8821f15f72a3c9038aa694a7146c57d4a4594a6481c5224afb8a3a2a1256ec6590cb6286a565c6570cb627dc1b18a209473153c2b5493394721a542b785730aa23f5a494c6590cb624a428c8932957b18b431983f30a16124c2184a0d8c6a1a745064a398c5a18cc8c24a0d984a20c24b4c4a10a151cce34e8732925f1a5425f85728bcb01342f243298ce60ca248fc94b24b20fdc2f749178cce0d8c842491395961a9a487c1231a5d076616781d89213086443045338a6600e2483d1190a710c6632585df04120c62481c43d08a23e6a47ec26b069923e60108adc86330b1c18c82408183016406048f7843a2d9247ac5ff1e85228e2ff85a8912f381c01c487583be2f6241cc4db147120ae40d8d331a45206e40d824f049a3c2240dcef104a23ca23efc69f037d1e9601b802f005200841aa8b9c8d6707f45dd467789a6110633a84408c571a243504621822e07245064619947a0e7404c460382de30b22d7c4d31845167e616806109e913ce1b182e1066d0a8e250914484c313cc13082a28b3717f42d745818d3a06f2279c1b1054513460d881ab1b3911c604580891d3111a60fe831d1c7d10ee1628276864310ec3ec85f30642186c841443b90421f0430c86a68873150c7e887a50c421a9221bc6530f7d0f961f28b8303622c1a1f2c1af03562c2a1c1c383035e06ac6d843839b4606c473b437b9b1637ec0d68e08859b37e40d68e04854736b40d58d9e84c715246424261835e39ca10dc1b1035e39ea08ec21704322742071c0f503622e8c58d81f2813f21d40774087849e370a012c04100f500061bd80e301ea3e242ac81f30e3e1c74877911508d233ec151821b059a2f2c1f2821b0cb6394c35880f51f12038c616837b0ab207cc38f90ef0e3a44542348cfb0cee009415185730ade124c38d86d71d42446408e82cd010e0364155809f04c2028c01e8001038e33ca130c09717aa098468a840b1e05098613e8f1b08163bda04fc383044d021e1f2821b0cb61ac43508e5301ea3e240718c2d06f615640f9871f21de1c7488a846919f619dc01282a30ae615bc249871b0dae3a8488c811d059a13cc29f859f070e0984043918104c5021e07a8437010e115404f408781ea10dc1c381b921de018432d814306560cc421c83db19ce163c0fa8086887303d401b87df048219745a6859b08e110de05480a311ea23e401e843d1a3d021e04b8c15010e027e052803d1e363452043d101010e027c21c892f122e096421d843707de3bda21cc43d087220e44a0890f1206160435d864f0cc61344315459f86f205f2130c5b1222a03d41c3831304c2098e11387f10b46080c32e833104c6166c2cf824f1a71167e6758d2684c7098c794459b84fa2e1c47d4313848e090c18b820884c3445407a8b4d08e209f415680a911ea0984189843d23d911c673f8e451dce27721f2c21b0cb6394c35886a101ea3e240718c2d06f615640f9871f21de1c7488a8cfb004a0a8c2b786d71d424464166806102fa0de4483431381ea021c73e8eed038e0c4a1c1c3cf09890c4e03683e50ef100060438001007a1de468e84891a3d0b3635885730222196c2b78493098a11540528005059a2d1c0be42cda316449c392411d9d42011c0528455167a011c0518279023a021c30182cd19f233dc6a18d41112e046c1cc86b31a510b3613f82790422025c47b889717aa) (ReplayFast.packedGroup 6 0x26a118c4210a2107161f98510827b03fc07e8c448277196432b85ef18d504de282842a81c712141f6404b826a196434a865b009605dc038852509d208c409b85590ade078c0b28a0d0a0a04ec5878bcd19160f5c22a87a901c62cb209dc6950ae615bc249892f1fae0c1415d81c515f2093460c4137826a012c0bb81650a4a04dc11883090cae196c714821109d204d4025817700e218b434e86950d3618cc506813b1846058c28584931df20e3415082a90216397a09dc525026e08c4184813b0a4a04dc09e85192176265209ec657026e196c714804b086204d40bb8a0d02fe1494118830907fe08442748071139a0c040af8163049a094409e8561175e2ea416a82470b62129a09ec69d0d362f046228c0f027a0df47ac8b9b123e0a9a253c56101fe129c5de80250d6a0fb2184c6590cae0c2428c89d10432253a184c659138e08644a64231826e14942748135009605dc32c86570cb60594118822715a22e945f88be3007e03ec1848e2907fe1064211807b17ca2fac3698561090a434c4e689c70b220fb2184c6950ae6108c58742318a4a13a409a804b02ee01c434a8a0d046215cc2b7849303c63be428286950ade078c03886590cb60c145878c8b17e2018c57b83dc860b1a5434e88bf071908c609a804b02ee195c0bf81370a4a13a432c8231060a27344e389950cc63fea182c1a90a322f6432b864d250a275a180cacd15ca15842118af0846313a432b823111fe14644824231826a196434e865b0386160464080b1061200fc5728ad115ee0f7a09dc137026a012c0bb852509d2195c32d8e29184604ec4ca89cd0cc619644e383e3141a01c40a8869d0d2a058c1f983f71df227241c682370aee0d742dc86cf060104ee2828bc4826f14942748135009605dc0bf869d027204ec3eb85950462070c2c08305026e1ccc64080b1061319641848be315ca0a541158c3903fa093c60143098cb21a7432d869b07be0f5c01b83ff04560c241be890105411cce32c865b044e2b445d28bf117c603ec4bb805d17d62acc2b08be503e61c840c3413782ee16040ed81290d3a070c506865702fe01c432c86310c5a1a5431987fb071a247c4028519160e247428581370e6646c415f92590e9617a44bb8430826f154c09b907c923b141448e491f8c5a18d434e86331df20a341a3907d0aa614e424b850a8ff7084416e862d0d3a1a6c319837d0ff6142c48e8bcf0541247632c88050a322f146118b06900b087410b897e8ff70d74365c1510a821b2a3a5cc03049a2b92182c129141a01c434a85730ade247c085854f0a92083455242318fae165409a804b02ee05fc29281390d2a08c43a583050ade247c2a08f3e860b04e4182474b843a2f62182c21d125108c609a817702c60b745068657027604e40388151100a145c28c9209234a1d2c33386570cb218c4316869d0d2a18cc182830706ba08c411b838d06121fec49f4805827204d40bb817f100a0b7432b81510d2a24e42b7891f0a822d7a402c13502ee058c16e817f141a04ec09c807102a21964318862d0d3a1a54319851b0cc62014182830706ba08c411b838d123e0c2449a891d0ff7089c1fb925912d23be23ebc135009625523d4c6590d2a195c2b9883308e617bc64545958a4a012c32b813502fe04ec09c81770cb21a7434a865b0b2a0e343fd891f0e921f5c50083ff0f51247e34a869d0cae0e340b1815f141a01c432c86310c6a15cc2b781110a9e152412f8ef9221642fc15f891f068e25bc83e898511dd1fee32c869d0cae156428b85190fae282c3d4c1c3043a0c2414a822686132b445d2830917bd165609a8657027213a432c835d0ff6156428c87d71416160410e8181226e277c8ae89ff029a1ea482287c70b2a0bc631382f08ff704d40bf813902ee0df40b18a0d027601c434a87fb0ade141445f8b0f179a2be464e80fb0816243603d912903e522fe34a856f0ae6124c4978933038a0b1c57c8c19049e313a3fdc6570c9a483450347d7921a2442292c135009605dc29287d702ca196c32c89f3043a195c4fb910f0ff61f1443089f48faf196c0b289908a4b1f5c31686570cb618cc29289bb0a160dd62a083748a4b04d402581770a4a1f5c45f89b50c6618b428585410cae196c32c8a8f043a058c16e82f9141a01c40a88b5f0c6618b428585410cae196c17c86310c6a1a7434a838d14fa1b2c56583471eb249645498237183529f632c84a1057e3be412f822717d615845d249b58cc619ec4da87fa93e3196432b85e8936b19343df496f8cb2195c77c82270bd22fc245fc07102a21964318862d0d3a1a5432b865b0c6622fc5458a85136a058c0b2850b13e20b743318805060e0c141188a7d06ba49641c684a112dd1f5e2928135009605dc03881510cb21a7434a86570cb60f8c588816302ca28345dc8a8b150a26d44f8866305ba1f5c1fd8805060a0d741c6896f9df240cc4b747d7950e29f42bb85b9060e1b3e36787d69773196432b8bc517722df45e64bb9978a196432b855d19862df620e85ee96bf0d743654b11826a012c28281768a4b04d402581770d2a15bc2ac86590cae141458885ef00962f3457c8c9d007e03ec205852500f52c4609a804b02ee059450686950ade14142b9849303c6156403883ff125e24cc28f87a10db207145e68af9007e290e07d807a838b)) (q (ReplayFast.packedGroup 6 0x172c2e9864a8193364406482ab0066349412140c9855636443058d79056635ec155803304ee364424d8d87093e36141cc84a11b1a009c1328d89056635ec1578d7d056e360406580c9022a00d400f802d066629b41a1833d1ae614ac860870d0e2209748508d8322f235dc0fb86bb008233345bc8d8e84cb36446b1849504c9256e24b895b1b062d646c7495b999a019c2438dad1df6256c36b8d811a4632c469b8d9092b7125c5638d908fef07543fb895b10bf36b46e1807a8fef075400480050082054c6bb870720e2465c2d887f7131a3612397cd031b011ade2a4907c83f71b541be841d084636046c28d83056e0e5442f8d7b03f61adc08a8dfb10be35ec1be8d810db21c84369872f1ac62dac13c8d75227620540e583331ae6344c0f4485f8572368a379c761232e360c089885f1b09044e1ff85611b5a044c6c68487039a12c422a8e2d2005044e6c78d9107fe15846d684a5093e01d416784210b7e2d646668d831df61b6436d87210f1a0bfc04a811303e10bfe6d684a51b0e2f6424184b08307127c6b182bf1a3200740c18d8e81a302342438dad1aea01bc6b18f051b0203446be810d15ce363a068c06b011a073424385611b5a358c15780d10de6431c66081a90ec20bfc6b94e2d8a4e151a712cd750222358c0378d1d1c3f364470cc2bf229d384e1258d770f4e363a704c0fd00f5381e5218d749c0b34446c04dff8b620fb2675cd8b1b1e043c2498d7500de358c6758d7d1a3a03bc6fdc2bf1b2133ae7fb87a7021e124c0378d6319d6361c04a80ef1aee3644164824b1af137ce77f83e699d722ac6c28d83080612f46ba8101011a12246bf81711ae2072458848ab9be6008c6c78b050f0f008c0c18d7d097a35d408083a31b0e02341cd8d831b1211e45ec84831b16158420684b111561e1c67587789bf326346bc4df393c2363c2df8d909b87104c6c54dbb9df6360a6d6c1031ae936a62008b229b4b093c6bc4da385162daa6cfd03704ed367623384c49b2f04046ba498d8ba236420f0c1e11319364e2e08d909acf00446bd83ef0b6242426b1d1311b21355e66691e319c1353614582d89a870be41204d41856235f46c88111092a42fa69ec1d5196134e61958d7e9a6f10d46bd4d3387320fa2573c2cb19ba127c01880ee801f00340078ae69a531de438d86f1071e0be418a836913d635c41998d73224a2fac08a8d129a4f07240e58d71063a3602692c5c11b1d33be0888d89090a121c6778d8492b7256c8d64d23839a35d252ac7890f0e43bc52a4d1f8842171465383fc9a3b007404a80d31b0e363c04184291b1210844978d849a3301bc08680ee9a2b0ccc689c1a9033d330e0e582b10ef132c604582b52205099615782b31afa09946bd43a1874232c2497cd0d020601b4241808d00de344c6be84bd125e440c0e581cd038e36046c68d730122330a689c10309062de47f78d8b164a24bc3c444bd85560ab41578d7b1af212f46c84bc184a235f211dc2511999027e10281fd06a60a9c3008207069a0a7c11d823d006e00cc03981c303422f046c4811125122e4c04f4bc1894a08140fe829f1b12121403682791aea040c1ab81c3178234461be8d7e978308146bd808b040e07d40198d81068e340c15a819f231a2f046b94d0d880e362a681c1cb1ae933fe899808299fb4adc0414cfb861e35fa67cc41b14f927f623389fc99e714dc8174ceb839233aa677c5051b19044e6ba811303962cac6c04ceb8a0a35c2673c355038533861288d7699af35d40e381cd039635cc6c68d81012201c4661cd9117022caa641cd7503960df46c04c5d82e235fa614cc2922cd308e20c8cdc983b052463c4405880a355c2048f9e880b10042028d66908b09844224c1b89fa140c1044beb81f607a2565c35315952f7e5ef827f04f6365a5efcd9304fa391a0b5c16b1bed2f665ec8e2508b636225ecc45d08ae361a5cdc16d1736319a5e7c6590d8d2f3601183fc978b2fb40258b3a9783443440a4bbd839205625dcc06307bd1fd607987f4975301640a74ba580ba196432d839d19cd1bf632c865b00421bf25cdc04b16912e160258cbe96bf2bd4596c04b15852c466608eff160f00541f34af79e163ce41268d4c95970d340ee8346810f373c0438cde954b3b14687443f8aae10fc0774a879c2e33841278e12950b04bc0cf4a7f821a29f602b8082941b134c93f49f5882e169a2b3c4ad0acd27ce09c8a60936b17f44da437b9b4a0dea4dac3cf1ce126461e48b5a887f1a2407080dd012a024421f497f86a230924b7c651209925a63008fec92ab02842324935a18637ca499cda91cde06bc6ff492fa2022092494c2e31849247e049809105c60d32402c805123e334c13d8cd8923f09f413f8d14923b037c070860c920306b40f548ff8126024445448bf812602441a9834a91530d441a5480599ae344c1408d368ff717f460e47d78bfa169a3d4c14302be05ea3a5c3cf19062e7a399c2a70552486c88546cf806a138435ac53f1f3214e2331c47f08f60eac21988a88b730d4c2dc826b173916e601c819d14fd16561de8447170916461a991e9054916062ff83d52425149615381090175129e2c38221173d0c2632c865b18722acc61e430595f20c1465a4301860226ea182c40919390c061d989b0813718d434e802f012600740478c252166) (q (ReplayFast.packedGroup 6 0x18146c8470d8412090a068c0d11b1d12f60418ca717990da66be8d77057235320c1c369033d03460fd8d8918ba35c46c881831b0a10842df8cdd18e200dc3c38d871eb636346bc80d11b15060e0c18d7d097a31746b881fb1b1235d46d68d8b002312140e484070e1a0044588470d880e1c320c1cd751a3a36440fd8d891aea358c0c187591b0a24bc6c341fb83f636423acc49b057e3462388c19f1ae51c360e48df28dff12142008ab88de7364424d8d87094236346868399011a01b46d68481040a35ec1568d23219d173e2e786c5893e36422e7c6bb1ac63d5a089cd7f0d8a35f415a808b01f60be418a85cf1ae2362465281111ac6120485f81131b211b1615a808b1a4e03ec17c807300ce001c6b182511afe363c6bb8d2903fa1204362870d00f61bcc6c180630dfd1c362408073000e00ec0218d830dff2a2443f8d8709123612362c6d30d8a1d641b4c33306d11bce2088d8a8d8b001c6b186d30db21d6439089eb17d6344c6b946bba3a604446c485d79afe173e17c8315061e35c43fb8d808a2b010470341fb9b1e14540878ccd03f635f424a8da501b2469a28acd8f03f635f424a8d63067a35e41278e1319990cf616485c11ead0bfe1cd8c2283f7363c24a8b031602044415f8b9503f613146bf825d82222d1c30082d883f717046bc8e25199a0ffc2118d83008635fc6ba80fb148607ec1268d768323073480840c982223862007cccd001e03246be80731af235fc07280d5160209346bb82d9052e47ea007c1131ac6003c15f825e8227001c017801d006202546c38d8f091236142df841d223903260398da4801f35d46668d7d001e031c0668481049e35e40648d8104ba0be40898559167207c430680050e3e17442e086d71b0a175c521411385f2333400780cd0902358c5818b010aae044c33a852709b633146b991ad04121bfc38290dd071e06444f5833304ee35ea12ecccd001e355a089cb0316020972064cd75199a093c6bc800f16062c0408980c904bb23146c384891b0a174460d82428193358c0078cc51ae603241998cfb06ed044e0a884811ac6069c58b85d10b9e36142448d8710721442064c0cd237a149c7e987fe801f0b246d240079ac600b40138035000e36140898d73001e12042468489090a36446c68d871b1214dc22588c5034e12e416482bf1af235f46758264801f35d417f8d91067a003c6c6825d02be35c40648115136d0bfe28a82ff1b2114566cb8dfb1af90bfe17f8d7902be35c4064811505960b146c08d7b03aa0bf444e42ff8a2a0b046bd808b01920aec6be8d9702be35c41638d8103aa0bfa28ac03307df34e4120425d804e00b46b180f11b5a03bc2498d88801f00cc12e8d7907de0b1c6a1825d1af20fbc163815f1ae2075c0898d73019204540079125011635ec1a19200801f00cc00743ef84ba35e4019851507de365c6be82bb001f003c2d8824287df360435d80071b0a04540af8d710a2a34fc383919721de09746bc81d7022635cc0978069019200cc8928cb1002235ec1f782c10b6230cc12446bb800e361408a815f1ae2145469f8707232e43bc12e8d7903ae01a406486bb224a32c46b346bb822635cc0988b031602365c6be82bb062616c4007451584ba35e417c815f000e15040898d73026200cc28a824484bb09746c845b39a2235f212ec5b31afa057c6b881d70192045415f825d19820cf60898d73006a00cc045808d1af60cf46c345b382be35c40eb80c9022a365c6ba8d91198200cc0458d7b0876044c6b9815f1ae2045419983431b020bf469f85b306d10cf624d8277033a114a17fc1151981044e0af81810266001c469400f800e36140af8d71022a009c0168d6301e236b40778d890926123c6c6880f1b0d001e0af8d71000e003c6bc8d7f05fa3604089837d1af9044e0898265849e3332007c98d001d044e00783f702be00d400f88ab0106036c81484df0a1d003e01a800f07fa044c35d8d888227057c6b8811302af07246ba4113806a057c0898ccd1b5a35c408a912720461b646c88efb1b06308c6c74113806a003c6c583fd07fe057c6b88115083635d46c181c90ac2449c6c8870703061e343b08d7d02260bfa007c15f1ae2032408a8481093a125c2488d8d1b0e36240eb808d1b5a3302003c15f1ae2032408a80070902127424b84911b1a361c6c481d7011a36b48924007803e0cf40038d89001e49b4666400f801e35f401a833d07fa093c6fc400f800e3624013802d1ac6044470f4007806a0cf41fe85b1019236b40078d8d1b1622ac66686f302ae104c6be87052046099436286d91af201ec00382388de7055c81186d90e1a3692007cdad006a0cf41fe85b109be057c6b880c9022a2c0c58081d7090e4494044800f1ae635e409781f6867b055c81186d90de6333419e8d7904ca35f435d8d890e1b365c77d8d8310fe363a35dc41d1b1d099601982bb04c90cf63798ccd02ae408c36c824f0d7635f4063833c8de7055c383878d07fe107c20d8d751b12360c6c5856105fe1bcc6be81831b211aee6c7841d083236ec6c4415782be35c408a8156867b37ec0af8d710192045401a8027005a358c5818b0101de34640788ccd1aea07240a991252046022400186d91ae601ec097813107fe16ec6c742659b221744121425d804e00b46b180f11b5a03bc24a8d8883ef) (ReplayFast.packedGroup 6 0x205647b8970901f087417847ff8fd21f263e9898e8ed701241da876b01490bc632a87c10d1a1f243a382f10b251fde0e481ea8f530b7c2cb4629903a1d4c8b9862906711e1e04b8bdf1c8a0a047284783806600dc3c987fb07b91d663cb91111c011d5e3588ea0818f147c3cd879f21a61c7c1f380cd018e07aa39bc48d0aba0f9c67b851e8e5f122c2ae85468e2310443dd912914851c16577884b159d197e08c865e8de7122c7b046f1837e01640de46c5824e499235dc54f0ada124428943378bea1d5c19b45d78b4e161452745cf87e219d4269865b0796106c20c89730e061ea44618209007116ce4838a148a63048c0d0451580b24a3221ac0590175102620484351a12093475f443584a2092c68344099d6a34141278eb287df20bc8eb438f9e9e3c741268d6e86d30d6c0de433d861608f48c1861913020e8218dc877068d09ee247846b1909004e0098dcf1b7a09ec6e442b386a20e2a151c6b1113d0a5e202840f1ab9067e1ac8351033d099621e8c950a6108ee151822e847317fc2d642358c76307a119c3ab08663d4a114c25909e507ee0a08c808323042c05c41838ca63e320abc601115901960328a1e81a311bc26b409f8246226203ac3590719004e0098f5504fe3c22009c28104fa3bf2007c10316a5001e084828d2011000e00180071af20abc15b8e051af9001e00180cf00ea034c0688ccd1ac6001c6c082b11a8235f46c485d702ad001e00180cf0025000e0018d7d01a233341278d79000635f40688ccd000e3382001c003001e361403a80db1b22363c2df9004801f027c6b880d1090a12346c48d91001e3632003c1fd00ea03641f740038006001c6bc801399f6027c6b8807501e203640688ccd048e424c6bb82511afa363c08885c51b1235d45d08d84800f000c0688ccd049e16ca001c09f1ae201d407880db01a233340338d8103aa001c6be81111b12000c6bc82fd049a363c0098d768007001c6be80031b02055e0688ccd229635dc0208075013e35c40888d8903aa03c40338f591af632c436b885e800f000c0688ccd04a2093c0038d7703fa35e2044c0d90481001e03a80d901a2333412782411af1000e6c0807501aa0344666800702ae35e40fd808b011a35ec6c382050006360c4608d77011236240888bc08113001c0458d7b040a02346c3807501aa23046bb81911afa034411d400383f6003400182f9013e35c40ea807501e2034466680891afa04446c4840f211201ea044c1fb011235cc00682f9013e35c40ea80d1199a001c6b18d7502a6246438281a9071e060a0fdc2f9013e35c40ea807501e203640688ccd00ce1de4881871b220243bc114819103f635f46c182511b1e35dc88490171b0a16c437f4229813e35c40ea807501e203446668067000e358c6c481111aea35f44ee8bab1ae634545f541fb81a2333403a80d501a6001c5818b01032235f46bf830b062e33840fe83a0832303442eb8ccc82af0be404f8d711b02075403a80f101b603446668067049a093c6bb8d8f1afa04446c4801382ae1de488191250da644bc00280131df601ec11c8d83081216c45ac8d8482af01d40888d89013e35c407880d1199a022c0068d7b02a608a48118d830db23bea04fc165013e01d40688ccd02ae35e435d867104c9055e03a809f1aea055c6c285051b1a07340888d89090e362c2b080d1199a104c8c981fb01e2019c0c8823507ee278c4588232846b280c471823384661de20c8c075013e35d40888d8902ae36142828d8d03f603c40688ccd00ce16c44ad8d87046a06420abc1fb21a601d404f81111b1203c40688ccd0812121441283ed1b22361c2d884351af60acc0ab426583f6434c03a809f0222362406c80d1199a2c0c58086bb0b6243e42808d8519de2e3a0fdcd8b00ea0344666809f03f635e435d86710da604446c480f101aa034c0038b031602104c28a8efb1aee360c8a581fd06360e820fdc79b0da601d404f8d750222362407880d1199a09346c78d771b16104c2b08a431df6147c01d8d8309ca08a42d18d7b15660acc6c2848502af335c3c1409f9afa055c0b28d7d00ea03640688d5680eb01d404f81579af20344132409f813e0b246c8409f813e07ec6c4409f9b1e364c04f8d8500ea358c12186f31ead027e6c885c51ac6127c7ab407581a233346be8d8f013e01d46bc82bb0b8a173a03ac1fb1b1235f404f80751ac60a5c0ab84831b22361c15f809501dd055e19e829702ae35ec159808b01a233346bf81fb1b1236b46be809f00ea1d640338d63220644bc87582f91b220afc077883506fa23fa19ecd7f190635f214bcd7d0d8a027a0abc0d1199a09341b4409f83f6027a08fc4c509921804729409f813e36143ac8d631b121bc46c382971af6024c88590bf1af201c46b880d1199a055c08f82b71c090a5e6c2875901a233346c486f11b0e0cf46bc82b3052e047c66b8d70867b027c6c78d63067a3642378cd89013e358c04a90bf1af236143ac8d91057e03bc0388d71052e327c6bd4297890a03446668dad00ce35fc1be8d810e5e0bf4658912f21d5044e7ac914b054d027e6c280ed05b212040688ccd00ce001c6b182790f0e1a7c14782971af635dc04581f9049a35e46bf837d1aea070c6c080fb0396044c15a86f123a6276c39b809f102a1c423c3cb0316022d1c6bf47598b62)))) (q (q (ReplayFast.packedGroup 6 0x37c473682131ccd02a60fe9018810b109c7fb80a9010a39a47fb81711f05021602a81fd0456041c16491e303fa25942e48055179e01bc0428093230e2492042c1fd020e25942d880e305f20ffc20d80850152033c242812d0122023c18b8df11cce396c72a8e411b3234cc082804504fa06bc5ba876e862f0b240b291e2825b0eec08382c923c607f44b285c905f202a402a8bcf00de21c418b8469025a02644df431790e225942e48b7f11b5041e02a8bcf03fa01bc18b81070486279406f80ed0c3208ac2ce8924862f07f48e5841b00aa08ac2ce860685f307f402a86c1062e0904076822b073a0be218bc39d03fa0154083824301da08ac17cc3c50899038e8a5808520e2041c8a5805503fa08ac1dd82bb065605e40ae90210c15033e73281711ef502a6042841b1fee0ffc0fe80a905f23d648a582412126472c1648edd0b6201a47e08485019e0fb488083171c2a385c0718e1c862f2d9476940e3820a34f2067c707232e038a054c41b0152033c17cc151010a054e1958178820f19cc042841b00aa46241a785d50cfa1804322858909ee0f7a067c1fd04820aac1648fc500223ed2054cff703fa02a412082c91f8102a67fb83ff08363ebc0428e2b1e4a1c1c8cb88251f6e32dc0a8805500de07f454482e7179e08ac0bc859d078a0c5c32584e309ad02167fb808502e63e0a042c085024604545388c9503922a1417c841b07fe07f402a815321de1c7c0548fb31d5e158457789010352379c0838435078a08aa054c11503920be40a98707232e040c09181fd090a37fc8488471125d021603781fd1182325454282f914e2106c7fb83ff00aa1b1c06f90170b6202147d78fb70912288a042c0a9010a02440b98c95150a0be4538841b0206327c7bd40a981be405c2d8808f0122325454282f914e2106c7fb83ff019e288c7d780a904f24502511c3ed0ee6408c5de40a9818a379c7d58eaf08b206b451180a8993f07242428011224a046c7584c9582da05cc72e4a85883607f403791cb02da3f342514a7182e63b42363c87104550d3e1a780550d8d0d3e8c4841b111908ee11d809883ab016c11541d183a2073c0e481d51ce907461a781c703a2390a1a7cd011c650c6e18d834e897b108468f85c5006e12f406c824294c7024c8f7434183ba0d045424a3b9476298c1d88a709907035c07584c898fb196c3504b8f86a20d1a4b1cb8f2025146628d851912c531ee63d8edf0ab633424a5c94b0ce20822044c089010508fe037801f00fa03bc11f82c706960bb2299c06f00a614ca63dc55d19a131de33685e898bb05040dd4c27a04a2ad25cfc1110991287e50f91d5104914d629a911909ed1ea610e87a894b329643228b9e856f061415b8ef30aba36cc39f430d87360c32611c21d0e59307e26984f50cee307c2d74b9582ca05e45ca803309be049425189fa983f0e6c4f04beb89a630b433b8ab9073613d2097c12f216207746134521803a14825efc5e322c92f662c18238979b153c2b74bc1811e0a7a5d5cff71c9d2e86829923496a719d45a94b9582ca05e47278053029d2e3e4f0916096b30e6c33b42b7830a04e415b49f5883a27d2588cb110e3d2d4e2888dcd058e1012559c0630b462aca5a8c15f17512c468778ab48f331e648284b0389b6143a053c0f5014d26ce57191588647191c191485f843a26ca38ac1391d6d0ade38a885e856b0adc15a8f1e9603136c6008b890a192b9e31e8510825f04bc0d24ab98286052c01c4901838e24022dbc6650b6d219e0e388668e23010c388401182060042506c65b14191b3e22386ce8cf3042c33c4a8d86b23a524cbc68b132d02762c7809c943f12248d74a03822220e24f5c4851b5127760868cfc93af03cc7ea48078356201a42cc07310b1274e269859e939f076c83c49cb8c6e18fc30285db093e1a248179145013126e683f81230d263f6c6a38091006a28f40e182bd21ed26de0858ce4935f0d5468b49a586ae3b824cdc2051e79265e3498a8c931f0d5c75d498d8d122d424c0c2e525c1193e327865513890a7620b829c92e3134c82a85390341256e02f905c920303d4480492f848a090c17c82ab22490f0e13e83c2920f123c6ce48ab83ba397a31dc5370e51101631d91c8852f0a5c202840b080e100c6aa4297852e22ac208840d1ab522ae7ca84131aa10a5e14b8f96848f0b1c12348998736437a420c58f0bd11f8e44c89b91082241c4d288ab13961f8c4eb864f165226bc456c4ad1715221e8908f9c8fc722ac4e58841120e269444c89b9165226bc25684d30cb61abc336868120c231dc3f18997139e274c11b892f110e274c30288ad1e96150420e922a9133210445589cb0a322262497c6690d16266c1b19030923318041a2928314d92106827884113ad241e45589cb0a3a226247fc6bd0511238e1ac916c8797052c1e584f8916308f410748ad8ca2420c91a48aba1c6275c23190e30cda275a44fc6b106b231f4151489b830a226a33dcfcf0cf522762c18b9e9133413c4eb48778c022fea14bc2971f591a162f0868490bf04e40d945938ae63fdc0bb42f58b26435c17a484b8bfa111c1df847c9073125426445b78af616da1f7c2d107dd04ae09582ec8e631cc470047198e3218423c3c78717be365217ac2df05e91c369598c7a86470c8c19282c70e1920be1b582e3184d) (ReplayFast.packedGroup 6 0x6be00981ae858f004c163478780262faa3c1c01312b51c9e0098ab88d8f004c45546c58026227a360c0131231173e00985ce8d6b004c3c1468180261b1233ec0130e4d19ee009890a8cd7004c87943a180260e82064c013019119860098a388b73004c2dc45d5802626fa2e9c013181910fe009843e8b97004c91345c980262e722c4c0131df1158e00989ae8a67004c45e451980262a22286c01316d90836009820c828b004c0a241a78026069a277c01312e5138e00984ee8967004c25944e1802629b226cc0130ff5130e009887088fb004c88544718026397a1bcc01318d10d3e0098b2a85a7004c598425f8026097a077c01301dd0a4e0098fd68073004c01c428780261362138c43d12dd09be7e18570847f180493a41ed83da21820f9c601016e0a9a0ecc6cd03b2184a0f6c23f0f9906e61aa856311bd039e2f685a881cb292c1438a5a81ab0b4c5484073832a3172009d04f002501c61ca83b480df1ac41c540658c922b9a014c6b106b20e42009c01308e240ac1958135037221741bf88728027004c032402784962b5200dc2370f1d004e038847d1122009c41680131106224442a902b043a3712009c3590d62351c07280d5003600a432c86a10bfe17f416c8843017a09c41688db9069e1fc444285e30025009e23e806f00e222441ab81a90d62351c013801b10aa40ac0a7865b11ee1a842ff888280e30cac238406f81ca0354039806f05b22b043fe847d00e2039c195889081cf039c0f69033065621520f6c32b1105039e41f88f7109d01c6039806f01ca035416c8ac103da006c0d480b908fa1ac42ac83ff1a8e01c401486590d423a84073837904de10240e881f300e201bc402878701f62ce40f88005052507ce195884283db1a7c07280d505b211f435883910656438c44840c383e6030c0f6447d88fa12f62a08a2488fb40ac09a847d218a1fe47e8879688fb0dfc435447180e201bc0be4469954a06c404343ed890a0f9a1f2c52703190d3e330867a867b07340f5431d84a234c2056c06101590c6e323863d0c8619242ed88931bc10c2e17082df13290be62f383c90d021a5c63a42c78cb21a2c4bd92268583014c04140cf819e24d20fbc1851051033e49981b10356366a044c16502f102162e880cf045e022411e80850b96174c25e82c118d607da160c089019e0c740428178819f17442e985cb010a022411e83fb02ca30cc067863503ee05e2124cdd903623b420fbc0530a66034c0414089810a27741c3808513ba02242e880cf00aa42f47ac829f0b9612f41638241004200cc1038083141a035c08781f71296306c28083770ada05e4015814e83ef1a5434e8390819f08bc51e408981da036c67f40858ba2021425e817302e242f40448021003e01f484081f70c920cac7ac824101d203b426d84fd205e0c6c83e80ce847f1cf414140cf819e2894264421b953a150c55342059dc615847de41f78112007c0108205047e086c8c38f59061607da11fc69f0d321a4c0fb830b1d420bb210dc20501120084840821b0d221a5c0fb830b13ba0e3210dc2050112008400e81710436125c817917d0a1a07dc2aa8cf3047d086e85e8055040a0224010908100fa007c0b881730ba6021425e809903ee0c2c4ee850f03860c2c12080e901320a9c27c85ab04360d2c0d0854908fa130c62f82491c52004c4a88519102909265ea824905820be445088f11bea259a17cc96b1bea23ca160c9750cd6254a124cbd512922514450894684370c2c176420581120084840807d003e007485e817300aa021425e85ab00de1a6c34e86350386081410d82a7068e0694124421b86563d62102c6350d3a1a6c10282c11eb2086c35a853910ea47c210dc497195e2162102c3470d6a4a1c5808549201a11fa044c173097a01bc04180d301b6081401984df011242044b98a3d0679081604281730106043c25e810d01ae036406990bd02e201540378039040e081410d82f90d120cf60fb8317970a2d5217cc29f0ba216ac817831703ee1a747b582f8862f08bc04c42f9837609265aa83e5009623bc5f6421b840a0a7c11e82070ba6174431984db09fa40bc2b6824910de086c83a899a84370ddc067cbb7019e38c47e28fa91f823b946f7821b022e1c12124c1bb005641f2042c4bd00aa015c20d839b010a020c06d8173044a0ff2042c41b00ae0e6c25e805500de02144ee82f90efe27841fe8c7101c203b407582490066081c3c1897120ea0e1a17cc4bd0ba23e3a112cc2d01c70f741ec85fd22c9021602b841b01060e6c20d805715ba01bc06980db12e60ff411e85cb062d0156037805503fa2f3c04280830112034c06c80db202e19cc11284bd0b96038c1cd8973067a0c5a112c1fd00aa0214044808301a62f3c03782f904490c5e847810685f3015404281fd02ca022213ececb1b9e06b474f42258cea14448b086410c92041a0aec4d909f1041e3f6889681532a9c5578c611539021604281fd0152041c07181fd00aa01bc8e5824302ba08ac06f8c0d0449041e0548107239607f44f280850656371c11241078152041a109c4e90e6d054e55c84f8815302a48e581650152472c0a981fd0152090c8e584bd02da05cc5a940a980aa02a2096c4e3025906be25184dd249d04b62708038820f02140fe80e380aa08ac2c18224819f398c7348d991c82)) (q (ReplayFast.packedGroup 6 0x163c51d83b3075d101681b8524847b059425181af047a1012621c3f10a2101c667480709877024c04782a497a742f4041805708fd2f0685e8365021e11fa3d2c26b0f492eae5948c1e8ea7024c5e043c78e821d4c4d040b381660f1a25dc4bb20d505060ca814103790fd62f785e907ea10aa5caca2f0f05291e31b921e828f051c5e94a2f806e48824d0d1691342459a137c1df04dd224621184f4829b06140a647638ec628ba13bc2771dc121464488850875f0ebc523490b97562d6a442c165172a22142b448bd821e1312458c03511790be62c588b0846b08d417c46838d1240bc04c849d232a1a3c0f285730d261a2c15e837d1216190c282863706ee0c9400e8ec70e06107434185c50bd9173e2e7867680ab178c02a46c188aa1b02619c54118f50cfe048833e985f07cc14c8924851f0dac1478c8885670cac1594c1b9fee05cc27d4c0d894a15b25f7c2cb0719298e1ad8a6297d719643448dd109aa311c4c088729107051c441427780b209da0a9c4d302a52f5614985688647191431f8322978f16b421385a8972b0cac5ca45b3928e30fc623839d0b652ef626985af0cee27841e084f4905f0cac4174a8186d60cac8ef48b185ca22c2361c4d30cea0594361495b950202620f9c95b03e522860b288a0905b0cac416439f8656393a186c39f0619158e1e683bb0ac505162c08144976f17fc7a245ab8bc616aa47fc8ff0e892e760ef80ee8b9719c42e54b7f8cea192c2888311013109de292843501b209da315c6b10c552dd653380a112e9163601780310b192dc60d38572851f0a3c03a4b6d94ea2a7421e8aae96cf080c5b3495180b62542415c2d50acf0a4c2b94245848a20aa06ac0d50acd03965b680e4944f1944513438392ea299c050892c859b0e0c16680028f870ecc3e145158a2a15ca340c0390d0204842874b6f894a2f1a5a6c65116992bee52f8a3f087a2942529c4230ae529165228a5315f5149629282a096db2db45b78a8e95ab2b5454a4b6f875a0ec453a4b6d875e0ec45334b319f8e2cc256ac3b314f1186634486910132186456a4b658bde1c0a5a9d117173d20fe41f8a1096870fe418d4725838e0724385877d0e492a1e2398c8317dd0aee15d90f888d311a454344dd985e137401c4b3996722d0c208840d1ad12d0e6ac84131f450f7601a83dc96733e9c7dc840f1ad92cc651f84ad14ad2cae26b809921b2425c947483f955e250451a8aa30ca220fa592cf831eea11746ec4b0193b638fc1c6431d863a45fc690824f1e0d0c76793831d1ddd2b9e03083dc84ff3bac6df827f1e3d2b5623f8c849597095c5c74ac18e3e2a9255cc2cb22792a9607d81f08713310c1c44087954a00040434a8982222dc2542c3cf098129c62fe8c7c94db03b488f47ff8ffe2a42531c68921c126be0a489ae8cfb0b8c36784ee8bab32b433e85d494ab12e49344a4f87564a52459c3ab11651d2e85e82a880271d2c1e784a70446004a51cc093011e0a9a511d0bd1a55283685e8b79055126fe0a48353184a26fc39349c186a626fe174826b205a2b2c29849af86b6070c0588c8117ee38dc27d459b8bfa38442cd44c3898608e24cdc5fd077e270a2bfc5e30afd240e8da851902ad200607988009143160c450452986ae14a21e1c0f307851ad601786b4917f040c45f44d98fae136233fc5e30cfd21866e888608faf16143eb418f8d261a44154818f054d172e34585ca8d83149c481433f867e1b024b9c06914a92006024880092cb074c5a145d78bfa175a35ac0210d691cbe0e6872e92c70404661400f839a003a131c49904c522fe2428b248033023400c45b9917e16e22e4ca7b0b91224e01180b500c2293a2d9c5b3089a03ac63c88928cf71a246d5867a92b736e409188d486d305241b44953850e2fda34cc6970d320a824a8c2951921252e35888328eab180423f8477016a02bc222820d0b7115fe1fb8d3b0b0615fc3aa431b8c6a0c6a4a4d28713fa10ba2f5c67107ee17aa3aac6710ea922ae45582a0848303b412049478b6630fa3fdc65b0ff52516085928e926f1c9c6164935812e235233dc4db0cf524ce6218618828b0f040a2492f86b643823ebc3bf0fad015602a8c3a8fdb00e42e987ec917b137c45e4873878221ca492c6b120812466171896c91df0a1c477490b871615bc169857291ef167408348f385762daa478c0d901da131a439c58307aa21ca41ccb81107123be39384f6918321d404c48bd8cea38d2455d28f0549223e323888f0b5122862c28962913f10f494e405580aa10ba430cc3f10c2311a44bc359126d224e89a84990b6522468398242910b05e40be805324d916ce26a85b2910701740e14875842a310a439c65b050e1752438c2a103aa0a92437c9d307b62d6a435c58907190ace1b582b290c30ee4393485d85ce380a42cc32b0d891c5e11e89c089bb137433d462986c63b542a181850c5106d638b81b3985a2d6c09a81b3000206d242ac35b109f02dc0df484386c63f44890905b0a823e740c09134907f06144d940758d6201d2416c6b107211b1642386c51449205632890a2900b196c82047fb89a619ea3fcc0d916dd1fc63f887f908b2115c6e947f99ede11746ea47f19bae3df422d8f7083e741f446a415d86b607ca009c01302b91e3e0098a62825b004c09641078026041a0a9c01302a5) (q (ReplayFast.packedGroup 6 0xbec0fd86930bfe08fc1c685a308ee097411742838e4a1cd212ec68905961f6a11fd08b0f4e08fc04c41fb8bfe168c34480eb03f600d451e845308ee1e9c11fd1570d4507ee2ff85a31ce221040fd823f0c7e190484583a901320f8c8ab8ca2847f168c23b83a302c6471c31b8641089d07ee2d186930bfe06e6152847f1456051e3d386a2823f051c4238c8106b6213c09188410372168c8da87a71ea6123c2ff8659023e0cc42f392750d5e07ec1c4411f816e051c4238c8106b6213c09188411096088c11081b90b463d4c8da87a7091e166432c85ff023e132c52a84bb0c0a231411f82d50b12076c0be86a304b908fe1d18c8106b6213c44086c7070e05bc289411f9ea60d6c4278c81024646d424785ed03f6220411f811f24a20d1426e423f8d1649bc83f41fb85ae16245cf811f03ba1ac447187ec828f06e44238659016e0d6c2ff815d1902213c09181470ba616b41e283bf132e00e4492823f04d6082c2f6867b20fa2a1c937847a8373211c0fd41a7887a0c820abc653252102f605e84a513aa042632a8b8a817b275405e893f0506283c16e8655052a23a4084868d0d7e1d1c3e38ab113e6433454981352462004c55641098ad229dc4ea86550f821b345488aa8817b163c14a80bd05aa01d45548371146609a44408a7706ae0d2c0cc8aa112f22ac205ec58f06e228cc14a83570c0a042406b80eb032602f4554884f14ee131c256815682132ac408488e917aa069c3248109155206e421985d6834f04242c7837114660a541ab88e9068e0d24296826b032a2a840598a77087a069c35881b88167180425980b31205069e2c78371146614b4550829506ae0d240c0810911d210f413281b90a8215aa084c58f06e228cc52e810901d6064c05e8aa9190612bc3048157852a0dc4519858f032622a4141877f017a2aa487d8649141e3d2c7c982fd1cd6078c6108fbf0a862a82084cab102ae0a540dc81a7021232020dcc58f06e228cc14a88e915523184550852d033219242948c210aa603ba0d3ca5d14ee12ac1b88a330d160a541ab86b121c22ab44d783af0e61055e2c7837114660a541418a0f11d210cc0dc8ab1154210f453b8157094a069c55486ed8cce150c81c458f86ba163a2ebc37114660a5447488df154225e453b84b302ad163e1418a0f0cce275432a908486e3275432a8283122e283a19cc66706c64ba217ac2d1109a085c47f4295931231a432a89d48453199c1144283905e28cc14a89d505be19541ac828311a20d7439c818115c60ce2141c9d5105e28cc16782f505aa26241418ab085eb0bd41c0832b10a10bd614a88e306e20cac1ac839106e6275417a8aa9059e163c2eb8a77095a338a2ebc8e90966203c55683c50bfa49a483582d88b1f2aa452e85ed095e31b46358f8316a625a426042f590b20a564178a3313aa0b7c530813513020a546188bbc852b2754556882f184628ca144c21714e5042655881350d6202dc3008109155a29544978a630bda265c2eb410993aa15e410e89d50d6204248ee8a0f0f9a0b7494c41098b1e17a417a8a3317f6263c5f840bd854601d44ea86b106b21bc40df81bd021205cc376828914660a541a580bd057222ba376c07505460d640de8173026a06fc08480970de20b3c3588295131202f43768aad043e23fc17b46ed88da1bb4519870b114a0cd43a8429580ea0a8c1ac81bd02e606fc35880b7052a0a64384892f14c602644248a248e132ab42f488ab043a2fc4492428993aa0d640de813522d21d1435e8075037e042437882cf0d621c2414490e1016e0a64556880522ea1ea2144c097131202f414486ed11ae2ab2657c0fb15a5243607d890c995b19642d686910c950b262e082c9202d329e488813913ed329629b8d34993f03d40f449658a5625925a1c1ad1bb1128606484a10ae12ae691a8a7692af233c4a7411d90e6047410e894e90e704744c347ed8046186434986890d1e1a2c3518ab922622e0404c91770fb5186634590bd0106036c08790950c3100c60188b4309b91ab632c87ec8607199c18186ad20b50cde1b183368dd30b4414146738ce61964345887305c62d82114c22906c6255a141c21705061ba44c94c9599a6335466c4c91844616e2420c223044200e2095c20102550ede20086e10ed244041ca86ff076e16c44204c7d80c601747704c7b89a60f041ea82c6960f1ac437645dd8caa1772281c4ff0a0e080a27ec50309fa080a43dc48308ae204a045c08b10f5123686d90d3091a2c1c71143dd803e0f72139c4a104e52db6797848d1e6d22ae2f4870281532db405444d998ea0a1c27a42f984d60be20fdc7d703f613622dec5ff1dc1090e2ff9091048616f406c88aa8f271e4c63a44d99a7600e411184d8934b17fc0108223016a269263cc3d524e131d62ff8587044216b2143c6450b020a1a202c2030809217633a885c910b1b14442490ba20e242a608c57b1b41053609c8c11029931c61e7859a96df0eac5b74c699b4e205a083c5a70b52018c08343d3877e0f4c2774c5f9522184c45d82cf0c0230ea62ec6051ed9242e060817e910b221448585689477250409c8a9493032a4c09c893e919f25d409c88fa84671cc411988ce8f0f134c4c08786944f06144e243b38d2e1a7c1c8437386b20dcc1c541918aee289a0a3c359028d016e02d8190875f) (ReplayFast.packedGroup 6 0x3d4760411b93ae03cc5a040f7804a096c02c401180b200941b8801108d610d2008c02502b6004469584291e7100466df801102463a340ad83ff13ae1b4c86d812108a500460128059091e056c0088e7907fe36fc4eb86d5222a0dc477584c708aa1fd407b827904fe3c8c8ec847c80b33cd479c813702da34ac798802502b60ffc20e8f2f02363cc40ad8025083a3cbc24480ff1e5a0dc409b816d1a56010c033808d07fe023c02c81a9036e3b0474680fb14861c440e386d31e6e1de424981e302930aac077405980b200448e281379e6203fc796802502b60ffc09b841d08523cbc6958043104a465c36d8a431d8104de79a813700a6017c57b41379c9a3cc407f8f2d004a056c1ff8137083e3cbc412876f0ee644548118ab51d1a05240d481b71d8236fc02480f5192d05260ad83ff004a107c79788250ee6408c55a8e8d01fe3cb4760814908aa116c5cb8dbe8293056c1ff88250ee61e8450f852721c614c429181df043104de7268f3102b60ffc0088d2b026e061c36990db156a05220c3cd2b13ae250c57b82fb1b7d04de07f8f2d0086056c1ff81a9100236fc0db8ec11d1a2bfc521411b889e36fa07fc15b004a108c79c40259e663cd423c811b1e5a3ccc0ad83ff1d82040c012841b02da3cbc726848501fb072407e871b22d503f686990db07ce005489340259e663b0408180ff1e6e046c7968f3502b60ffc6958137004a36fc4eb815902fa1b6c0f1878d04663cc424183a8804b040c1b8808f086a11542378f31011a120c25887890dae009477582fb1e763c8c1a780fd1e5504de6958f331d8203fc79b811b1e5a3cd40ad83ff035205646df81b71d1a071c577871f21de04dc2294159820600f44eb86d50db2445439080a51ec6240422a8290826f06a469580ff1e6e3cd479981b71d1a071c57787210a0a061c79740ff82363cb479a8f3302b604dc0d480ff1c9a05b46958ec10f761c840c381d681ff3ccc79a811b1e5a056c0ac80ff1a5505660a8854102363cb40ac815a826f04dc76040ff87fe03fc0ebcf2f08323ce207fc0ff03ae409c24691c2826f046c796815b026e15040be81598836144a09bc1cd1e66040c2438f350ab6046c796815b07fe0dc40b68d2b026e12c422a8bbf1b7e00f417e4137839a1e2c3908aa482373cd4799815b07fe04dc79b855b090e3b0408d8e4d02da34ac59e87110db606a43c682c11025046e0e68103090e156c15785470a4e0564746811b156a2b6438381a90f1a0b04258415982460e2416081a1096207743c489731e5643bc1b38158871306a40db83891b7d0abe08187b30ec21e2c39184b108f61fda09bcec10756056c1578e4d02da04da157cf331e6a1584081815b07fe12ec16084b31d1a048c0ef8d2f055e0682259cf3302b612cc69583031e5e108479c44bb83923ccc79a81a915de1c7488a8b091b7e06dc5888e8c8967054423fc07702f911ee0d482c08607309c4f542c186e2115422e84351b7d056e0088ccf1e6a38a409a8011199e3cd4530837f05b6230c3a441499dae3a32038c6051e750046008817d00e20dc4160401182da34ac79a81491e66104c0088f2f09ca141479b855b0a3e1e7c760871f039a2a92008cf3502923ccc0ad84d31e6a0524799840707c601c472685130a22150433a8ec10ac200444d189e306ce0b74181415b88f23cd40a48f33080e139428f816d0f42061c695407189a62fdc0a48f3902b63cbc59483ff1e6a3ccc2728371086a36fc0388f2d084e34ac0c387a10a3e11e62b08ec088a72ad4726407193d6012422e807082b72ca41ff8f3309ca0dc421084191a563cb4623893b00862cf480184350daa3cc43f8876702b50a7623c860f220d05260a48b5a84b70dc414e414982920dc412d829d891e131a12dc25b07fe05241b8829d1e5e3cd42728f3108a63cdc24984c688a70e6439b8ec084b713040a4c37102923cbc24890e516b5056e1cb83b482932d6c79a847308ce36fc798814902da114a0a4c4671e6212242398dc11b7e01b422a8f391d8239340e480f506e2050c0a4817d116e2de47758f23008e03dc14086e10dba056c8778963055a2ad4795825b1e3d11de55a8e8c88a734ac205844f873212248cd89d688773b345ca425d84ba1d921d7c45d0ed50ea622c84b0871311744448b0886e32e0479d43478e3e07c217ec5611f9103f603381cb12c603f2165c4831e610abe798852709061d8c85042958a0a3932148ce8d166e3cc212ed0d313d5096e8078e8c847f10442058f2d1e720bfc7974233835206b474681231e9908662ae8f3683f7231474640fd8e3603f42b081f083db2d5c5aa86a0838315e405b8663094a08ca0dcc2d1043207b20a3c1c104ae2f9a082c63f185617fc08287d71146169c1e28147217a1c0a0a3c693028e020c53f80d904b60a920a3c689028e114c24d86a2828f026443a918302a9041634585ff0372041411085a3052210ec0a3847e820b1a2c0dc9201023e3f6c5c686930d12190c31f86370c8217fc65683c5077e283440c81050552085492a86a2820b1a2c900873b00d6024c344845501a202bc239828d01321dc43ba875b0906041415786a319ba0d3c3b6877b07321bcc0e9875c837318fc61586930d12047c2ff81b9054e32a431780d116f2026410a835d0dde2c820dcc6930bfe168c0dc80af023e))))) (q (q (q (ReplayFast.packedGroup 6 0x14140bd409f801e01146df846f1e5a11ac79984551e6a0044707809f001a3cba04fc3a31e72108466e8f3a801f003c01184ec801f003c79680451b7e0dc405d81a91d8200447078f3500163a3408c8acf0df2071c3828f33013e078c079400f808a03446df400d84ba1792005c00b1e6e00340d4813e801b01146df800b1e6e3b0429b849921fe3cb408a8f331e6a003422a863b081a004470784e9009a0e4c1d183b51e5e1da43c488be801b01146df8f35022a3ccc0058f371d82158429b849921fe3cb420680111c1e13a469a90ed0726031c797400b822a3ccc0228dbf1e6a10cc0088e0f0ab6061c76081cd0246040c0f5871f21de219472681db00163cb4237811b0899002e081855b039a07ac38f86f90e36025421980111c1e0dc4567800b001a046c0a4800e830f01146df81151e6603fc79a855b090e004470781a9172e11542378f2d09d210340c384b11fca1e220c3c1151e66040c7604115808a36fc1b8848f08d604540d4866e822b01146df81151e6e11ac2478f351d821134091c55d0022383c1c9839d07463cb479784e90806031a08ac53704f5011679a80111c1e025c0228ec101ea06c409180a51e6e045474685371fe23cb427481871c9a18842ac88c4830f14dc0c386f6822b3b040918f370022383c0d880a51e6a04640e380f303c6027c37c8acf022a3cb438e8ff121ba0f9204fc71f013d04c61d18497205204c46978b03034104c61d18497205204c4679850e827f14dc69780350e51048e07f80111c1e011479a837101ea07340d8855d163a02940f5845502461c7c796910110c63cbc20f84970989046e798849b1e7503fe008817e81ef0044707803f091e12447988f671e5d029609f80f7027e34ac11980111c1e029408c8e8d1e66011408d845508b23cc41ce8ca51e6e03fc760413f846604fc1b888b71e7104fe79c813f04660dc45bb413f84fe34ac07b8808814b08cc0088e0f008a096c1ce81cf014a34ac08d89d71012115436a82790d7204fc272829104fe018c11683d90b4610c2148c0111c1e0114119825b039e0294695811b08aa4a1a13fc279012e0dc43fe900904fd0296119837119f2029207cc39d1a8a400a052cf3304663cd412d81cf0022383c02280a508aa03e409f86fb0f463b0c79b855b0a3d03e612d8233073a029422a805709ca0f642138f38814b3ccc7978f3501f200447078045014a1b9c3c688bf1d81096e79a82331e660044707804506e23cc422c825b1a560a441ff8a7c852308cc0088e0f008a3ccc79a8f3108b2096c6958371176a33e4797425b8826046a119cf331e5a08cc2068f3484673ccc79680111c1e3cd400acb090dc21be407c84e9159e00541d742198a0a05e2068c011185a0dc4008821900ba11bc1ce83df012a2efc82f823301a217fc00884b51082174c5e3817e846711bc76140ff8022383c0d8855f01fd08666168c5083f7101c79a41cf87fe0e741b881cf03f6241c79941fb894a0ffc00880f7185a015c1ec41cf87fe0dc42338a7d01ed061e67389ce82b73934093c1c90022383c0d88f2521de1c7c64f41158022383c0d581191e6a04545678d2b02463cb204fc1c706e219ac79d82bf013e3c8a091c39d00ae109470641158022383c0e38aef1e6603cc07d87bb0cbe3cdc79685051fe23cbc293840b10cd03ce0088178813f04040f4405990c6187c56740498022383c0f181df1c9a3b0474681ab0fed009659e91bf10f5004608a801116b600947268121022a3cb479a816d1a56104404f4011804a393408a8f2d1e6a00442ac86d90f4205b46958411039d009602c8f2f004a2ff45ff80f3006a049409381231d1a056c02481fb1e66086457f81868433124420e85ba83f7012469580f302463a3408a8f2d15fe2cf2024c0f303f601647978371002204540128123009236fc6498435205e0a720fdc0f3024e049401a80591e5e2ff45ff8ff30b9a3cea0adc127024a00d402c8f2f022a3cb479a8bfd17fe0ffc206815a81e7054408a802508fe34ac0298810813f00944eb8ba91b7d01c60218a4280b3016408a8b5a80b3009402c8dbf00e22d44726407182a207ec1b8802500b236fc977860107c60454796801117fa2ffc28985490aa20d5c04f8ffd1d1a0c0c799405987c60094008855900b2393428985490aa214c476082191d19016608a8f2d02da01646958f3101e612245d385b100e107ee1198f31091207ea119c371004a10d46df83e30022156402c8e4d03f62db47608219121e3a3210ccb111201016679a81151e5a100c012816d1a56275c36990d310c63cdc37b805883f73cd408a8f2d080600442ac8b230ee61e840e7d0e30a4504560e78f33022a3cbc79a8ff71a56102c0e78f331fee34ac01289b71b7e01844eb86d30db2436c3d081fb09ca053c090812308ee39320fdcf35198e00420e7c4a50ad2004208acf3b05fe3ce2024c1211c9a048c74681cf022a00442ac912721de1c7c024415b9e663ce424885ba82b33fdc695413788aa11bc16584b081ff03cc4eb81590db23cdc390833c81ef3ccc69584131e69016674680110ab210444eb86d90e4201264808ec0804b1b14008c15b07fe009407f8f2d00b200440d480f708aa11ac6df8049023634ac20f816d1e5e393409b80a50dc21b74877848d156a07ec79b4137804a03dc02c846b1b7e) (ReplayFast.packedGroup 6 0x40e7ac9093054104065ba80a1182903fe09c815681f72cd42d440f99d522d0c76840f7994e2662079c5850b59034632a889e81970dbc8a440c98cb24a02063d23511b216da062c20d171d02e634e8635205902960258bec813f0d4c1548699016a09ac01c408d84d202ca03dc6010381011641d861b008901c61a8826906da0d2a036c925005501a6195888480cf0d74895405d86b602dc0a3815c809b413c026405984461ab2026d0e31515012610b872c808b09641708336807f1f6447340259eda35bc1288f1c802330cc1028cd0801f438c05e400b80163b02006c3431491002e006800f1b7e00fc00580671445002e022800d1e66157c081800b1e62122c0e6808d0022383c0249103231a2b4c88681a903563a34034800d004a3cb4799810300163cc4022848b039a02340088e0f073601348a68e4c809b0dc4006800f1b7e0094796805d017209e4047812924962e2401c85b906660d0c0fa913b1e3d0126006800f1b7e0094796805d007e023c022854100220dc45fe8bff05560124726804d00d2016479d4069801a3ccc79781fb00163cc41cc9101001a0fb4799405987362aec17f849f0ce2171c07785010c9605ac0b3822509c20804176404d801a0114799855f020607341a340498022383c08b8045001a3ccc2af8103039a07c438f90ef1c45009601f800d001e36fc0228f330abe002c7988025144500fe022800d1e66157c081800b1e62122c0088e0f07fe00fc796804d072e115c25887890ed2176479a403f83ae0ffc006800f1b7e0114799855f020607340058f3106e20e6401f8f2d1e6a0fb43b991010e421e240528aee807f002c7988399008a0034799855f0206122c22b84b10f1244041f6401988b6346a006cf35007e3cb40058f310022383c02280191d1a023424581cd001a01c469580f30092149c92589cf1e720d548af81c2809300fc79680451e6a004470784e90aba01243cd805907fe147a02ccf3500921e6c0088e0f00163cc4022803f1e5a122c274855d072e0dc4397851f0f62100c8e88f2f088612440c4404980163cc402287af0e5d006608c81ab0a562b3c6968806801b03fc0058f31007e3cb41cb80450022383c00683ff083e3cbc1098f34801b003472680111c1e006408c8e8d03b601b200cc00d1c9a012479187b51dd6032c062803f1e5a01140e6800b1e620044707837100b23c7c15a81f91e563cec00c870114061c84048808f0ab213440f54059801a39340248f2301263cec0058f31008a122c0088e0f0192280c0ed85591d1a06ac4b2404986e20ac41568f2b1e3e3cec0498700801b00fc79680111c1e011479280491a56049c6df90bd0022383c08b800b1e62122c1ff841f001a3cba024d0230db243bc38f80c50022383c01f8f2d009a01140e6837100ee01ec2b283ff092213242ac81f0807f01140e680111c1e012402c8e4d1e4a43bc38f803f018a07a201fc04500b239340088e0f022e00fc1ff800b1e62122c0e6808d19823d0407d8f2314fe34aa02cc0491fee34ac02c8e8d0122076c0348f3480db02441b882ab01de125479d406981f6019c0058f31008a122c0e6808d06e2157407b8149195d016669580fb0022383c024800b1e6201140e6852b100e068c579403f9e6a012402281cd0022383c2ae8159007e290c89490f08093004470781a9036226dc6df40459e6e002c798804509123cbc28280f2808b3cdc0248059008a3cca02ccf3b1e6a012411f8d2b00b23fdc79640599e763cd4024823f1a563cdc2018f2f013e36fc282815a80933cec02c8f2b03963cd479b800b1e6202340088e0f06e201a4695803f01f6290c06386d905620ad43908f230f1e034402481df1b7e1584746828d1e6606ac32f89771e5901a679d80591e563cdc0088371020201a407c82b5022a1e3a034cf3700da3cbc034829482033cdc008810301ea04047998dbf1e46023c064811583c605e207cc0591e56072c79a800b1e6202340088e0f06e2440c3bc87690e3603446df805101f206a405d845503e215642b080831e66229c2128f2f0bca3cb207cc1cb00163cc404687790e3603446df8aef1e66457c79c40d18396004470781b103d1031e03390b7148502960d48137177d027e1ff90bc80e3019c20880fb216e01c202cc01102fe00447078f3500b23cb42748f3700163cc41b88f3b162a0d3c6df809108b6321c08c8e8c80b3027c0ac8f3500b208fc79d405981f60044707803f1e6e07941b8809f092611c478f8a430daa445402c8dbf0362028c1e182791e460af45b5405986e2016204fcf3706e2003c6df8059811e0d3c79d40459e6a004420382191e5d003e0088e0f03620292006ce230e0e465c591400b802201146df80ff00a200340058f2d08de106c07c400b80b206a400683a3092e002c746800f1e6e074c0088e0f023201146df8f35159e1bd40d1818d0a4e112c2358f330e0a3b0202cc0451b7e03fc028800f1e6e002c7468f350022383c1b880bb08d611bc7998f2d081a156c274851f0022383c08c879d0d722b3c0d58ec0801b01146df80ff00a23cd40088e0f06e23cbc02c80bb08aa11ac2378f33001a3cb202cc00f1e6e3cd479780111c1e002c7468119008a36fc0d4805901a23cb2007c0111c1e01146df8f35001e1154235846f1e663cb404f8d2b167a1b543b385e51e5e)) (q (ReplayFast.packedGroup 6 0x41540264119942e28fc528892314be061413240e1823204fa06fc6670e3101be513899c806b4664154401196b60d5c0168b290792004401a90e3209e01bc06f8a250d6215442a7886a81bf415426980e1005a0f24871904f038e3d1c1d581330c06037a099cb2920aa134c1e5803501c200b41e4801121c6413c0e38f470266095c0a989ab107d04ce1ab85250d2e0e2a06fc4a3017a2d340a9406f83d201bc06f40e180220ee426983cb06ae29ec2e4826b11dd00d600883b90792134c1e58357006a2f242e44035806a0f2426983cb0cb62bac82a80e102be050c09985350a26106c0bb40e18ce219b432e9055038e0d5c016801101c208441e483ab034a3d1c5c380bd02d605542a881e682d719c433680bd07920eac016835702aa0de4358816982f60e320aac19102a7282c5538a9d067228c2070c4d314f620c4251825281bf3d1c3a988bb02b6237204cc03909c223f2008d055165200b400881e10132037c536815281bf004404c8c2d21c60f24016835702aa00bc06f80e1184a182c323904f1c7e496405e889511c2075c4364155828607841dc83c909a60f2c82a8035165200b41ab872709c209ac4e087fb0a4a1a5c0aa860302da24541b683b302d20b5c2f48b930cd643a20b4c589076505568b08247041d02661dc83c909a60f2c82a8035005a196c04c86710946080c0af8861007220c40b58c2c813330b40aa8099084600440f083c909a60f2c82a802d02d205ac53685690aad05ae4e0822a82d3050c04c83b9079200d4269865b1ba231dc3c14155813200441e48a9b0bd102666168099002207841dc83c909a60f2c82a803516520d5c32d8143087618f41158ecd03fe05540408b9702da144c2768169057a0ecc1524169805a0ddc0778b93137d05561e484d30022050c32d8035087618f404c8b29086225240be83c909a60f2c11581ff028600440f08035165200b432d850312e241d451288f0813330b41e484d3230600441e5817302de10c46d78513162e0b4c62e8d6f049e3d3a008c099083610641e48b2909a60f2c44c83b9006a00b432d8daf02aa13f42b48c2d026a00440e7837f027d055626983cb0e4e00e40af817682a7425463f8bbf08e20a7a04cc3f307ee2b1c20d8419005a009201acb29005a0d5c269868b0d221a2446584f716b6167c1dc84d7013229b484b9055126e054c21a852505521ccc7ac803482a71a2426b80990d1605ac0fe8c7f006b085420d81e0805b00b40a2803509a619dc2d7849d02aa307c1fc81530d1e1a243418a3d232a13d486c886f08e615ca0a9c67707f219d4269865b04063b348e783a102a505562d78677093a41540b2802d028a00d433a84d30cb62ca425183f116ce1a3c3448683147a13dc8ca851521b100b65ad84d302ca00b4251865b0cea00d40a281550656173a016c02d0cee05940a288f91f2214841cd87270072015c0bb402d82ca134c594860116b613dc1e8802c82ab00bc047858d031e192a016c3571472051401a867509a614446fb839b093a27841ed802d0d1e1a243418a3d05420b0c8ca81e516e100b6269865b005a17520a2c035028a3a5c4c888a0828b264431f8581020a1a24347868b0bfe00d41ab84d30cb630b427a84d70132307c0838b7f06220c3c1fd8df70d0646540f28c3b21b21454271814504ce0884532410782aa423c04140e38c0a3f0201acb5b00d2274c17282e7006a2d6401c403581ba3744361402d806a007c01680330cea1c9c0c38107206a0f740b481af02e6038c34041af89be0b9c0198bdd044905a600f802d006608140828a96820f137c0b482e7003e00b401986750a1e071446984170832084c0d7885d064e473c5d685a50b3a041c4c68fff232906be0b4802d0066007c0d782e713ca1c3a109c32b0425061e195822c81c705a433a88d309be0b9c01a801f07ba22c456e80e3030e17ea116c2110425089606489fa84270b9c0b4885d006a007c019802d0e4e19d44698681093a21fc4fd83f701c5081632c83d311ed08063468a610e8e0b7c17b821712b907ee3d2802a83130f341dd84ef0cb20fdc2f18583031213720fccb4916961a820eac1fd03a907d61068348804b0e3c8e98024830f061c3418bca83e3087438641eba3b2032a0f4ca7b1069075e11b86690aee1edc8ee41d38f0a25520e7d0e3140e08d4500880f027d072e16e8a192199041e2d3865911b619d4083830d0071071e26a874f0b65053615b814c8383150c2be40c586c61b92045c97f018901ae035808a83470f2426c414186aa05020aec63902b9068632d8e52824b049473c41898b161c5a009c9b50025061e1d1849722fa170a0bdc385105505ae3448b2a82cf05cc84e415d8c620c8a02ac0550b5503ee19886c480631a2c2c186590bfe34ec07d85cb09ba0b8c018415b859e23220acc6890fda353a082c68f02090526871904f14b5051e2bd8ef4827f438c2734045808a0d443458147027e2734357894d05a21f8c30987e70f8a10dc484804d138e08d453885e1134626b426084ab196614ba022c147027e27344a687e3023606e44e38685132a0c2c0224147939204fc4e687e3129a41844ca89a90fa61fa440b413f9b6e253209bc96f1716115c40a41278caa2032091c32b0111046e871904f145904661bf8a06822f0d4c48c41158c222e2c3f4861b0f91) (q (ReplayFast.packedGroup 6 0x195c5be40b995f232fc1fb80618d3a1a5434d80cb0172044c030804b03d9013e005809b13e206da021c04315ca013c56841b795f2063e62780f984a22fc2005c0f9031e026c32c869d0d2a1a6c005841d15f2313c0db81ed0d66093c60c41b7831e002c20e8b848017063c0db800b085d040e43882268017063c32c86570c6617a400581510945002e32c800b0136040c359816f16c6093c5b441038cb2002c113809b0d3a1a5434d81e116662d140f2838d049e040c59f41e581362d1418a824f167d07860058659044e0cac04d869d0d2a1a6c1c681030096304c1278c48836f063c1ff800b0cb2195c5748ae515f20e542f48af50b6206dc562816f165906de32c91cf044e026c34e865b0d36012c1f58ac30ee62eec73c9023006a2ad40db8ac8831f2c3c0658af9017232fa089c6590cb6105c50d40f980c6026c32c869d0cb61a6c1138a2f175a0f7c23980348017026c61a8adf18d603e4127800a81f30b2463740b98822322a021c04300822f8a04dc09b02ca02e404d81d70c5a18d4192837d065102e604d81d70172171431984408173026c1958c6a8137196404d822703ae195c05c80f1a1c6047205cc1e517b5026e0eb81e1013618cc25181711735026e0f0818f05ae0b5404d81d70cb218b434e86570c9a1a6c31981e701d6198425180f925522af40788f5913b6044c12f83f507561bf405b924b017220fc368815283cf078404d81d70c6617ac2c441e1831e0b5c16a809b03ae196432b85ef03ce16240b18b1b099232d459881e907f2078434d8bd283d3032c318862d03d2176a0f3c0cb03ae18c431681f2831f0b5404d81d70cb218c4316865703ce032c2f7818f0b1207ce1fd85db0c0e45540f4c9dd0609063e32b86590bde032c32d8b1b031e32fa0f3c1d70c660dd495440f983ae18c431686330bd603e20f2c6590cae18cc5f885ef094605bc5e241e18196196432d8b3915ce05da0ebc6590cae17a43028cc88197413c06541cd8ca6150c26786a882f7195463441378af204da065d0e3019505263ee881f255627e2065c9a70292285c06581e08293032c4b389a707c21af40a48c7313cd05260658967134e322412b82888197032c0e68148819705ec52b80cb142e04663458bb68197297c4d381d702f6295c0658333176e064434484bd023105ee0658923134e1954346874702f6285c7798a4b122e00b44f3417b8196248c4d386550d1a1d1c3df881d105e279c8668797063e04d42a18a4b187e2942065c0cb03ca285c0f3814914be00ac03d80cb03ca285c0158a5f14ae28fc4bc817b14a1079e52f81e5142e032c015811f0196079450b802b03ce05ee0bd8c0483cf032c52b8a3f12f229420f2c0cb14ae269c0f08a5f03ae047c0868a3e83c301244b340cb934e032c50b86b114be1ba44b381d714c6064457d818700ea0d74190407583221ac4531892f00ea254405341d785be217c0a441cf8cce0d8c1e3836081970d7c4f380cb0cce0d7434586b1134e073c4b3892f029208744898a5e839f0d7c4f38c73134d032e03a835f13ce1ac406589a7116a31cc4b38bcd0b1105ee4d386550d1222d42a084db0a92154c2aa81cf12461efc0e6868d103a05243a39235017a03242c1867105b627cc179817b1495073e0cc80710a5210fa0e6c80f134d063e28d818e8393241475b891a838f0afc5f741c58a3a145c54141bf843e0bc20ddc35d134106be1e080f2834b0a1c11082f8832304145db418f8a3a01320c4c189111904c632d820304da412c27c410f8dd2246a086c655115903f682785e8818f08dc06340f98b1209cc95440f189b60fcc2a9850a814f17fc082895a810b24f45538629146101f632a8cbc80a7043c7fb84c506ca166a00ed27d089900661d183a70bbd005685e8dd9002a035c078810f021a3e0c7ae805300fa00740b680191da239747c385611bb202140d480f90a6204c42938f7f09061164053871d22d5029e8e8911508860024053408583922dec3fb800515ad007600a807d00a63b44086810f217a376470d801d04922ec437090ef010a3c9472e40859bb2386c5d886e30e423e0c7c38aef039a14147c540539ef600540878f83090a3b4408680f1217a01f47c38561080e014c0b680fd1cb9014e76885611bb2386c00e824917621b8c39080c2803b3d746ec801984f20a0419d918f1e1500560418a7d00a63dd470d801d1f1600547bd8f87072a13a420187371da1005600e8f8b0106014c01d8a7d217a00640d4801480333dd470d8f8709d237647688249039a157468d8b7b0032115459290e304f23dfc80184910d0e30dc1c14015803a020c02983650076008c85e801507fa02147c38f0b1bb2002c1258f5d1f163b440bc81cd0aba058c5bd847d189500760418053003a08647bd401d86ca29f404180531c363dd47858f8709d2100c27d899f042e08744af9139029100560418053217a06ec0d480ed0106014c70d8a7d1eea007485e8dd9031e3dec00a8f8301d2123c7c58f7f08b606443708ba31da1064688088631f0d005653e8f750106014c70d90bd1bb2100400a8f86831f127c7c740e989262e72065c35901d20dbc0c980cb037a06fc4578ed91151061e35888d504de07ca0bdc13518f630da02ec13500b905ae4d487d10faa42ac410896c82bf26c448280a1129d05564e586a28267) (ReplayFast.packedGroup 6 0x27440e7837906560dfc50541cf83f200a60ff80290056073a014c1ff130e00a45058f4713a20b74557883b1462066446a809705e907fe0ff8203190204d40fe89d08407066442a41ff93a229d4089810d154d07567a38a75115a2a9a089c0291416199c51285690a82129481c40298052044a0e7caaf1462261c37489d08227261c4e8882f009228c2014c113005228c2089c6b1051e044a014c9d106b223840e78a0b06560ccc358835900520a8c1b982cf0b120d7425083c716421f9c0ea86150a9630320c5cc2922d2060439f818b0a7507f675b8a3083f324f40f9c135027230fc54741ed84d632220d2c91f05c61a2c0d285fa83d3180407c41e7804202d42de41e594220d8c51a41e1852e10ac065405d93b245a4108805c8007000c20241d780061e1a0eac003185d0716001862a837f000c15d41bb800624920dbc0031b3d06d60018756831f000c18c413d80060c4a09dc00312d1049e0018b60823b000c4c6411780061432089c00317f5040e0018b4681f3000c72940d58006082205cc00321f10296001829a80f3000c7fe406d875a2482031c127030a06d2027c0030d620d5c3008057190225a405b88550c56224c520822b1dc1010e82790e3138a010c4078a9c8087000c031804300da013c53585ff0d16249454c84ad04f2233430887e70fd21fbc3c087910eee1ef482a8a83017202f405280cb038a0eb406a91eb082a1194278854500f22f0a05cc00300c6010c036804f14d617fc3458925153212b455186110fca3f443f487d30fce42ac4d4811713fd02962f1803080db000c51489c50c9e018c2ff804306b6013c535880b0d7e1cb489090450422043454c8e530376029a031c97d00da010c27580a513fe199c353881d0e82018c4be40a5808625f41ae80a513fe31cc4e240a580561ac4471406d95460294514404f8006013c54e85fd0086047c05c868b00d902e65148043009e2a7408f897d1546029637489c480c721344e2404f8086018c027409b86aa497a031c07b1545018625580ca80af000c43b404b865627ea021d04f21c6271402b8a2905be012c4988043005a27cc5414057905e010a025c97d0c9e1afc82289c50086264c4178a288087438c827804300962a72027c9c5037e25f2025c80f1389010e82790e3138a27fc3278043065e25f2021d04f21c6012c53585ff138a27fc498864f0d7e1f043e986cd008604e45418aa3135202f47af887d0195012e82790e31262271402181350272004c5414043a09e438c4ff837f1389009e1e280ca801701ec04e40038086000c005862d0c6608c4005804b004d010e001800b0d2a013c21481710ae6010a027c00b02e231aa025c173062d000e005809b0d3a1a6c025874b0005012e67a800a8007002c85e800b004e05cc0b8804b0d3a070c0278003014a012c32c86570239000e04d8b3b168a0a04001404f8196002c32c862d0cae196c319898712ea255c1d88b4f00ae286c288404b809e01842a0804b1ef1013e013800b0cb21a7434a86570d36013c0b985ef03d9013e013800b02e2009c027800b0c5a1a7434a869b0c6608c40f64061804e002c316863302e2143a027c1730015010e005842718b6319c210842918c618b434e86950cb61a6c3198bb30ac2013427486eb03f1009e09d800b18d61084005862d0c662e6c288400b8086075c2d880610016026c32c869d0cae1a6c0138227054a013c0318af115f217bc05c80f907ee2ba207cc3ab07c610aa05cc3ff0cb228bc32d8ae517062e945dc8ae915ea2bb422a8fe122021e2445f8acc80c71a6c04d869d0cb2089c4388021054a28bc8e78657027a093c6078c190bde0ffc60c85b100c6300c59e86d321a61bfc1fb8c0680c7196432d8ab3174a2ee46038c0b016e1b7c0a7919700c62cfa027c0430d36026c34e865900c2009c113887100420a9451791cf03ae16c400586570cb6311456d813d189e17bc1ff804f18720c245d28bb9188202dc36f814f232e2d14031c6db1379013e2d8809b07ee30f42428ba68087002c04d86590086089c0ff919104f22eb4031804f188a2b6c58c80b91871013e02181ff175a018c32c822704f24644030800b009e093c6078b13180602e622e840f0fe9013e0058043232207fc5d6806300761964113827903ae195c5788abf15ca2dcc22e8af915fa0edc2df8ae880870184013c043004e013c568402784a2009a021c09b15b6010c5eb40618136196432b80610bd2424457c8c4f01f2026c32c869d0d3607f40814061831e06dc03080b90cb2089c08985c101f1044e32c8227022506de2e285d119910186030818f95f2170457e406180c232742e08ca080c302e4005818f0b820c14065842d00c203e20c7c279017216c40058659031e32e464786ff0ede44545b98251165e07545f9418f80c2044e1288bf28173026c62785c118a901860318bce809f093c5e84043849a2fe2005c00b00c202e40c7804f0226108c02183ff03c21b4c0db83ff1486026c1288bae83c3108c86981e107fe2f948e08be283c3434c1ff809b04a230f48e08c3882272fc404d8112831f02e4005809b031e16c44f840b98cae196457c85e900c218cc5af84a302de2b7a030c00b0cb2195c2f78af917e232fc03080b8836f026c7048bd68227094462740b98196026c20582511879013e02780b90cb2)))) (q (q (ReplayFast.packedGroup 6 0x288204dd0e312b10226871891a80fb438c4a74073a1c6241202ed0e3122100de871892c806b438c01b8035152900de05e8011006d00d68718035146a01744a086530d7e4114044405d8fc6438c02e8043017a00145558035146a195435f8339208a28448b48135024500de8718035146a1f8c16f8655006e25040398aab0d7e411403e8a3b05e501f68718035146a01740218185017a06cc0168713142207944434073a1c600dc01a8a3500ba156403e4037a1c61f8c32a80cb00ba02f40028aab244612bc4f6920501e500d6871805d008602f407280051556488c01a8a79006e032c25480f2806f438c072805d017a001491180c3008623b40a0803700e6060404d8a95112e02c44a9409b8cce40043d688230d4901ce871807306ba02f4072803506ae23b419681bd11aa1bc445486490c7a138476c8387130a310a039d0e301ca050401b80bd000a2aac01a8a79095a017402192230fc6030c16e866706ae23b482d881d0f0201cc0c088d506d21bc404b8a950072118423281cd08660eac2ba887880e7438c02e8043017a03940028aab00e6030a01bd0e300ba010c05e80e5000a2aac06188ed004200dc0fd809906ba0604039c6c901e500d687180bd01ca001434588ed027602dc04d80f500e6215401a82d5070207ec05940f5a1c6039405e811f0052017400292231556032c3dc80f3a0aa2a52072c7e301860b7453090e30fc604d46168a3a8187438c4178a1080bb1f8c87180c321c602f41ab85ff038a2aac07290e3017a1f8c07986550d7e411402e924281e7438c08f8135002628ea02ec82f00b90336277870e80bb438c066805d0fc628ec75b8a3480bb438c0668a950ca628d407980bd0fc61afc405904522420172079d0e3017a001455580e594f204343f140cda1c602f451a802d1422210c3f186551015030e4078028813b438c04e846d005102f6871898b02f61f8a03ed0e31556010c06589410c5228443f1814d152a00b403e898a815744c4250860a815317f41df80f2814b12d402140a38a860132046c43d1fb218942f940899de61f8a03ac11d008500d60c98195016e0d6c3008881006a0232031c5390085013e89a8042808f144c20e856c80830874482403d875a032a00bca1112f227ba004ca211d6e26ea002c0fb20aa0014004804f002e00ee87180e4802f00240029055009e0f5c35880fb0ab209e41ac81a90bde3b6c64680c301f21c7488a80171b72378c07a80a3008e00f478881671ab1005e64690bd014a0a646ac8f1104a23d92004c0050d6217fc5db811f14c606d40c38075015602c40048a6d098a3ffa004c32b020d00162b4894b108e1ac41ac8005075600242ff8bb714c6291c320863f0c861e5465689f510f2216c4204009800a15a4252894b20aa03ec00b90e30011005e8718029043a0c02004c02911ca2b52002c6b11296289442c856907fe41542ac827906b206a405e80c30e3e1c7488090dd00c601dc00b8809121a03e45db803b00120014020808914a60f7c01b8a2f160236f414c881a81130ffc05480fd083a16c40448f0d014a376a044cfe107d203340448f0f014a3772044c7952512149c29b8a2f031a3a12031c1a90ab202f4061871f22022894362856912960ffc358811300c602240548bb701fa10742d88d511fc2098c6a9411387fe1ac47fb89fd14a6105c6af8d651fc216c43028d6e817b1b142b486b10ab206a405e81131fee294c68741138112342a05ec6b112960ffc82a827906b206a400b880901f22edc05e8db1014a0a6475c82511d9102f60d4827907fe20244418a5307be36d451782991d7a094476540a984f23b6c6ac8809121a378c02080a51e2102260b9807f02e22c147108e631db63c9444580c280c71d7c646807f160900a60148113127a27440318a8f027202a40fe4063927a00a40548a3113a202240318042811324f40448987005215a425289d10caa02a462389470756119c45c8a74811300a40548a3113a20b7c470835706f20cac5058c2d06c604d461482f3030a1cfc4218042810b15a41ab81a106f2306c40c40298052282c0548153010a010c26d893d14620d8c33389d1011230fc09a818a811327440548a31151e04e40c54029815228c44e882df017a02240148131025e24f2098c02901522eac2d940bd811202a451889d105be2384014893d017a04be4f98a8e817b1a240eb4089865619d455389d1015228c40218089127a04bc0a6818517222a3c269802d026221cc74140898656059404489d1015228c41ac9055151e29143cc813502ea070a044c8e103960cac044823d00fe0e7a044c0bd03960cac0548a3113a2057410d8089026a2e848b4415d82ca0cac0ae80bd0cea02a451889d100522c0c08e893d0a820b944308a8f17423bca0e5c0a914622744505866706c6054c49e80850086073c05e823703e6072a0e7c0a91462282c1b189d105be073a0a9c0a913a219540148152839f136c95486cb094502a64e8882f141607540fc80a909b623843338f47039e432c55787c10f7e1f6440e86a50d4e15041ae8c010a72066c21984470b1217dc19f8aca81532744054893d105e282c16e8a6113e604d46168a8e815320bc505804320aa2a3c26781130056086c02180a90f2e215440e818117e907566398986839f073c0ea41f9905e282a0e7c35111c2) (q (ReplayFast.packedGroup 6 0x7e0038135003e05e40bf90bd108a02445c4835106f1007e7b98007209e28dc19580f7003e016c009813902ca01845c5405b9ee6001c8278a3703660b4401382f5011d007e00f904f00ea3dcc0038051026a1ac42fe81e90b3615cc0da81b30b2626dc5c480cf042e011200fd04f00b617b4195807500a204d435885a30b42007c5e081b50ade05dc09584ff0191007e10880071ee6413c07b806b020604e4009801f029a057c952803d1bbe2a246e54103800e3dcc07b8a37189a03f2035cf73146e001c168806b0365016e0038f73209e0cac07b8a37021e016c035cc4d0025016e195810f00d6001c7b9904f01ee01d402881b3152e4234168805b004e4a9458f8de305ea37b427480fc80b71ac458385fd0ae615bc081835100b63e6413e410f800e3dcc827832b00ea28dc02886b104222edc0d982d1042e023c2fe859b020645947c286b50489023e00f8c5880eb413c09a80290bde0054195820900e9005600a817e80eb3dcc003904f005217bc02880f700d6089c0f4801300760b742cb406b800e04d475e81ab03623a2c6de90bd02ee076c0948275026e2892028c051000e3f6c31b868b1ee604d42318035227e0224039810f101e1fac396818b00520b3c10888f480a3001c358805100d620cc5cb406b811e1a4c35886a32262071c14991530ae1014600386370d223dcc35890bd00a2118c5b29271136e314411d857080a342f400382fb23221d443ad80071fb61c2c34986b10ab21cd41418391071a446c0d581ef23061c6c39d806b090245141174007800e289200fc0610299001e09a8359037a077c2a080051b721ac48278bcd0ad212940858075038e08641c6800711e626e40dd8ab7003e01440bb8505026e141c0eb808b0c8e177c0078665207108666dc856902161ac45e68359037a077c0028847041a086425c8c57003e1ada10ccdb90ad2042c3588bcd06b206f485e84c502ee11d43be81ba842b3e042958ea4842717740af420f8052082610e801301e108161e48a84840703f407d8c7301e9032e20380ca8403102c06541ff895e032a0fec413019507d62938c8483cf149c22841d98a4e42c20ebc52720f9010e29d8042838b14f402141a78a7e010a0d2c4450085066e0cd8042833b11240214199888e010a0c9c54b008506262a68042828f154c02141458aaa010a09bc549008504b60ce8042822f0664021410589b6010a080c689008503a60108c7c815f0d440fa40a78446079a00ec48f003901d604880e880db1a240534031942a155a016cc750485009e13c81008027004c01480351e8e009c09b814c804f004c01480351e8e1f04300896f08661b445c58b6f03b1004e009814d004e02bc2c18035005a043417181a501fa01d4345817b087a01bc065887d23b601b2016c17b0062199c01a858306a61a2c0a685ff02f6178c06584ab10fa1c6481c87e70d9a0d742a08781020a04fc01680430ce2045c5ec8c7b146e1f0208bc2230442324409683f924b504160e281a1008603f41d6845e815f003c01383530d16004c0a685ff006a02bc09f81c50342010c51b808501f902be007857b0ffe2a4408687e70fca0b8c26640858af619940a3843d099e1f74495923b259501be2ff81890afd009e0138689176e004c0a6806f146e22b409f406f802605340138113028a264408680cb10861f9443e40278086009c016813f0bfe05ec002807300de0212013c0fd146e004c0a680430226239c40687d90f5a00d40d3808d066a3f8a009c19102f604fc0168043004e129c00980af0e4d009e09f802d008600d408f810508aa05ec51b84db004e044c36789a5122e1efc405810d0fa21f9c3e7867d022e17ec2ba800f0be649ac50f85b4804f04fc016804301fa05ec0c984a5095e266c0138754832710dc91b4045832600d408981b904520434022800f03ae2a7a0dcca3718d1011602286b1193600d408982d1032606e46d0862720aa01cc405806f17d106e6089861b0c3a17d485787e1030201bc39e8073126a0a12022c035022606e401482d1032601140fe804318c225e4219814d1652227481d821116a620e46298fdc83fb00d408981b917d600a20fdc4ad0299075e85587e7102d060e0eb8c1e805b00d42a18979005a053451b80fd099e060c08f807303f6226c0894183805a03f42a18029099e25e40a68a370306044c44d807b00e507ee01a8183830600b64bc814d1652032c257802d0dda04320c1c0fd146e150c0c18a1303820604333835d225604320fcc65502be2c9a0f9d2ab0be907961bf815c815f180459484470b2a0ef460480af201a270a0eac0fb06c602ca05bc2df05ba02da0e7c4cf0f85065e0cb80428083438c02041cda1c62c2a00bd0e3002d002687180088053438c01441c9a1c60722087d0e3021d057e871815e81ef438c07b41cba1c60802070d0e301c101be871806e8203438c08041b3a1c6255a0d4d0e31571064e8718982831b438c62f418ba1c6233a0c3d0e31661061687188ba82f7438c4364175a1c620f20b3d0e3118d05968718a6682bb438c4f74153a1c625aa0a6d0e3136104ee8718a6e8263438c493412fa1c624e208ed0e311f5044e871899c821b438c4cc40fda1c626ea07dd0e313ed03d6871897481e7438c42940e5a1c6281a061d0e3143902f6871895c816f438c4ef40b3a1c6) (ReplayFast.packedGroup 6 0x20bc29a832b25a60f241ea83c109da014c018c0dd0061016e8278b5b0756016601a86d10051014e083818280a3061c2608dd6808f003c6088034807b022409c80b2806707ec09f402b86aa002c01e802b008e1a5c01987df0de217c2019c03d001600ac4178035008e00cc0c0811700a212f4132405182ba31cc0a640478d2e002c04e4033806615a4005882f01361294023835d01bd011e252800b00661ac404e8153006a1a2c0dd8355071a0b3c0888be10302045c30a87e722e642ac046403d80661a2c0dd40338056002e002800b022e00f2005c00b10aa002c0198029006a011c138813a808f00d401980290af219441aa854312f241540b284cf008e095c7058a6900ce0572023c543069640b41ae82db05c61aa43338016801700cc014800b00f600d2005c0330302002c107802920aa04ec02681cf0069002e01980290302011c01a800b006a150c00b89790f2e20748b9905520020592023c0330052011c3288fe8808f01440c080470069014682a8181006600a41aa8051001600d2028c2e30a86059480087ab0f5a1f64411803513f232643554047887a305c4018132807b01c429481050076010a01bc1a70866480a019c0050066045c01b80710a5200ee0a28147087d00ce82a8005023e004c01d865d007a00cc028857f0caa00d4007857b00d6011a028c1ed00ed011e32a813b02ba059416e84cf0a861fcc40e81a88067047c00283550c7a00f40098655006a17fc446800f0cea01ac019403d8ce2003c30280748077047c03c879300f201bc00783550d1600f494b82e31252065402c83551252047c2ff8bd90ce602c401d82a8807b047c0028079030e1304037800f006a17fc1aa868b028200f41d588830a3201fc546808300a210f40238f1904a2358201ec187098200d4028805b087a00f47cd8053048207d203fc12715c2168c18d407980de003c2ff8bdf111a08842bf807786aa0dac494856280df16c40378c8921222a0203ac4c1030e16c42f68fc080df00140098655006a047c035813b02ba150c063406b887a021405187ca80b7013437680fa80a710f43608f9b03ea126c00c405182761bb40ae404788be1e143f78616807f13040c382151ef900de08b8355006e029402180950c8a0e942ff8099108202b42d6403b859e184c3f3903f002500de08b81c4805b010c27681a6804300dc02d80270bfe01d40c881f5000a008401f89450446014c25f8357000e1ac42d1841d085200b446081a100f2011c02881250a66024448e803a80a30d5c612808b015e0a2c2c840478042009c2ff835700f20684029803f00ea016c00280511cf20484023403f804e1ac403b403382d60572010c0270bfe016c029835700d628e40d1806f00660a8412b80270bfe01d40c88005000e003c01a857b0bfe181401085f5007e0592019c06f00a6009c2ff835700d628e40d1807500b600140c88007059e401401081650c26194c6d3402186ae00d40fa843d1c4e09dc0108033029d01de1ab90e1197601b203ac10101f101be08c802680d7004c108800f000e15b42a08ba105ed016e2a78053096e15b2029c5ed006d01461ab80270322001c358860500a200d40fa803b1c4e077421e838d10ae0532028c027000a0644302800703b200ee0fa8dfd1c5e14ac7134037804e17fc3028ccb01f1009e0148027001e001c0f88012804f001c014800f01e21c341f7807c80371504003865513d2284a00ac0b705e5001e7b98015209e006c0b386b1004e00ec01b800706a2159c1b681690405001e7b9904f0036289401d8541000e03dc51b81d5141101064078028806f009c00a86b110663dcc827801b000e00dc0b3813502f205fc5cb88450252067c1bc403b802a1ac44198f73209e006c0038037026a0cac159817902fe2e245cb8260804f04d4013832b02c205e2013cf73209e006c101801b1ee6413c07e8051101e2edc014401b9ee6001c82786b100760acc07b801b0366009c039884d208a014a013ca2500b604d40bb8569002a413c7b9800700fe020409c817b003606cc3588833004e00ec0208351096e2c140f580ef038e37ba02dc015209e04e40bd8007007615a40f183510d6212dc25f8293041a0e3415c808b06960bac41340418d6220cc0038135008100ee00380150d6220cc00d81350076010688380bf10d205dc2b6850503c100ee00380150ca6006c8278f73007604e4358883300820cac07b806f026a016c035817680df413c0898181136501ae09a837b09d23e14166405b802a006c35888330076010409a904f1ee6001c5c4837b09d20b340b8832b01ee04e408986b106c620dc1be8b9914a611a2020c007026a05e44858b89108900ee7b98007209e006c0d980730092022200dd04f00260d5c82780071ee61ac409c803b059e20b41c680f706ba006c33380410052083c48980348037413c00d800e807700ec029c6530d7d00ee09c803a8083001c00a904f00a205d4037403ba08a00548278f73000e04d4358803b0422010417780290bfe2f7c007805300d203da029c74d0e5608dc3348255060e01dc0a88176807727649518089056603da00fc45f23b6184200ac0071ee6413c09a801f002a0cac07b8073146e014401d832f036500ee358856f0a823dcc0f48bb7007600a43ac8034802b413c358817f002a17bc5e680530ae5))) (q (ReplayFast.packedGroup 6 0x1432a868d0e8e00641088357101644843e087d90c0228e400b8257161a20a41ae8181001607dc0828043034e05140a384330b1200d415485f9240611bc2ba801a80170d5c108860114720ccc00540178666001432a868d0e8e006410883570f7e1f9c868862e8017002c053820e80170844279820f00ba02a40664005802e00940058005004e04d464080230211005e01381350246009c01280050e5a083c08f8359042217fc51c86550d1a1d1c4059121026a005c0de81c31342065c04b80b106c6174c072815d047212b44594017a07e207400b80c501c9005e32a8339002d009e012800b001300242ee8a6102ae084410782db016e0eac5ec8c750095009600180250caa009c63480bc804f19543df881d026a1cb4062812300d1009632a81ca8047046c25680c2803f000c0e5401b8b5a00a200cc9d9007a0bda007c0490239003600680d701d6066c0578649001e0624021400f801a066c06b80eb015e004c0128040801b003416a836d04d21a648a4400d801e0064011801f020a00340d380630686064c14f80ef021615a2006c6b1001600341a6829f025a34bc33c8570801b004c135800d0036010a011c68b176e009c3588589032615c405584b70922123c2f7926300c500663458bb7004e07a4324863d0c8e0b8c00c8589037e064c03190a5250e177a00cc2e30c7a19243458bb7004e07a400580b9003e0d0401681a7214a006200fc6b12291003e00f8023005e0094324802b0062003c01940318c920b5c019802b805200d4219896e804700e4011801f0c92002c018800f01de02ec0ce802b053d003e5c080350c8e18f4324800b06a61a2c0128029006e1a641c68341034e010c21992870a821f2c0c7800e806f192412b8345006d00e600f864905ae16240ce80338076018a018c01f0c9200bc0cc81a700c60d14655803a805f015c30082eb0c920d4c270809f016a162415381a500570d140d340258c8e00940548c2b09c1009632382e905d6130c0c381090025007e009800b003e010432a85ff17b22f7c5c583ab03fe061c09783cf01fe013200fc03506a6003c2bd8665003e009401485ff0caa184c16782a104ae011a012c00f0af619940a487c723b9007e3f387e521563f440f9401194c2007401a4003805620bc00180110069000e0018001031631cc07b4011800619543df881d10161f3c1a88011003b189c16d862303e50046530800380fa06e4000d04f16b60eac02c8c2d0002017c008904f09a64b4c0a18b5b07560f040018221108214640488185006a069c030801e8007134c82780110002017c82a92d316b616942d18211026a014c952888f00060d9430c80d901b6032430682131bdd000e0008b5b0b461694269904f0022415496983c1111e46049528211026a0554064821319be37b40fe82011bd62d746f340018022413c6388011209e134c00e81730002000c26081870eea03242f680e28007000c008904f000200740b98b5b20aa134c35885690d7614543fc84c5022224cc064813d0bda021a000c01d02e62d6c1e081430296004482a800300a6134c27286430c7a33c4032849d004a15643588569176e04dc2a885150ff2131454482750172034c18e840909c233b400083770f3e32540e88ac0804b000c8278cf100ca12740088b5b0782050c0a59055026a13040c38031007213841058033075621a40fc81cb101a07240a681d300f900768278b5b0782052c0089055000604d400e802519e2019424e802f172e00c42708535007d00be001817c804b000c008904f003a061c26084d318ca0324475401d8ad21aec45e817c800741540a58a590242413c01a80030b0e174c04880248007000c5ad83c102c6052c0b68a590242004482784d3005e024416385070a1225c4226801d093615b40c38fb11ad608047dd402fa09e00d4029800316b60f040a5816d14b21a2c09081350022134c012802f05d225ec04c80c90a0e1424434800f009e079c028805b00aa0344039405b83ca053202ac43d014237a466d82011bc90146827807d01a2054a012cb5b0782413c26989370a32024c0c28175034e10f401280f3006717fc1ab8524804b05ec32a8a4e800729640b7905500061a4c019802500a620c4090869f035e00e4269867101aa174c2d6816d06ae04d4008904f1712030401f856915121ff201fc205030e01440e48ea5035a3b3a019c0030d3e00448278c78804b413c02980030d3e20c409080110ba6039a001c0530022413c2698b5b079e000c0b7816d02c600cc06485ed0c0a0092019d0a902b1000e2698b5b079e0f54029883102420f0401c86430c7a4154001816f06f200ca001c5ff000500ce5ad805310620f541e0812102da05bc01c8207006603b406d82d90ff900ce8278b5b079e0814029816320aa0304008818703f205b40b78c1d026a281401985410a0a038402d89ec8067134c0d3904f00220f3c01f401180662644033813500222ca482784d320aa030407882270ad2084c4488dbc806700cc33883f700d60f2402a406b8022413c078802916b60eac80f4033a09e003c033813500222ca402980330caa1d0c17b90cd00d3085c04d4033806604540864067a09e13ec1d58c3100520044078901e80b7016c7bb81fd1a91016e06582011a9500c604880950061014e5ad805b00d216bc33b849d20aa) (q (ReplayFast.packedGroup 3 0x2c0028655001e00f40e5400f84f2000a003c017001e0d5c00386550f7e1f04346881d0fb21d1c0088014802f003c0108007001600144178089016603fc40783ab005217741088bd8801f001c32a801e8017195416f800b0d1a1d1c1798005000e0732005c00f0016012407a400f8016001438a800e8017001432a868d0e8e0ccc00c82110016006c10783570caa17fc00b815b0541006e002801b0261005e32a880b2242095c586835d00da1f043ec8017006a3f8c082401784ae0ccc32a8047002e19c416281b680370b7c4f98164802f17fc12b83570666195490080470ce219fc5ec858301d22b842ef400b8666) (ReplayFast.packedGroup 2 0x413c000800700060014022807c8007000c003c013000b003c0058007017a001401e8008800f20bc00380050caa1a343a3800d009a04bc18f80e4801b195434687470f821f643df881d0fce0044001803506a200740c6928b0019004632a87bf103a1f043ec880b0a8600d41a881c108722584526400f84f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36564 : (runProg 6 (evenMask 217) (s36564,get4 s36564 0) p36564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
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
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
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
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h52 h54 h55 h56 h63 h64 h76 h80 h84 h90 h96 h107 h108 h110 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36564 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3862,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z845 65),Z5488,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,Z6416,Z1819,Z1819⟩,⟨(R u126 Z2818 126),(R (R Z7072 u28 28) u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z185 76),Z4344,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1088,(R Z5764 u117 117),Z1088,Z1088⟩,⟨Z1977,(R Z6600 u55 55),Z1977,Z1977⟩,⟨(R Z3118 u108 108),Z7309,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4946 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1362 u28 28),Z6030,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2230 107),(R Z6777 u52 52),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3425,Z7513,Z3425,Z3425⟩⟩,⟨⟨Z599,(R Z5294 u117 117),Z599,Z599⟩,⟨(R u96 Z1641 96),(R Z6232 u55 55),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2530,Z6892,Z2530,Z2530⟩,⟨Z3672,(R Z7760 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3884,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,Z5549,Z897,Z897⟩,⟨Z1854,(R Z6456 u28 28),Z1854,Z1854⟩,⟨(R u57 Z2940 57),(R Z7150 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z267,Z4396,Z267,Z267⟩,⟨Z1124,Z5830,Z1124,Z1124⟩,⟨(R u71 Z2023 71),(R Z6650 u55 55),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7353 u28 28),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4998 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1389,Z6072,Z1389,Z1389⟩,⟨(R (R Z2265 u12 12) u43 43),(R Z6802 u108 108),(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,⟨Z3472,(R Z7576 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z647,(R Z5355 u90 90),Z647,Z647⟩,⟨(R u65 Z1695 65),(R Z6288 u52 52),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2599,Z6923,Z2599,Z2599⟩,⟨Z3729,Z7809,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4192 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z964 u84 84),Z5664,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1888,Z6510,Z1888,Z1888⟩,⟨(R u121 Z2959 121),(R Z7186 u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z298,Z4570,Z298,Z298⟩,⟨(R u71 Z1167 71),Z5956,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2077 u120 120),(R (R Z6700 u55 55) u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3324,(R (R Z7413 u28 28) u80 80),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z467 76),(R Z5052 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1485,Z6120,Z1485,Z1485⟩,⟨Z2401,Z6832,Z2401,Z2401⟩,⟨Z3564,(R Z7608 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R Z703 u110 110),(R Z5392 u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1746,(R Z6330 u80 80),Z1746,Z1746⟩,⟨Z2646,Z6965,Z2646,Z2646⟩,⟨Z3765,(R (R Z7848 u52 52) u55 55),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4284 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,Z5710,Z1046,Z1046⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6548 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3020 57),(R Z7263 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4688,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R Z5992 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),(R Z6746 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3375,(R (R (R Z7484 u52 52) u80 80) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z525 76),Z5250,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1565,Z6180,Z1565,Z1565⟩,⟨Z2472,Z6869,Z2472,Z2472⟩,⟨Z3613,Z7705,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z748 71),Z5444,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1764,Z6368,Z1764,Z1764⟩,⟨Z2694,(R Z7012 u108 108),Z2694,Z2694⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R Z5495 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1825,Z6424,Z1825,Z1825⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z7078 u80 80) u108 108),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4353 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5770 u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R Z6616 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7316 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4954,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1366 u28 28),Z6040,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2235 107),(R Z6782 u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3441,(R Z7520 u52 52),Z3441,Z3441⟩⟩,⟨⟨Z618,Z5305,Z618,Z618⟩,⟨(R u96 Z1654 96),Z6244,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u121 Z2547 121),Z6896,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3691,(R (R (R Z7765 u28 28) u55 55) u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4056,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z913 u84 84),Z5564,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1863,Z6472,Z1863,Z1863⟩,⟨(R u57 Z2947 57),Z7164,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z271,Z4416,Z271,Z271⟩,⟨Z1128,Z5845,Z1128,Z1128⟩,⟨Z2041,Z6664,Z2041,Z2041⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7360 u28 28) u52 52),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z5015,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1393,Z6084,Z1393,Z1393⟩,⟨Z2306,Z6807,Z2306,Z2306⟩,⟨Z3505,(R Z7586 u52 52),Z3505,Z3505⟩⟩,⟨⟨Z652,(R Z5363 u90 90),Z652,Z652⟩,⟨Z1706,(R Z6298 u80 80),Z1706,Z1706⟩,⟨Z2608,(R Z6932 u80 80),Z2608,Z2608⟩,⟨Z3737,(R (R Z7817 u52 52) u55 55),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4216,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,(R Z5668 u117 117),Z969,Z969⟩,⟨Z1908,(R Z6518 u108 108),Z1908,Z1908⟩,⟨(R u121 Z2963 121),Z7208,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4624,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1174 71),Z5966,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2081 u120 120),(R (R Z6710 u52 52) u55 55),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3331,(R Z7436 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u76 Z479 76),(R Z5198 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1496,(R Z6130 u28 28),Z1496,Z1496⟩,⟨(R u107 Z2428 107),(R Z6841 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3572,(R Z7623 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z710 7),(R Z5398 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1752,(R Z6338 u80 80),Z1752,Z1752⟩,⟨Z2652,(R Z6980 u52 52),Z2652,Z2652⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4296 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1051,(R Z5728 u117 117),Z1051,Z1051⟩,⟨Z1953,(R Z6560 u28 28),Z1953,Z1953⟩,⟨(R u57 Z3033 57),(R Z7285 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4704,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),Z6002,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,Z6753,Z2151,Z2151⟩,⟨Z3382,Z7490,Z3382,Z3382⟩⟩,⟨⟨(R u107 Z535 107),(R Z5264 u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1574 u32 32),Z6190,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2488,(R Z6876 u52 52),Z2488,Z2488⟩,⟨Z3635,(R Z7716 u52 52),Z3635,Z3635⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5457,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1788,Z6380,Z1788,Z1788⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7023 u108 108),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3876,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R Z5504 u117 117),Z864,Z864⟩,⟨Z1833,Z6432,Z1833,Z1833⟩,⟨(R (R u56 (R (R (R Z2899 u52 52) u54 54) u55 55) 56) u64 64),Z7102,(R (R u56 (R (R (R Z2899 u52 52) u54 54) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2899 u52 52) u54 54) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4362,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R Z5779 u117 117),Z1108,Z1108⟩,⟨(R u71 Z2010 71),(R Z6628 u55 55),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3197 126),(R Z7328 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4964,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1373,Z6048,Z1373,Z1373⟩,⟨(R (R u107 Z2239 107) u108 108),Z6793,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3449,(R Z7544 u52 52),Z3449,Z3449⟩⟩,⟨⟨Z625,(R Z5317 u90 90),Z625,Z625⟩,⟨(R u96 (R Z1658 u80 80) 96),(R Z6256 u28 28),(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6900 u55 55),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3708,(R Z7780 u52 52),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4068,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,Z5575,Z917,Z917⟩,⟨(R Z1869 u108 108),(R Z6488 u52 52),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u121 Z2951 121),(R (R Z7172 u52 52) u55 55),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z290,Z4487,Z290,Z290⟩,⟨(R u7 Z1137 7),(R Z5864 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,Z6680,Z2052,Z2052⟩,⟨(R u126 (R u96 Z3306 96) 126),(R (R Z7393 u52 52) u108 108),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z5034,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z6100 u55 55),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6814 u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3519,(R Z7591 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z663,(R Z5371 u90 90),Z663,Z663⟩,⟨Z1726,(R Z6308 u80 80),Z1726,Z1726⟩,⟨Z2613,(R Z6938 u80 80),Z2613,Z2613⟩,⟨Z3752,(R Z7826 u55 55),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4246,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z982 20),Z5685,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1922 u117 117),(R Z6528 u52 52),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7227,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4654,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5974,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u57 Z2102 57),(R Z6716 u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3341,(R (R (R Z7451 u28 28) u52 52) u80 80),Z3341,Z3341⟩⟩,⟨⟨Z493,Z5210,Z493,Z493⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6140,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u107 Z2434 107),Z6856,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3589,Z7636,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z719 7),(R Z5406 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,Z6350,Z1756,Z1756⟩,⟨Z2658,(R Z6992 u28 28),Z2658,Z2658⟩,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4316,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1072 u117 117),Z5738,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1962,(R (R Z6568 u28 28) u55 55),Z1962,Z1962⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7294 u80 80),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z334,Z4925,Z334,Z334⟩,⟨(R (R Z1310 u28 28) u30 30),Z6010,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2162 u46 46),(R Z6764 u80 80),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3388,(R Z7499 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z580 76),Z5271,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u96 Z1584 96),Z6204,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6884,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3645,(R Z7743 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5466,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u107 Z1793 107),(R Z6394 u52 52),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2738,(R Z7051 u52 52),Z2738,Z2738⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z877 20),Z5534,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1847,(R Z6442 u52 52),Z1847,Z1847⟩,⟨(R u57 Z2933 57),(R (R Z7133 u28 28) u108 108),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z259,Z4382,Z259,Z259⟩,⟨Z1118,Z5821,Z1118,Z1118⟩,⟨(R u71 Z2018 71),(R Z6640 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3203 126),(R Z7341 u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4975 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1378,Z6058,Z1378,Z1378⟩,⟨Z2254,Z6797,Z2254,Z2254⟩,⟨Z3458,Z7552,Z3458,Z3458⟩⟩,⟨⟨Z635,(R Z5325 u90 90),Z635,Z635⟩,⟨(R u1 Z1672 1),Z6272,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2590,(R Z6915 u52 52),Z2590,Z2590⟩,⟨Z3715,(R Z7801 u52 52),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4105 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,Z5656,Z943,Z943⟩,⟨Z1876,Z6502,Z1876,Z1876⟩,⟨(R u121 Z2955 121),Z7179,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z294,(R Z4540 u117 117),Z294,Z294⟩,⟨(R u71 Z1158 71),Z5926,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2067,(R Z6686 u55 55),Z2067,Z2067⟩,⟨Z3320,(R Z7403 u80 80),Z3320,Z3320⟩⟩,⟨⟨Z459,Z5040,Z459,Z459⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6112 u80 80),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2342 u110 110),(R Z6827 u52 52),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3528,(R (R Z7595 u28 28) u52 52),Z3528,Z3528⟩⟩,⟨⟨Z684,(R (R Z5378 u90 90) u117 117),Z684,Z684⟩,⟨Z1740,(R Z6318 u80 80),Z1740,Z1740⟩,⟨(R Z2637 u52 52),Z6953,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3759,(R (R Z7844 u52 52) u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4258 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,(R Z5694 u117 117),Z1032,Z1032⟩,⟨Z1928,(R Z6536 u28 28),Z1928,Z1928⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7244 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4666,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5984,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2119 121),Z6720,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3355,(R Z7465 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z5220,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z6168 u55 55),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2454,(R Z6861 u52 52),Z2454,Z2454⟩,⟨Z3606,(R (R Z7650 u28 28) u52 52),Z3606,Z3606⟩⟩,⟨⟨(R u7 Z725 7),Z5420,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1760,Z6360,Z1760,Z1760⟩,⟨Z2662,(R (R Z6999 u28 28) u52 52),Z2662,Z2662⟩,Z3801⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4328,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1076,(R Z5748 u117 117),Z1076,Z1076⟩,⟨(R Z1972 u110 110),Z6584,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7303 u80 80) u108 108),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4933 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,(R Z6022 u52 52),Z1341,Z1341⟩,⟨(R Z2187 u110 110),(R Z6769 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3415,Z7506,Z3415,Z3415⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),Z5287,(R (R (R u76 Z595 76) u80 80) u108 108),(R (R (R u76 Z595 76) u80 80) u108 108)⟩,⟨(R u96 Z1633 96),(R Z6220 u108 108),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u57 Z2512 57),Z6888,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3661,(R (R Z7750 u28 28) u108 108),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z817 1),Z5481,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1805 107),Z6406,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7060,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),Z5489,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,Z6418,Z1820,Z1820⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7073 u80 80),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R Z190 u84 84),Z4346,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5766,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z6602,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3120 u108 108),(R Z7310 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4948 u90 90) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1363 u28 28),Z6032,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2232 107),(R Z6778 u55 55),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3427,Z7515,Z3427,Z3427⟩⟩,⟨⟨Z606,Z5296,Z606,Z606⟩,⟨(R u96 Z1643 96),(R Z6234 u80 80),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 Z2535 121),Z6893,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3675,(R (R Z7761 u28 28) u52 52),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z909,Z5559,Z909,Z909⟩,⟨Z1856,Z6460,Z1856,Z1856⟩,⟨(R u57 Z2941 57),Z7153,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z268,Z4402,Z268,Z268⟩,⟨Z1125,(R Z5833 u117 117),Z1125,Z1125⟩,⟨Z2024,(R Z6652 u55 55),Z2024,Z2024⟩,⟨(R u63 Z3230 63),(R Z7355 u28 28),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u65 Z418 65),Z5000,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1390,Z6076,Z1390,Z1390⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z6804 u52 52),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3475,(R Z7578 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z649,(R Z5356 u90 90),Z649,Z649⟩,⟨(R u65 Z1698 65),(R Z6292 u55 55),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,Z6924,Z2602,Z2602⟩,⟨Z3732,(R Z7810 u52 52),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4194,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),Z5665,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1893,Z6512,Z1893,Z1893⟩,⟨(R u121 Z2960 121),(R Z7193 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4576 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),Z5958,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2078,(R Z6702 u52 52),Z2078,Z2078⟩,⟨Z3325,(R (R Z7419 u80 80) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z470 76),(R Z5193 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1487,Z6124,Z1487,Z1487⟩,⟨(R u63 Z2404 63),Z6833,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3566,Z7613,Z3566,Z3566⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z5393 u90 90) u117 117),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1749,(R Z6332 u80 80),Z1749,Z1749⟩,⟨Z2647,(R Z6969 u52 52),Z2647,Z2647⟩,⟨Z3775,(R (R Z7849 u52 52) u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4286 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1047,Z5712,Z1047,Z1047⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6550 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3022 57),(R Z7270 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4695 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1274 121),Z5996,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),Z6748,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3376,(R (R Z7486 u52 52) u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z5251,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u63 Z1566 63),Z6182,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6870 u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3620,(R Z7708 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z749 71),Z5447,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,Z6370,Z1765,Z1765⟩,⟨Z2695,(R Z7014 u52 52),Z2695,Z2695⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3873,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z854 65),Z5497,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,Z6426,Z1827,Z1827⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7079 u80 80),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4355 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,Z5772,Z1103,Z1103⟩,⟨(R u7 Z1992 7),(R Z6622 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7318 u52 52),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4955,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1369,(R Z6042 u80 80),Z1369,Z1369⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6785 u80 80),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3443,(R (R Z7529 u28 28) u52 52),Z3443,Z3443⟩⟩,⟨⟨Z620,(R Z5308 u117 117),Z620,Z620⟩,⟨(R u96 (R Z1655 u80 80) 96),Z6245,(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u121 Z2548 121),(R Z6897 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3692,(R (R Z7766 u28 28) u52 52),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4060 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5568 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1866 u108 108),Z6476,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7165 u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z287,Z4469,Z287,Z287⟩,⟨Z1129,(R Z5848 u117 117),Z1129,Z1129⟩,⟨(R u56 Z2042 56),(R Z6668 u52 52),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),Z7367,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5017 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z6092,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2310,(R Z6808 u28 28),Z2310,Z2310⟩,⟨Z3510,(R Z7588 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z653,(R Z5365 u90 90),Z653,Z653⟩,⟨Z1712,(R Z6300 u80 80),Z1712,Z1712⟩,⟨Z2610,(R Z6933 u80 80),Z2610,Z2610⟩,⟨Z3738,(R Z7821 u52 52),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4221,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z971 20),Z5670,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1919,(R Z6520 u108 108),Z1919,Z1919⟩,⟨(R u121 Z2964 121),(R Z7211 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4636 u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1175 71),Z5968,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2082 u120 120),(R (R Z6712 u52 52) u55 55),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3333,(R (R Z7442 u52 52) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z481 76),(R Z5200 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1497,(R Z6132 u28 28),Z1497,Z1497⟩,⟨Z2429,(R Z6843 u28 28),Z2429,Z2429⟩,⟨Z3574,(R Z7626 u55 55),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5399 u90 90) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1753,(R Z6340 u80 80),Z1753,Z1753⟩,⟨Z2655,Z6984,Z2655,Z2655⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4306 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,Z5730,Z1054,Z1054⟩,⟨Z1954,(R (R Z6562 u28 28) u52 52),Z1954,Z1954⟩,⟨(R u121 Z3046 121),(R Z7286 u55 55),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4713 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),Z6004,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2157 u46 46),Z6755,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3384,(R Z7491 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u107 Z538 107),Z5266,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u96 Z1580 96),Z6192,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6877 u55 55),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3641,(R (R Z7728 u52 52) u108 108),Z3641,Z3641⟩⟩,⟨⟨(R Z780 u12 12),Z5458,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1789 u43 43),Z6382,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7029 u52 52),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z866 20),Z5524,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1836,(R Z6434 u108 108),Z1836,Z1836⟩,⟨(R (R u56 (R (R (R Z2900 u52 52) u54 54) u55 55) 56) u64 64),(R Z7105 u52 52),(R (R u56 (R (R (R Z2900 u52 52) u54 54) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2900 u52 52) u54 54) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4363,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1113,Z5781,Z1113,Z1113⟩,⟨(R u71 Z2012 71),Z6632,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3199 126),(R Z7330 u52 52),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z386 u80 80),Z4967,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1374,Z6050,Z1374,Z1374⟩,⟨(R (R u107 Z2240 107) u108 108),Z6794,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3451,Z7547,Z3451,Z3451⟩⟩,⟨⟨Z628,(R Z5319 u90 90),Z628,Z628⟩,⟨Z1659,Z6260,Z1659,Z1659⟩,⟨(R (R Z2582 u52 52) u54 54),Z6903,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3710,(R Z7790 u55 55),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4084,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z922 20),Z5579,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1871,(R Z6492 u55 55),Z1871,Z1871⟩,⟨(R u121 Z2952 121),(R Z7173 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z291,(R Z4500 u117 117),Z291,Z291⟩,⟨(R u7 Z1141 7),Z5890,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2057,(R Z6681 u52 52),Z2057,Z2057⟩,⟨Z3317,(R Z7398 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z436,Z5036,Z436,Z436⟩,⟨Z1447,Z6102,Z1447,Z1447⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6816 u52 52),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3521,(R Z7592 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5374 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1729,(R (R Z6310 u28 28) u80 80),Z1729,Z1729⟩,⟨Z2629,(R (R Z6942 u80 80) u108 108),Z2629,Z2629⟩,⟨Z3754,(R (R Z7828 u52 52) u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4248,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5687,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R Z1923 u117 117),(R Z6529 u55 55),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7228 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4658 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u56 Z1198 56),Z5976,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6717,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3351,(R (R Z7459 u52 52) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z514 u12 12),Z5212,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u126 Z1535 126),Z6148,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2438 107),Z6857,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3591,(R Z7639 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5408 u90 90) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1757,Z6352,Z1757,Z1757⟩,⟨Z2659,(R Z6993 u28 28),Z2659,Z2659⟩,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4322,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1073 u117 117),(R Z5739 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1963,Z6572,Z1963,Z1963⟩,⟨(R u121 Z3059 121),(R (R Z7297 u28 28) u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4926,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6012,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2171,Z6765,Z2171,Z2171⟩,⟨Z3390,(R Z7502 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z586 76),(R Z5273 u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u96 Z1585 96),Z6208,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),Z6885,(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3647,(R (R Z7744 u28 28) u108 108),Z3647,Z3647⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z5467,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R u107 Z1796 107),(R Z6398 u55 55),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z7054,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z878 20),(R Z5538 u117 117),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1848,(R Z6446 u55 55),Z1848,Z1848⟩,⟨(R u57 Z2935 57),(R (R Z7135 u28 28) u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z261,Z4384,Z261,Z261⟩,⟨Z1119,(R Z5824 u117 117),Z1119,Z1119⟩,⟨(R u71 Z2019 71),Z6644,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3204 126),Z7346,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4977,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1381,Z6060,Z1381,Z1381⟩,⟨Z2256,Z6798,Z2256,Z2256⟩,⟨Z3469,(R Z7557 u108 108),Z3469,Z3469⟩⟩,⟨⟨Z641,(R (R Z5336 u90 90) u117 117),Z641,Z641⟩,⟨(R u65 Z1689 65),Z6274,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2592,Z6918,Z2592,Z2592⟩,⟨Z3725,Z7803,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z35,(R Z4108 u117 117),Z35,Z35⟩,⟨Z956,Z5658,Z956,Z956⟩,⟨Z1877,Z6504,Z1877,Z1877⟩,⟨(R u121 Z2956 121),Z7181,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z295,Z4548,Z295,Z295⟩,⟨(R u71 Z1161 71),Z5934,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2069,(R Z6688 u55 55),Z2069,Z2069⟩,⟨Z3321,(R Z7408 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z460,(R Z5043 u117 117),Z460,Z460⟩,⟨(R (R Z1472 u30 30) u61 61),Z6114,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2344 u110 110),(R Z6829 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3531,(R (R Z7596 u28 28) u55 55),Z3531,Z3531⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5380 u90 90),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1741,(R Z6320 u80 80),Z1741,Z1741⟩,⟨Z2642,(R Z6955 u108 108),Z2642,Z2642⟩,⟨Z3760,(R (R Z7845 u55 55) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4260 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1034,Z5696,Z1034,Z1034⟩,⟨Z1931,(R Z6538 u28 28),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7246 u52 52),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4667,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1235,Z5986,Z1235,Z1235⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6725,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3359,(R (R Z7466 u52 52) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z519 u43 43),Z5227,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u126 Z1546 126),Z6172,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2459,Z6864,Z2459,Z2459⟩,⟨Z3609,Z7679,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z742 71),Z5423,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1761,(R Z6362 u28 28),Z1761,Z1761⟩,⟨Z2663,Z7009,Z2663,Z2663⟩,Z3803⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4332,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1077,Z5761,Z1077,Z1077⟩,⟨(R Z1974 u110 110),(R Z6588 u108 108),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7305 u52 52) u80 80),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4935,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1353,(R Z6024 u52 52),Z1353,Z1353⟩,⟨(R (R Z2188 u108 108) u110 110),Z6770,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3420,(R Z7508 u108 108),Z3420,Z3420⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z5288 u117 117),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u96 Z1634 96),Z6224,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u57 Z2518 57),Z6889,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3663,(R (R Z7752 u28 28) u52 52),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z823 1),Z5482,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1808 107),Z6408,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2745 u55 55) u61 61),(R Z7064 u108 108),(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z5490 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,Z6420,Z1822,Z1822⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7074 u80 80),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z194,Z4350,Z194,Z194⟩,⟨(R (R Z1100 u30 30) u54 54),Z5768,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),Z6604,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3121 u108 108),Z7312,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4950 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1364 u28 28),Z6036,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2233 107),(R Z6779 u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3428,Z7516,Z3428,Z3428⟩⟩,⟨⟨Z609,(R Z5299 u117 117),Z609,Z609⟩,⟨(R u96 Z1650 96),(R Z6236 u80 80),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u121 Z2541 121),Z6894,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3677,(R (R Z7762 u28 28) u55 55),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3886,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5561,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1857,Z6464,Z1857,Z1857⟩,⟨(R u57 Z2945 57),Z7158,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z269,(R Z4406 u117 117),Z269,Z269⟩,⟨Z1126,(R Z5839 u117 117),Z1126,Z1126⟩,⟨Z2030,Z6656,Z2030,Z2030⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R Z7357 u28 28),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5008 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1391,Z6080,Z1391,Z1391⟩,⟨(R Z2268 u12 12),(R Z6805 u55 55),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3501,Z7581,Z3501,Z3501⟩⟩,⟨⟨Z650,(R (R Z5359 u90 90) u117 117),Z650,Z650⟩,⟨(R u65 Z1703 65),(R Z6294 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2605,(R Z6928 u108 108),Z2605,Z2605⟩,⟨Z3733,(R Z7812 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4196,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z967 u84 84),Z5666,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1899,Z6514,Z1899,Z1899⟩,⟨(R u121 Z2961 121),Z7203,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4582,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),Z5962,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2079 u120 120),(R Z6704 u52 52),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3326,(R (R Z7421 u52 52) u80 80),Z3326,Z3326⟩⟩,⟨⟨Z473,(R Z5196 u90 90),Z473,Z473⟩,⟨Z1490,Z6126,Z1490,Z1490⟩,⟨(R u63 Z2411 63),(R Z6835 u108 108),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3568,(R Z7614 u108 108),Z3568,Z3568⟩⟩,⟨⟨Z705,(R Z5395 u90 90),Z705,Z705⟩,⟨Z1750,(R (R Z6334 u80 80) u108 108),Z1750,Z1750⟩,⟨Z2649,(R Z6972 u28 28),Z2649,Z2649⟩,⟨Z3776,(R (R (R Z7851 u52 52) u55 55) u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z88,(R Z4290 u90 90),Z88,Z88⟩,⟨Z1049,(R Z5713 u117 117),Z1049,Z1049⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6552 u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7276 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z328 71),Z4702,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),Z5998,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,Z6750,Z2136,Z2136⟩,⟨Z3378,(R (R (R Z7488 u52 52) u55 55) u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z5254 u117 117),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u63 Z1568 63),Z6184,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6872 u52 52),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3632,(R Z7710 u52 52),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z751 71),(R Z5450 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1771,Z6374,Z1771,Z1771⟩,⟨Z2700,Z7016,Z2700,Z2700⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z5499 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1829,Z6428,Z1829,Z1829⟩,⟨(R (R Z2876 u120 120) u127 127),Z7090,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4356 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R Z5775 u117 117),Z1105,Z1105⟩,⟨(R u7 Z1995 7),(R Z6624 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7322 u28 28),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4959,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1370,(R Z6044 u80 80),Z1370,Z1370⟩,⟨(R (R u107 Z2237 107) u108 108),(R (R Z6789 u80 80) u108 108),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3445,Z7539,Z3445,Z3445⟩⟩,⟨⟨Z621,(R Z5315 u90 90),Z621,Z621⟩,⟨(R u96 (R Z1656 u80 80) 96),Z6248,(R u96 (R Z1656 u80 80) 96),(R u96 (R Z1656 u80 80) 96)⟩,⟨(R Z2556 u117 117),Z6898,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3696,(R (R Z7767 u28 28) u55 55),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4062,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z915 u90 90),Z5570,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1867,(R Z6480 u108 108),Z1867,Z1867⟩,⟨(R u121 Z2949 121),(R (R Z7168 u52 52) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z288,Z4474,Z288,Z288⟩,⟨(R u7 Z1132 7),Z5855,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2044 56),(R Z6672 u55 55),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3302 126),(R Z7379 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z428 65),Z5019,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1427 96),(R Z6094 u52 52),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6810,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3512,(R Z7589 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z654,(R Z5366 u90 90),Z654,Z654⟩,⟨Z1723,(R Z6304 u80 80),Z1723,Z1723⟩,⟨Z2611,(R (R Z6936 u28 28) u80 80),Z2611,Z2611⟩,⟨Z3739,(R Z7823 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4224,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z973 20),Z5680,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1920 u117 117),Z6524,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2965,(R Z7217 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u7 Z315 7),Z4644,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1177,(R Z5970 u80 80),Z1177,Z1177⟩,⟨Z2083,Z6713,Z2083,Z2083⟩,⟨Z3335,(R (R Z7444 u28 28) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z484,(R Z5201 u90 90),Z484,Z484⟩,⟨Z1498,Z6136,Z1498,Z1498⟩,⟨Z2431,(R (R Z6846 u28 28) u52 52),Z2431,Z2431⟩,⟨Z3575,(R (R Z7628 u52 52) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z714 7),(R Z5401 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1754,(R (R Z6342 u52 52) u80 80),Z1754,Z1754⟩,⟨Z2656,(R Z6988 u108 108),Z2656,Z2656⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4308 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1060,(R Z5734 u117 117),Z1060,Z1060⟩,⟨Z1956,(R (R Z6564 u28 28) u52 52),Z1956,Z1956⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7290 u52 52),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4716 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1282 u90 90),Z6006,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2159 u46 46),Z6757,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3385,Z7494,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z574 76),Z5269,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u96 Z1581 96),(R Z6196 u28 28),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R Z6879 u52 52) u108 108),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3642,(R (R Z7732 u52 52) u55 55),Z3642,Z3642⟩⟩,⟨⟨(R (R Z781 u12 12) u32 32),(R Z5460 u117 117),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨(R Z1790 u43 43),(R Z6386 u108 108),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7032 u52 52) u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3878,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z868 20),(R Z5528 u117 117),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R Z1844 u52 52),(R Z6436 u108 108),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64),(R Z7116 u52 52),(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4364,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R Z5784 u117 117),Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z6636,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3200 126),(R Z7333 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z387,Z4968,Z387,Z387⟩,⟨Z1375,Z6052,Z1375,Z1375⟩,⟨(R u107 Z2241 107),Z6795,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3454,(R Z7548 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z631,(R Z5320 u90 90),Z631,Z631⟩,⟨(R u1 Z1663 1),Z6264,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2585 u54 54),Z6905,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3712,Z7798,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4092,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z924 20),(R Z5582 u117 117),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1873,(R Z6494 u28 28),Z1873,Z1873⟩,⟨(R u121 Z2953 121),Z7174,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z292,Z4508,Z292,Z292⟩,⟨(R u7 Z1143 7),Z5910,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2058,(R Z6682 u52 52),Z2058,Z2058⟩,⟨Z3318,(R Z7400 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z440,Z5037,Z440,Z440⟩,⟨Z1461,Z6104,Z1461,Z1461⟩,⟨Z2334,(R Z6817 u55 55),Z2334,Z2334⟩,⟨Z3522,(R (R Z7593 u28 28) u108 108),Z3522,Z3522⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5375 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1734,(R (R Z6312 u28 28) u80 80),Z1734,Z1734⟩,⟨(R (R Z2634 u52 52) u55 55),(R (R Z6944 u52 52) u80 80),(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,⟨Z3756,(R (R Z7832 u52 52) u55 55),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4254 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R Z5689 u117 117),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z1924,(R Z6530 u55 55),Z1924,Z1924⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7236 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4660 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u96 Z1210 96),Z5978,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2115 121),Z6718,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3352,(R Z7463 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z5215,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u126 Z1536 126),(R Z6162 u52 52),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u107 Z2440 107),Z6858,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3593,(R Z7641 u52 52),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z722 7),(R Z5410 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,Z6356,Z1758,Z1758⟩,⟨Z2660,(R Z6995 u28 28),Z2660,Z2660⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4324,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1074 u117 117),Z5741,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1966,Z6576,Z1966,Z1966⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7298 u80 80),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4929,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1312 u28 28),(R Z6014 u108 108),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6767,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3412,Z7503,Z3412,Z3412⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5275,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1591,Z6212,Z1591,Z1591⟩,⟨Z2507,(R Z6886 u80 80),Z2507,Z2507⟩,⟨Z3651,(R (R Z7746 u28 28) u52 52),Z3651,Z3651⟩⟩,⟨⟨Z811,(R Z5469 u117 117),Z811,Z811⟩,⟨Z1797,(R Z6400 u55 55),Z1797,Z1797⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z7058 u28 28),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z879 20),Z5540,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1850,(R Z6448 u55 55),Z1850,Z1850⟩,⟨(R u57 Z2937 57),(R Z7143 u52 52),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z263,Z4390,Z263,Z263⟩,⟨Z1121,Z5826,Z1121,Z1121⟩,⟨(R u71 Z2021 71),(R Z6646 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3206 126),(R Z7349 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4995,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1384,(R Z6064 u28 28),Z1384,Z1384⟩,⟨Z2259,Z6799,Z2259,Z2259⟩,⟨Z3470,(R (R Z7566 u52 52) u55 55),Z3470,Z3470⟩⟩,⟨⟨Z644,(R Z5338 u90 90),Z644,Z644⟩,⟨(R u65 Z1692 65),Z6276,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,Z6919,Z2596,Z2596⟩,⟨Z3726,(R Z7804 u108 108),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4116,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,(R Z5659 u117 117),Z958,Z958⟩,⟨Z1879,Z6506,Z1879,Z1879⟩,⟨(R u121 Z2957 121),(R Z7184 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z296,Z4562,Z296,Z296⟩,⟨(R u71 Z1163 71),(R Z5950 u55 55),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2071,(R Z6690 u108 108),Z2071,Z2071⟩,⟨Z3322,(R (R Z7409 u52 52) u80 80),Z3322,Z3322⟩⟩,⟨⟨(R Z461 u12 12),Z5045,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1475,Z6116,Z1475,Z1475⟩,⟨(R Z2345 u110 110),Z6830,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3534,(R Z7603 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z5390 u90 90),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1743,(R Z6322 u80 80),Z1743,Z1743⟩,⟨Z2643,(R Z6957 u52 52),Z2643,Z2643⟩,⟨Z3762,(R Z7846 u52 52),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4266 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1038,Z5700,Z1038,Z1038⟩,⟨Z1937,(R Z6542 u28 28),Z1937,Z1937⟩,⟨Z3018,(R (R Z7255 u28 28) u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z324 71),Z4668,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1239 57),Z5988,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6727 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3372,(R (R Z7472 u52 52) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z522 76),Z5233,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1553,(R Z6176 u80 80),Z1553,Z1553⟩,⟨Z2461,(R Z6865 u108 108),Z2461,Z2461⟩,⟨Z3610,(R (R Z7695 u28 28) u52 52),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z745 71),(R Z5427 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1762,(R Z6364 u28 28),Z1762,Z1762⟩,⟨Z2664,Z7010,Z2664,Z2664⟩,Z3805⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4340,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1079,Z5762,Z1079,Z1079⟩,⟨(R Z1975 u110 110),Z6592,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7307,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4940 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1358,(R Z6026 u55 55),Z1358,Z1358⟩,⟨(R u107 Z2226 107),Z6772,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3422,(R Z7510 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),Z5290,(R (R (R u76 Z597 76) u80 80) u108 108),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,⟨(R u96 Z1637 96),(R Z6226 u52 52),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 Z2524 57),Z6890,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3666,(R Z7754 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z840 65),(R Z5484 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,(R Z6410 u28 28),Z1814,Z1814⟩,⟨(R u126 Z2815 126),(R Z7067 u55 55),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z5492,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1823,Z6422,Z1823,Z1823⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7077 u80 80),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4352,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5769,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R Z6614 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3123 u108 108),Z7313,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u71 Z361 71),Z4952,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1365 u28 28),Z6038,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2234 107),(R Z6780 u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3430,(R Z7518 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z615,Z5301,Z615,Z615⟩,⟨(R u96 (R Z1653 u80 80) 96),Z6240,(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨(R u121 Z2542 121),Z6895,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3689,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3907,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5562 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1860,Z6468,Z1860,Z1860⟩,⟨(R u57 Z2946 57),(R Z7162 u55 55),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z270,(R Z4408 u117 117),Z270,Z270⟩,⟨Z1127,Z5841,Z1127,Z1127⟩,⟨(R u56 Z2038 56),(R Z6660 u108 108),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R Z7358 u28 28) u108 108),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z5010,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1392,Z6081,Z1392,Z1392⟩,⟨Z2295,Z6806,Z2295,Z2295⟩,⟨Z3503,(R Z7584 u108 108),Z3503,Z3503⟩⟩,⟨⟨Z651,(R Z5361 u90 90),Z651,Z651⟩,⟨(R u65 Z1704 65),(R Z6296 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2607,(R Z6930 u52 52),Z2607,Z2607⟩,⟨Z3735,(R (R Z7813 u52 52) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4200,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z968 u84 84),Z5667,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1902,Z6516,Z1902,Z1902⟩,⟨(R u121 Z2962 121),Z7204,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4584,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),Z5964,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2080 u120 120),(R Z6708 u55 55),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3328,(R (R Z7422 u55 55) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z477 76),(R Z5197 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1495,Z6128,Z1495,Z1495⟩,⟨(R Z2423 u43 43),(R Z6837 u52 52),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3570,(R Z7616 u52 52),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z707 7),(R Z5397 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1751,(R (R Z6336 u80 80) u108 108),Z1751,Z1751⟩,⟨Z2651,(R Z6978 u108 108),Z2651,Z2651⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4294 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1050,Z5715,Z1050,Z1050⟩,⟨Z1951,(R (R Z6554 u28 28) u108 108),Z1951,Z1951⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7281 u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4703,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),Z6000,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2145,Z6751,Z2145,Z2145⟩,⟨Z3380,Z7489,Z3380,Z3380⟩⟩,⟨⟨(R u107 Z532 107),Z5256,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u63 Z1571 63),Z6188,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6874 u108 108),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3633,(R Z7714 u108 108),Z3633,Z3633⟩⟩,⟨⟨(R Z754 u80 80),Z5452,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1787 u43 43),Z6376,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2706,(R Z7020 u52 52),Z2706,Z2706⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,Z5501,Z859,Z859⟩,⟨Z1831,Z6430,Z1831,Z1831⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7097 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4361,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1106,Z5777,Z1106,Z1106⟩,⟨(R u71 Z2007 71),(R Z6626 u55 55),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3195 126),Z7325,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4962 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1372,Z6046,Z1372,Z1372⟩,⟨(R (R u107 Z2238 107) u108 108),(R (R Z6791 u52 52) u80 80),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3446,Z7540,Z3446,Z3446⟩⟩,⟨⟨Z623,(R Z5316 u90 90),Z623,Z623⟩,⟨(R u96 (R Z1657 u80 80) 96),Z6252,(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,⟨Z2560,(R Z6899 u52 52),Z2560,Z2560⟩,⟨Z3707,(R (R (R Z7768 u28 28) u52 52) u55 55),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4064,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5573 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1868 u108 108),Z6484,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u121 Z2950 121),(R Z7171 u55 55),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z289,Z4486,Z289,Z289⟩,⟨(R u7 Z1135 7),(R Z5858 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2047 56),Z6678,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 (R u96 Z3303 96) 126),(R Z7381 u52 52),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5032 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u76 Z1430 76),(R Z6098 u55 55),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6811,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3517,(R Z7590 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z657,(R (R Z5369 u90 90) u117 117),Z657,Z657⟩,⟨Z1724,(R Z6306 u80 80),Z1724,Z1724⟩,⟨Z2612,(R Z6937 u80 80),Z2612,Z2612⟩,⟨Z3750,(R Z7825 u52 52),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4230,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z976 20),(R Z5683 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1921 u117 117),(R Z6526 u52 52),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7223 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4650,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,(R Z5972 u80 80),Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z6715,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3339,(R (R Z7448 u28 28) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z491 u90 90),(R Z5206 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1499,Z6138,Z1499,Z1499⟩,⟨(R u107 Z2432 107),(R Z6854 u52 52),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3579,(R (R Z7632 u52 52) u55 55),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5404 u90 90) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,(R (R Z6348 u55 55) u80 80),Z1755,Z1755⟩,⟨Z2657,(R Z6990 u52 52),Z2657,Z2657⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4313,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1070,Z5736,Z1070,Z1070⟩,⟨Z1957,(R (R Z6566 u28 28) u55 55),Z1957,Z1957⟩,⟨(R u121 Z3048 121),(R Z7293 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4921 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1296,Z6008,Z1296,Z1296⟩,⟨(R Z2161 u46 46),(R Z6760 u108 108),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3386,(R Z7497 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z575 76),Z5270,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u96 Z1582 96),Z6200,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R Z6883 u52 52) u55 55),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3644,(R Z7742 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R Z782 u32 32),Z5462,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1791 u43 43),Z6392,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z7036 u52 52) u55 55),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3879,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z875 20),Z5530,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1845,Z6440,Z1845,Z1845⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7126 u52 52),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z247,Z4380,Z247,Z247⟩,⟨Z1115,(R Z5819 u117 117),Z1115,Z1115⟩,⟨(R u71 Z2016 71),(R Z6638 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3201 126),(R Z7339 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4971,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1376,Z6056,Z1376,Z1376⟩,⟨Z2253,(R Z6796 u28 28),Z2253,Z2253⟩,⟨Z3456,(R Z7550 u52 52),Z3456,Z3456⟩⟩,⟨⟨Z632,(R (R Z5323 u90 90) u117 117),Z632,Z632⟩,⟨(R u1 Z1666 1),Z6268,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6906,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3713,(R Z7799 u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4096,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z926 20),Z5653,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1874,Z6500,Z1874,Z1874⟩,⟨(R u121 Z2954 121),(R Z7178 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z293,Z4524,Z293,Z293⟩,⟨(R u7 Z1146 7),Z5918,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2061,(R Z6684 u52 52),Z2061,Z2061⟩,⟨Z3319,(R (R Z7401 u28 28) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z450,(R Z5038 u117 117),Z450,Z450⟩,⟨(R (R Z1469 u30 30) u61 61),Z6108,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2336,Z6818,Z2336,Z2336⟩,⟨Z3524,(R Z7594 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z683,(R Z5376 u90 90),Z683,Z683⟩,⟨Z1735,(R Z6316 u80 80),Z1735,Z1735⟩,⟨(R (R Z2635 u52 52) u55 55),(R Z6949 u28 28),(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,⟨Z3757,(R Z7835 u52 52),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4256 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,Z5691,Z1023,Z1023⟩,⟨Z1925,(R Z6532 u55 55),Z1925,Z1925⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7241,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4665,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u96 Z1222 96),Z5980,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2117 121),Z6719,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3353,(R (R Z7464 u80 80) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z5218 u117 117),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z6164 u52 52),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R Z2451 u127 127),(R Z6859 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3594,(R Z7646 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5413 u90 90) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1759,Z6358,Z1759,Z1759⟩,⟨Z2661,(R Z6996 u28 28),Z2661,Z2661⟩,Z3792⟩⟩,⟨⟨⟨Z141,Z4326,Z141,Z141⟩,⟨(R Z1075 u117 117),Z5745,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1971 u110 110),Z6580,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3071,(R Z7299 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z337 7),Z4931,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6020,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6768,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3413,Z7505,Z3413,Z3413⟩⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),Z5285,(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,⟨(R Z1605 u127 127),Z6216,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2509 57),Z6887,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3654,(R Z7749 u28 28),Z3654,Z3654⟩⟩,⟨⟨(R u1 Z814 1),Z5471,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1799 107),Z6404,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z7059,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,(R Z5547 u117 117),Z882,Z882⟩,⟨Z1851,Z6452,Z1851,Z1851⟩,⟨(R u57 Z2939 57),Z7147,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z266,Z4392,Z266,Z266⟩,⟨Z1123,(R Z5828 u117 117),Z1123,Z1123⟩,⟨(R u71 Z2022 71),(R Z6648 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3208 126),(R Z7351 u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4996,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1388,Z6068,Z1388,Z1388⟩,⟨(R (R Z2264 u12 12) u43 43),Z6800,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3471,(R Z7568 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z646,(R Z5353 u90 90),Z646,Z646⟩,⟨(R u65 Z1694 65),Z6284,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2598,(R Z6922 u28 28),Z2598,Z2598⟩,⟨Z3727,(R Z7808 u108 108),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4190 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z961,Z5661,Z961,Z961⟩,⟨Z1885,Z6508,Z1885,Z1885⟩,⟨(R u121 Z2958 121),Z7185,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z297,Z4564,Z297,Z297⟩,⟨(R u71 Z1165 71),Z5954,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2074,(R (R Z6694 u52 52) u108 108),Z2074,Z2074⟩,⟨Z3323,(R Z7412 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R Z462 u12 12),Z5049,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1479,Z6118,Z1479,Z1479⟩,⟨(R Z2346 u110 110),Z6831,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3563,Z7605,Z3563,Z3563⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z5391 u90 90),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1744,(R Z6328 u80 80),Z1744,Z1744⟩,⟨Z2645,(R Z6961 u28 28),Z2645,Z2645⟩,⟨Z3763,(R Z7847 u55 55),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4274 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,(R Z5703 u117 117),Z1044,Z1044⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6544 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7262,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z325 71),Z4686,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1242 57),(R Z5990 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6729 u52 52),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3373,(R (R Z7481 u52 52) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z5248,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1564,Z6178,Z1564,Z1564⟩,⟨Z2463,(R Z6867 u52 52),Z2463,Z2463⟩,⟨Z3611,(R Z7703 u52 52),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z746 71),Z5429,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1763,Z6366,Z1763,Z1763⟩,⟨Z2665,Z7011,Z2665,Z2665⟩,Z3806⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4342,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1082,Z5763,Z1082,Z1082⟩,⟨(R Z1976 u110 110),(R Z6596 u52 52),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7308,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4945 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1360,(R Z6028 u55 55),Z1360,Z1360⟩,⟨(R u107 Z2228 107),(R Z6775 u108 108),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3424,(R Z7512 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),Z5292,(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,⟨(R u96 Z1639 96),(R Z6228 u52 52),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u57 Z2525 57),(R Z6891 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3670,(R (R Z7757 u28 28) u52 52),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z843 65),Z5486,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R Z6412 u28 28),Z1818,Z1818⟩,⟨(R u126 Z2816 126),(R Z7068 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36564 ok36564)
