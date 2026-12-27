import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s36371 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441021) (lf 138004682850378) (lf 90117)) (node (lf 15235113123) (lf 136348770959466) (lf 118760409694240) (lf 15235113123)) (node (lf 927853687049044106) (lf 918828889097732140) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023603) (lf 125352782151780) (lf 2023603) (lf 2023603))) (node (node (lf 7379382255801213173892) (lf 1008892087498440732) (lf 7453277314084833198088) (lf 7379382255801213173892)) (node (lf 3288719399) (lf 83571340296216) (lf 8560289157077627813956) (lf 3288719399)) (node (lf 65427317907479) (lf 136347495596084) (lf 65427317907479) (lf 65427317907479)) (node (lf 69826975096895) (lf 1130507969470382092) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 11879456905) (lf 105557411659787) (lf 675621310113693716) (lf 11879456905)) (node (lf 1126004372998078634) (lf 102266124582956) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6913040483) (lf 8265123235300205346880) (lf 6913040483) (lf 6913040483)) (node (lf 3178785) (lf 134705744511002) (lf 3178785) (lf 3178785))) (node (node (lf 7969822186296669536392) (lf 1117002666804314123) (lf 7305649325995941199894) (lf 7969822186296669536392)) (node (lf 97926681079912863791333380) (lf 136353133035596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258185) (lf 9150621000632472748108) (lf 7047258185) (lf 7047258185)) (node (lf 3211601) (lf 1130507971483648042) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1138823) (lf 702645106632753163) (lf 7231754255613330292744) (lf 1138823)) (node (lf 6912598055) (lf 105563317338136) (lf 882806693175001126) (lf 6912598055)) (node (lf 130305886871693) (lf 981879283881033772) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523817079) (lf 675614719150833672) (lf 8523817079) (lf 8523817079))) (node (node (lf 95118293082253) (lf 12482723851) (lf 972886380290555912) (lf 95118293082253)) (node (lf 1450033) (lf 774704901304713244) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 1117015860944044084) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293443) (lf 137998641659924) (lf 3293443) (lf 3293443))) (node (node (lf 29139004465171) (lf 126452897726516) (lf 855765297221861396) (lf 29139004465171)) (node (lf 864796144299262110) (lf 13690830900) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 59930162520133) (lf 918844283602698312) (lf 59930162520133) (lf 59930162520133)) (node (lf 3195179) (lf 138002265882656) (lf 3195179) (lf 3195179))) (node (node (lf 10477894764999764770828) (lf 9328836692) (lf 972881983183503382) (lf 10477894764999764770828)) (node (lf 47834058006599) (lf 1032278) (lf 47834058006599) (lf 47834058006599)) (node (lf 13355992207901063725098) (lf 123152416637012) (lf 13355992207901063725098) (lf 13355992207901063725098)) (node (lf 3473755) (lf 118759067967536) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1409392645) (lf 83572212531224) (lf 6124994647185017716744) (lf 1409392645)) (node (lf 102815948431523) (lf 837753097467363352) (lf 972886382974910512) (lf 102815948431523)) (node (lf 13893198023) (lf 981886979388424244) (lf 13893198023) (lf 13893198023)) (node (lf 206716307144808) (lf 1130507969201946632) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 385055) (lf 1106006) (lf 6493920523659648335884) (lf 385055)) (node (lf 483379) (lf 8412553052910864777244) (lf 483379) (lf 483379)) (node (lf 15101305037) (lf 900822188511789114) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 134706147524628) (lf 3244301) (lf 3244301))) (node (node (lf 85771907383428) (lf 981886979388424203) (lf 855785094202769428) (lf 85771907383428)) (node (lf 1153027620231119024) (lf 123157785346106) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 57731273482279) (lf 8486529204579442917448) (lf 57731273482279) (lf 57731273482279)) (node (lf 3359031) (lf 1130514568150859812) (lf 3359031) (lf 3359031))) (node (node (lf 2080595991) (lf 123151745466379) (lf 101166210138138) (lf 2080595991)) (node (lf 40136939708425) (lf 15435907174) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307430383788) (lf 123152416637014) (lf 130307430383788) (lf 130307430383788)) (node (lf 3408231) (lf 1130511271360757822) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1105927) (lf 85765396856843) (lf 101164196823048) (lf 1105927)) (node (lf 97318390292621) (lf 1026904284635758616) (lf 118760544862278) (lf 97318390292621)) (node (lf 5839167571) (lf 109958276907060) (lf 5839167571) (lf 5839167571)) (node (lf 1007707) (lf 1130531058946473992) (lf 1007707) (lf 1007707))) (node (node (lf 1695903) (lf 1032203) (lf 882782497342177292) (lf 1695903)) (node (lf 1396180759026647062) (lf 1008892084881113116) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 123160269373598) (lf 1116994970625966138) (lf 123160269373598) (lf 123160269373598)) (node (lf 3227927) (lf 138003206029334) (lf 3227927) (lf 3227927))) (node (node (lf 1261025489527685140) (lf 1008911876090232843) (lf 972888580119150612) (lf 1261025489527685140)) (node (lf 14161600707) (lf 12885934144) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941351) (lf 1026932871938097228) (lf 135805726941351) (lf 135805726941351)) (node (lf 3547567) (lf 1130507971215212582) (lf 3547567) (lf 3547567))) (node (node (lf 87046201075363972919820312) (lf 1026943869403299936) (lf 1044925280483049504) (lf 87046201075363972919820312)) (node (lf 128106595131529) (lf 94566456131628) (lf 128106595131529) (lf 128106595131529)) (node (lf 974931) (lf 1026940570264436826) (lf 974931) (lf 974931)) (node (lf 3424627) (lf 1103509465208782916) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 155659) (lf 3359103) (lf 16846274776) (lf 155659)) (node (lf 55528894275619) (lf 85772107743256) (lf 118760812396576) (lf 55528894275619)) (node (lf 1679437) (lf 1035922479140995116) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 134701181263908) (lf 1859795) (lf 1859795))) (node (node (lf 106507) (lf 85769020735499) (lf 909828288926007304) (lf 106507)) (node (lf 4228243495) (lf 105563585773596) (lf 999917877820375110) (lf 4228243495)) (node (lf 12618104419007622332438) (lf 125351037157428) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1720444884831944766) (lf 1130514566540247052) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 1812111379) (lf 112159514787892) (lf 7305586274501646270484) (lf 1812111379)) (node (lf 1564735) (lf 11543412780) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 8486511185782886891584) (lf 7181492323) (lf 7181492323)) (node (lf 3326241) (lf 137999715434528) (lf 3326241) (lf 3326241))) (node (node (lf 50031738724379) (lf 112159514853452) (lf 7305658333195195957270) (lf 50031738724379)) (node (lf 125907840344261) (lf 15033172052) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608659657) (lf 1117004866230616140) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391829) (lf 1103509463463952426) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1204363) (lf 774702701744422923) (lf 6124985639985762959368) (lf 1204363)) (node (lf 1035923583015338118) (lf 10201251864) (lf 999900283486847014) (lf 1035923583015338118)) (node (lf 990904631520952460) (lf 1008900881645305900) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523800679) (lf 137997836353544) (lf 8523800679) (lf 8523800679))) (node (node (lf 112710479093893) (lf 12885426187) (lf 8191264170624869285896) (lf 112710479093893)) (node (lf 106114751783085) (lf 864776894657495068) (lf 106114751783085) (lf 106114751783085)) (node (lf 12765696388194831515674) (lf 126452293746740) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3449251) (lf 1130494775867523092) (lf 3449251) (lf 3449251))) (node (node (lf 46732801155093) (lf 136348770959412) (lf 1044916484389994516) (lf 46732801155093)) (node (lf 105565935485086) (lf 15033172020) (lf 105565935485086) (lf 105565935485086)) (node (lf 107598678076771388835266596) (lf 1117002666804412488) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457325) (lf 134705744511008) (lf 3457325) (lf 3457325))) (node (node (lf 1279039888305586188) (lf 125351037141003) (lf 972886381230080022) (lf 1279039888305586188)) (node (lf 98531217785703672605851654) (lf 14630600794) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742821) (lf 125352782102612) (lf 7315742821) (lf 7315742821)) (node (lf 3318163) (lf 138004682637360) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 981868287690473483) (lf 7305586267904576503816) (lf 4630683653)) (node (lf 837764100167843978) (lf 83571339853848) (lf 891817192172601406) (lf 837764100167843978)) (node (lf 16040714439) (lf 105558753935412) (lf 16040714439) (lf 16040714439)) (node (lf 141303956185305) (lf 1103490769484300296) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1187979) (lf 15033524320) (lf 7305577262904345001996) (lf 1187979)) (node (lf 12550824083) (lf 8043645193033766928412) (lf 12550824083) (lf 12550824083)) (node (lf 53332690034775) (lf 1026922976333430842) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211535) (lf 1103472078725873686) (lf 3211535) (lf 3211535))) (node (node (lf 84023517438318590189256710) (lf 1026922976333217803) (lf 999900282278887444) (lf 84023517438318590189256710)) (node (lf 1597507) (lf 136351925076026) (lf 1597507) (lf 1597507)) (node (lf 13208400238713586335814) (lf 1117002666804592712) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3391803) (lf 1130525563267301412) (lf 3391803) (lf 3391803))) (node (node (lf 6375596055) (lf 136348502523990) (lf 891809487940616218) (lf 6375596055)) (node (lf 7047028805) (lf 1032298) (lf 7047028805) (lf 7047028805)) (node (lf 131407076245678) (lf 1117018059967332438) (lf 131407076245678) (lf 131407076245678)) (node (lf 3391851) (lf 134704671473726) (lf 3391851) (lf 3391851)))) (node (node (node (lf 581639) (lf 864776894657298443) (lf 118756382867464) (lf 581639)) (node (lf 130303739125901) (lf 981868287690981400) (lf 1044946176573243466) (lf 130303739125901)) (node (lf 14698569923) (lf 112155958018100) (lf 14698569923) (lf 14698569923)) (node (lf 1007725) (lf 1103463281961631756) (lf 1007725) (lf 1007725))) (node (node (lf 1140957193) (lf 94567328809004) (lf 999876089398640652) (lf 1140957193)) (node (lf 136352328261784) (lf 8265123215508996046876) (lf 136352328261784) (lf 136352328261784)) (node (lf 1843297) (lf 8265060184905422045248) (lf 1843297) (lf 1843297)) (node (lf 3490073) (lf 16844587034) (lf 3490073) (lf 3490073))) (node (node (lf 101715094462613) (lf 105561572507659) (lf 82465519779862) (lf 101715094462613)) (node (lf 1613893) (lf 123158724870216) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 8265123241897275113548) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342661) (lf 1130512369261789222) (lf 3342661) (lf 3342661))) (node (node (lf 1335331) (lf 123152416636939) (lf 891806189405683744) (lf 1335331)) (node (lf 1044945627757707400) (lf 837764097147093036) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1007667) (lf 1117012562812010586) (lf 1007667) (lf 1007667)) (node (lf 3375481) (lf 1130514570432561222) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548883) (lf 3473791) (lf 134706148212840) (lf 548883)) (node (lf 10773348923200854310916) (lf 8043483061248158040088) (lf 972874287541518372) (lf 10773348923200854310916)) (node (lf 7315497029) (lf 981879282807259180) (lf 7315497029) (lf 7315497029)) (node (lf 2007157) (lf 16443441275) (lf 2007157) (lf 2007157))) (node (node (lf 1155211) (lf 11543085063) (lf 130854232850440) (lf 1155211)) (node (lf 16040468655) (lf 10469687324) (lf 1071984267951407174) (lf 16040468655)) (node (lf 136903761928345) (lf 8456421428) (lf 136903761928345) (lf 136903761928345)) (node (lf 141303889002688) (lf 134706147459084) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 5570256915) (lf 9060401204) (lf 747678904554307604) (lf 5570256915)) (node (lf 8523358271) (lf 125355869110316) (lf 8523358271) (lf 8523358271)) (node (lf 15504023779) (lf 1026926276613275712) (lf 15504023779) (lf 15504023779)) (node (lf 3309861) (lf 138000520839200) (lf 3309861) (lf 3309861))) (node (node (lf 85232590831888008332066826) (lf 981896878281670732) (lf 972874286601994262) (lf 85232590831888008332066826)) (node (lf 1026932878649893058) (lf 16643981396) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 128108541542600) (lf 7114244180) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539285) (lf 101166881923120) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597587) (lf 837753102903230488) (lf 7231790284410349322248) (lf 1597587)) (node (lf 1400875) (lf 126454038577176) (lf 1071961176327831594) (lf 1400875)) (node (lf 1062970472097415308) (lf 9150611975841031946284) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 974951) (lf 1130494775062216712) (lf 974951) (lf 974951))) (node (node (lf 7526974222789667537028) (lf 13422911560) (lf 130856380334088) (lf 7526974222789667537028)) (node (lf 97318457409680) (lf 1026906483658752028) (lf 97318457409680) (lf 97318457409680)) (node (lf 9224371956933029675210) (lf 7379562422871689527354) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178761) (lf 134702523645972) (lf 3178761) (lf 3178761))) (node (node (lf 83418980732527781374738436) (lf 864793392365174842) (lf 7453223277486374420500) (lf 83418980732527781374738436)) (node (lf 175926223028272) (lf 16643981364) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108474179749) (lf 109959619199048) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244337) (lf 1103478676735262756) (lf 3244337) (lf 3244337))) (node (node (lf 14765236364) (lf 9329000532) (lf 1044953870872936470) (lf 14765236364)) (node (lf 927851487757353094) (lf 126458870415456) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 893005) (lf 8456585300) (lf 893005) (lf 893005)) (node (lf 3490145) (lf 14497022069) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074084997) (lf 1008889888743620632) (lf 747672307484540936) (lf 11074084997)) (node (lf 26941055131661) (lf 864774696976515096) (lf 130854635896894) (lf 26941055131661)) (node (lf 794703) (lf 1026926274868150324) (lf 794703) (lf 794703)) (node (lf 9445854497302812360920) (lf 1103492968507588616) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1695889) (lf 15435874315) (lf 8559955859918876213260) (lf 1695889)) (node (lf 1387172460461588500) (lf 8043699236229295472668) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 69825364451415) (lf 1008908577555529786) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326223) (lf 1103478675795738646) (lf 3326223) (lf 3326223))) (node (node (lf 83573018345606) (lf 918839882200645643) (lf 7305793440084505690132) (lf 83573018345606)) (node (lf 6644342851) (lf 12885590080) (lf 6644342851) (lf 6644342851)) (node (lf 131407277777095) (lf 981896874993287244) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522875) (lf 1103475378334548006) (lf 3522875) (lf 3522875))) (node (node (lf 14966841503) (lf 1008926169741606923) (lf 122058139484186) (lf 14966841503)) (node (lf 119310502125765) (lf 918828887084269612) (lf 119310502125765) (lf 119310502125765)) (node (lf 892977) (lf 8456585302) (lf 892977) (lf 892977)) (node (lf 3539307) (lf 1044939575007182910) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1630343) (lf 85770967351324) (lf 8560027915313891016712) (lf 1630343)) (node (lf 130303739076749) (lf 83571340132376) (lf 1044957171689521246) (lf 130303739076749)) (node (lf 1531287650685304900) (lf 112157300195380) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2056413) (lf 137998104739852) (lf 2056413) (lf 2056413))) (node (node (lf 2214731785) (lf 1026915282369413164) (lf 891789696731185164) (lf 2214731785)) (node (lf 1531963) (lf 1008892086894460956) (lf 1531963) (lf 1531963)) (node (lf 141302345490649) (lf 1008911876090396736) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244315) (lf 138000118136858) (lf 3244315) (lf 3244315))) (node (node (lf 119309428007063) (lf 981894675969933323) (lf 118757322342422) (lf 119309428007063)) (node (lf 55530505150531) (lf 136352864600136) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076870067985174806694) (lf 981896877409255500) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260743) (lf 138003206160422) (lf 3260743) (lf 3260743))) (node (node (lf 6644097059) (lf 1117015860944044043) (lf 107764488110112) (lf 6644097059)) (node (lf 58829979639883) (lf 9150449846254446313516) (lf 58829979639883) (lf 58829979639883)) (node (lf 111830139851395718072385586) (lf 1035951066711900256) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3473785) (lf 1103509465343000646) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138821) (lf 1105931) (lf 630578716367486984) (lf 1138821)) (node (lf 125355869642914) (lf 702645113209454616) (lf 8560172045895129923620) (lf 125355869642914)) (node (lf 121509793849541) (lf 94566456410156) (lf 121509793849541) (lf 121509793849541)) (node (lf 958517) (lf 1103463281693196296) (lf 958517) (lf 958517))) (node (node (lf 42334217805837) (lf 425991) (lf 972885280778911752) (lf 42334217805837)) (node (lf 12819226791) (lf 126454307012636) (lf 12819226791) (lf 12819226791)) (node (lf 136354006106264) (lf 119853881704500) (lf 136354006106264) (lf 136354006106264)) (node (lf 3219847) (lf 81372115058708) (lf 3219847) (lf 3219847))) (node (node (lf 12013723795) (lf 119856096297012) (lf 118757188124692) (lf 12013723795)) (node (lf 8523341871) (lf 11543756844) (lf 8523341871) (lf 8523341871)) (node (lf 15504007331) (lf 8043699260418551283784) (lf 15504007331) (lf 15504007331)) (node (lf 3260711) (lf 108859503460384) (lf 3260711) (lf 3260711))) (node (node (lf 18143888236565) (lf 112157300195339) (lf 118759605059606) (lf 18143888236565)) (node (lf 1026932878448541828) (lf 15301640278) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 59930564976683) (lf 1026940568519524436) (lf 59930564976683) (lf 59930564976683)) (node (lf 3490135) (lf 1130512369932877872) (lf 3490135) (lf 3490135)))) (node (node (node (lf 872488965) (lf 918817891967762443) (lf 8559955857719852957704) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 774702702281457688) (lf 1044936280431722544) (lf 90067113590792198824411146)) (node (lf 778319) (lf 94566456573996) (lf 778319) (lf 778319)) (node (lf 2039929) (lf 134702523547656) (lf 2039929) (lf 2039929))) (node (node (lf 253969) (lf 13691347020) (lf 666609712812425228) (lf 253969)) (node (lf 434227) (lf 7084387479601361141788) (lf 434227) (lf 434227)) (node (lf 1126021967331868874) (lf 8265006138411358617658) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293449) (lf 134704671129620) (lf 3293449) (lf 3293449))) (node (node (lf 702645114753925252) (lf 102260219002891) (lf 7305658332095684329492) (lf 702645114753925252)) (node (lf 141300197744825) (lf 112162668904506) (lf 141300197744825) (lf 141300197744825)) (node (lf 9003074083391570215076) (lf 981894678385999944) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424565) (lf 1130511269615927332) (lf 3424565) (lf 3424565))) (node (node (lf 2214846491) (lf 119855827861590) (lf 12348293146) (lf 2214846491)) (node (lf 1035941177349128326) (lf 126459138850916) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315497005) (lf 119853881704534) (lf 7315497005) (lf 7315497005)) (node (lf 3424613) (lf 134705074077790) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221601413) (lf 10469212171) (lf 1044909887320178696) (lf 13221601413)) (node (lf 11068532859376786292748) (lf 918817892505059352) (lf 999906881764573252) (lf 11068532859376786292748)) (node (lf 794697) (lf 918844280247222324) (lf 794697) (lf 794697)) (node (lf 9445854496202495295672) (lf 138003205914632) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1302663) (lf 16644104312) (lf 747674506507796492) (lf 1302663)) (node (lf 7986470935) (lf 1026906483659014172) (lf 7986470935) (lf 7986470935)) (node (lf 123710025195727) (lf 981886981804605498) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277077) (lf 1103490770423824406) (lf 3277077) (lf 3277077))) (node (node (lf 18143619768341) (lf 105562176667712) (lf 7453376399873705295892) (lf 18143619768341)) (node (lf 13624713411) (lf 125357211287616) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526599) (lf 1117004865827668044) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440961) (lf 101166210785318) (lf 3440961) (lf 3440961))) (node (node (lf 53330676293661) (lf 119856096428122) (lf 909835981346619418) (lf 53330676293661)) (node (lf 119310502125705) (lf 1008900880973856812) (lf 119310502125705) (lf 119310502125705)) (node (lf 958563) (lf 9150593986731289870426) (lf 958563) (lf 958563)) (node (lf 3457393) (lf 1130512371275055172) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9740205138888510980100) (lf 85767678558219) (lf 972868788104249352) (lf 9740205138888510980100)) (node (lf 1062944631225090188) (lf 8486511163792654336024) (lf 972886384317087812) (lf 1062944631225090188)) (node (lf 52232641470535) (lf 123151745450036) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007277) (lf 1130494775330652172) (lf 2007277) (lf 2007277))) (node (node (lf 270353) (lf 1116987274916986924) (lf 1044936278015803404) (lf 270353)) (node (lf 11585104751532957909018) (lf 1035913684658733084) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140752589668572) (lf 981890277923536960) (lf 140752589668572) (lf 140752589668572)) (node (lf 3440925) (lf 134703462531098) (lf 3440925) (lf 3440925))) (node (node (lf 119309428007049) (lf 1026930672914726923) (lf 118757322391574) (lf 119309428007049)) (node (lf 55531042054213) (lf 119860458373196) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273498697) (lf 1026932872340865100) (lf 57731273498697) (lf 57731273498697)) (node (lf 3195211) (lf 134706147672102) (lf 3195211) (lf 3195211))) (node (node (lf 11476983971) (lf 125352782102535) (lf 127555697704992) (lf 11476983971)) (node (lf 120410416455883) (lf 9150485875051465343020) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007219) (lf 1117015861346893920) (lf 2007219) (lf 2007219)) (node (lf 3219847) (lf 1103503968053215306) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3473789) (lf 134705074339934) (lf 155653)) (node (lf 8338730055520019054755) (lf 8456585227) (lf 1044942872669356064) (lf 8338730055520019054755)) (node (lf 981897982156300426) (lf 9150503889449974857772) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056419) (lf 1117018060370149476) (lf 2056419) (lf 2056419))) (node (node (lf 900799099506311300) (lf 1008892084880637963) (lf 855785093397463048) (lf 900799099506311300)) (node (lf 4228259887) (lf 1116976278928293912) (lf 1071978770258968644) (lf 4228259887)) (node (lf 65426780905495) (lf 8456405044) (lf 65426780905495) (lf 65426780905495)) (node (lf 1720444884832141406) (lf 1130511268005314572) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 96766755176584) (lf 105562444922932) (lf 6272568606372032331796) (lf 96766755176584)) (node (lf 137451705688242) (lf 105564659515436) (lf 137451705688242) (lf 137451705688242)) (node (lf 7181475939) (lf 8412697187890150195264) (lf 7181475939) (lf 7181475939)) (node (lf 3211553) (lf 138004279394330) (lf 3211553) (lf 3211553))) (node (node (lf 972878684850667656) (lf 109960223506504) (lf 972867689532129302) (lf 972878684850667656)) (node (lf 97926681115941660810297348) (lf 13691240524) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500738633) (lf 1035940072937799756) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244369) (lf 1130512369530224682) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1204359) (lf 702645114081869848) (lf 7305541231908302716936) (lf 1204359)) (node (lf 10847144907794593103878) (lf 109961363914776) (lf 891813892429758502) (lf 10847144907794593103878)) (node (lf 121509793800333) (lf 9150566939844758159404) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147495) (lf 1130485978969063432) (lf 8121147495) (lf 8121147495))) (node (node (lf 112710479126669) (lf 12483387450) (lf 8191246156226359771144) (lf 112710479126669)) (node (lf 4362477615) (lf 774704903452196892) (lf 4362477615) (lf 4362477615)) (node (lf 12765696389844703002698) (lf 123153758814260) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3318163) (lf 1103472078591655956) (lf 3318163) (lf 3318163))) (node (node (lf 46732801122323) (lf 9060565044) (lf 891794094777696276) (lf 46732801122323)) (node (lf 105565935583406) (lf 688180) (lf 105565935583406) (lf 105565935583406)) (node (lf 57731139018789) (lf 1026930672914825288) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309867) (lf 16443441184) (lf 3309867) (lf 3309867))) (node (node (lf 1279039888305635348) (lf 119852807913483) (lf 7305793441184017317910) (lf 1279039888305635348)) (node (lf 56630687899719) (lf 123159932829786) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288167125515646877738) (lf 1117015860944044116) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3490139) (lf 1130525564072607792) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483134469) (lf 83571944112152) (lf 6493929528659879837704) (lf 2483134469)) (node (lf 102816082649251) (lf 1026904284635496472) (lf 130856380661808) (lf 102816082649251)) (node (lf 14966972619) (lf 102263037575220) (lf 14966972619) (lf 14966972619)) (node (lf 141303956300009) (lf 1103489669972656136) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 647199) (lf 14630871130) (lf 828743704692031500) (lf 647199)) (node (lf 417827) (lf 837755299711893532) (lf 417827) (lf 417827)) (node (lf 15101304989) (lf 8043699252721969889338) (lf 15101304989) (lf 15101304989)) (node (lf 3260685) (lf 138004682407956) (lf 3260685) (lf 3260685))) (node (node (lf 85772108734596) (lf 981886982677020730) (lf 882806691967041556) (lf 85772108734596)) (node (lf 140750441922744) (lf 125356808634426) (lf 140750441922744) (lf 140750441922744)) (node (lf 57731273252903) (lf 9150611991234194735176) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408183) (lf 134704671260708) (lf 3408183) (lf 3408183))) (node (node (lf 4228112411) (lf 123154631229526) (lf 891803990382395418) (lf 4228112411)) (node (lf 7047028807) (lf 136354877866086) (lf 7047028807) (lf 7047028807)) (node (lf 16040902862) (lf 1117015860944044118) (lf 16040902862) (lf 16040902862)) (node (lf 3424615) (lf 1103490773108179006) (lf 3424615) (lf 3424615)))) (node (node (node (lf 73735) (lf 85771235524636) (lf 882780298318970888) (lf 73735)) (node (lf 130304007577771) (lf 1035911484024717336) (lf 999907981276201030) (lf 130304007577771)) (node (lf 6107603027) (lf 1117002666804314164) (lf 6107603027) (lf 6107603027)) (node (lf 1007675) (lf 134706147426312) (lf 1007675) (lf 1007675))) (node (node (lf 1695919) (lf 1138814) (lf 891789696731136012) (lf 1695919)) (node (lf 136902151184537) (lf 1026906483659030556) (lf 136902151184537) (lf 136902151184537)) (node (lf 1008928926708908190) (lf 7527172407557188288576) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277079) (lf 1130525562327777302) (lf 3277079) (lf 3277079))) (node (node (lf 1261021641035644936) (lf 1026926274868150283) (lf 999917874464931860) (lf 1261021641035644936)) (node (lf 15235342531) (lf 112163608428616) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 112157300277324) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178821) (lf 1103489671985922086) (lf 3178821) (lf 3178821))) (node (node (lf 87046201075363972919820304) (lf 1026943867054456843) (lf 101166210138144) (lf 87046201075363972919820304)) (node (lf 128107668906121) (lf 7084387488397454164012) (lf 128107668906121) (lf 128107668906121)) (node (lf 974899) (lf 1035947768177016922) (lf 974899) (lf 974899)) (node (lf 3473779) (lf 1130531062973005892) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 286731) (lf 3383707) (lf 1103509466953613406) (lf 286731)) (node (lf 29140078338053) (lf 6346382606463792283672) (lf 122060286967840) (lf 29140078338053)) (node (lf 5167996997) (lf 94565114216492) (lf 5167996997) (lf 5167996997)) (node (lf 1859763) (lf 134701986570288) (lf 1859763) (lf 1859763))) (node (node (lf 221195) (lf 1116978478555529244) (lf 118759604944904) (lf 221195)) (node (lf 11879702699) (lf 109961632350236) (lf 1044953874094161990) (lf 11879702699)) (node (lf 136904298930377) (lf 126450683002932) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249018081) (lf 134704671064076) (lf 17249018081) (lf 17249018081))) (node (node (lf 5570207763) (lf 9060384820) (lf 972859992816402452) (lf 5570207763)) (node (lf 4362592315) (lf 11543429164) (lf 4362592315) (lf 4362592315)) (node (lf 6913024067) (lf 1008911876761583680) (lf 6913024067) (lf 6913024067)) (node (lf 3178789) (lf 137999849668640) (lf 3178789) (lf 3178789))) (node (node (lf 50031738740763) (lf 112155958018059) (lf 972868789043773462) (lf 50031738740763)) (node (lf 112713432342661) (lf 15301640276) (lf 112713432342661) (lf 112713432342661)) (node (lf 136904835915977) (lf 119852807929940) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424597) (lf 1130531061228175402) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335435) (lf 83571943833624) (lf 6493920521460625080328) (lf 1335435)) (node (lf 126455045701766) (lf 119856968712216) (lf 1044936279760633894) (lf 126455045701766)) (node (lf 1062962225558880396) (lf 9150593961442522431532) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523800663) (lf 1103472077786349576) (lf 8523800663) (lf 8523800663))) (node (node (lf 112711552835717) (lf 12886040640) (lf 8560199052099731406856) (lf 112711552835717)) (node (lf 106114751766673) (lf 85767544537116) (lf 106114751766673) (lf 106114751766673)) (node (lf 104576584825607806998102042) (lf 136347495776308) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3482023) (lf 1130496974890811412) (lf 3482023) (lf 3482023))) (node (node (lf 46732801187861) (lf 8456142859) (lf 130851816079380) (lf 46732801187861)) (node (lf 105015844126878) (lf 15301640244) (lf 105015844126878) (lf 105015844126878)) (node (lf 107598678076773038304034852) (lf 981894675970048072) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3522861) (lf 16846274592) (lf 3522861) (lf 3522861))) (node (node (lf 121506572181645) (lf 126452897726548) (lf 8560181045397803286550) (lf 121506572181645)) (node (lf 98531217821735768226848774) (lf 136354072559706) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315742797) (lf 126450951569492) (lf 7315742797) (lf 7315742797)) (node (lf 3375457) (lf 134702926594110) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630814725) (lf 981868290979348504) (lf 972859992011096072) (lf 4630814725)) (node (lf 837765199679471754) (lf 837753099212242968) (lf 118760007991358) (lf 837765199679471754)) (node (lf 16040845519) (lf 105558888153140) (lf 16040845519) (lf 16040845519)) (node (lf 141303956185273) (lf 891787501265010696) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1187975) (lf 15301927012) (lf 7453151215494289850380) (lf 1187975)) (node (lf 1387172460461703204) (lf 864776898818342940) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 69825498701915) (lf 1035930175722389562) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244303) (lf 1130493676490096662) (lf 3244303) (lf 3244303))) (node (node (lf 87421443301523) (lf 102261695397899) (lf 1044936278552674324) (lf 87421443301523)) (node (lf 4765294659) (lf 12483280954) (lf 4765294659) (lf 4765294659)) (node (lf 13208400238713586335782) (lf 109959619362888) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3440955) (lf 1103509463061299236) (lf 3440955) (lf 3440955))) (node (node (lf 6375858207) (lf 9060728918) (lf 104465953177626) (lf 6375858207)) (node (lf 4899512329) (lf 16644030584) (lf 4899512329) (lf 4899512329)) (node (lf 131407076245678) (lf 125352782102614) (lf 131407076245678) (lf 131407076245678)) (node (lf 3441003) (lf 138003206357054) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1122439) (lf 900805692213133323) (lf 1044909887320227848) (lf 1122439)) (node (lf 97318390243469) (lf 1008889885857857560) (lf 122060287705182) (lf 97318390243469)) (node (lf 14698569875) (lf 981896874993221684) (lf 14698569875) (lf 14698569875)) (node (lf 208915397509228) (lf 666609718919331852) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 2214731789) (lf 94563771711499) (lf 765688905285763084) (lf 2214731789)) (node (lf 16644513944) (lf 981870487788011548) (lf 16644513944) (lf 16644513944)) (node (lf 6510338081) (lf 8412634137495366893632) (lf 6510338081) (lf 6510338081)) (node (lf 3522841) (lf 134701180551194) (lf 3522841) (lf 3522841))) (node (node (lf 119307280507029) (lf 918844280247222283) (lf 747680004065935382) (lf 119307280507029)) (node (lf 42336097181763) (lf 125357748158536) (lf 42336097181763) (lf 42336097181763)) (node (lf 8781695141208057757862) (lf 8486484170782192386124) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162439) (lf 1103492970520854566) (lf 3162439) (lf 3162439))) (node (node (lf 2617548835) (lf 123154631311456) (lf 891809487940616224) (lf 2617548835)) (node (lf 1044953874296258696) (lf 864785692227010604) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 811091) (lf 1026943867457142880) (lf 811091) (lf 811091)) (node (lf 3408249) (lf 134704671539270) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548899) (lf 3506559) (lf 138004683096168) (lf 548899)) (node (lf 125905692565667) (lf 8412417942723020161048) (lf 882806693040783396) (lf 125905692565667)) (node (lf 5167947789) (lf 1035922479141011500) (lf 5167947789) (lf 5167947789)) (node (lf 991349) (lf 16846274677) (lf 991349) (lf 991349))) (node (node (lf 1400971) (lf 11543830572) (lf 972881982243979272) (lf 1400971)) (node (lf 11745452199) (lf 119857237147676) (lf 130856380874826) (lf 11745452199)) (node (lf 136354476007624) (lf 1008926169741606964) (lf 136354476007624) (lf 136354476007624)) (node (lf 3162371) (lf 138004682342412) (lf 3162371) (lf 3162371))) (node (node (lf 10134659219) (lf 5771788299) (lf 765693303332225044) (lf 10134659219)) (node (lf 4228341807) (lf 126455380754476) (lf 4228341807) (lf 4228341807)) (node (lf 15369789635) (lf 1116998268758081600) (lf 15369789635) (lf 15369789635)) (node (lf 3162407) (lf 16443179040) (lf 3162407) (lf 3162407))) (node (node (lf 85232590957989897477251082) (lf 1008918473160097803) (lf 855785094336987158) (lf 85232590957989897477251082)) (node (lf 918844288368394372) (lf 1032276) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1117020816129425608) (lf 136347495612500) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359063) (lf 1130507971886301232) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597603) (lf 864774700667502616) (lf 7305577260705321746440) (lf 1597603)) (node (lf 58827831877675) (lf 10201415704) (lf 130856380612650) (lf 58827831877675)) (node (lf 1695823) (lf 1026915281496997932) (lf 1695823) (lf 1695823)) (node (lf 974935) (lf 1130496974085505032) (lf 974935) (lf 974935))) (node (node (lf 7527046280383705464964) (lf 13690830855) (lf 8560289124092278980616) (lf 7527046280383705464964)) (node (lf 105564995960976) (lf 1035913683047710748) (lf 105564995960976) (lf 105564995960976)) (node (lf 1126021967399051474) (lf 864793388674187322) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3211529) (lf 138001058529300) (lf 3211529) (lf 3211529))) (node (node (lf 83418980840614172431630340) (lf 900822184887795723) (lf 972867689397911572) (lf 83418980840614172431630340)) (node (lf 175926223028256) (lf 1032244) (lf 175926223028256) (lf 175926223028256)) (node (lf 9003074085041039229124) (lf 8265123239698251857992) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309873) (lf 134702523777060) (lf 3309873) (lf 3309873))) (node (node (lf 120956816359564) (lf 136348502523988) (lf 130856380448790) (lf 120956816359564)) (node (lf 8486430125394151096454) (lf 15033253984) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 892973) (lf 136347898544212) (lf 892973) (lf 892973)) (node (lf 3514795) (lf 16443441336) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 1035911486239457304) (lf 101164196773896) (lf 13221568645)) (node (lf 24741897609229) (lf 7527172385566955733016) (lf 891820490707484740) (lf 24741897609229)) (node (lf 6510190665) (lf 105560230330420) (lf 6510190665) (lf 6510190665)) (node (lf 9445854497302812360888) (lf 909801899774525448) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1302667) (lf 15436177510) (lf 1071938084570038284) (lf 1302667)) (node (lf 4228276247) (lf 8486421093999130017820) (lf 4228276247) (lf 4228276247)) (node (lf 69825364418639) (lf 102263037804602) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178773) (lf 1130500273559961622) (lf 3178773) (lf 3178773))) (node (node (lf 86871620378758) (lf 105562176651328) (lf 7453367392674450538516) (lf 86871620378758)) (node (lf 5033746499) (lf 12885606464) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777063) (lf 1008918473160163404) (lf 131407277777063) (lf 131407277777063)) (node (lf 3350935) (lf 1130496976098770982) (lf 3350935) (lf 3350935))) (node (node (lf 122058542669974) (lf 1008926172627337306) (lf 130854634897434) (lf 122058542669974)) (node (lf 128106595147973) (lf 94563637559340) (lf 128106595147973) (lf 128106595147973)) (node (lf 860209) (lf 136347898544214) (lf 860209) (lf 860209)) (node (lf 3285391) (lf 134706147868734) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 85767544340491) (lf 828753600028393480) (lf 1122313)) (node (lf 792728653582860428) (lf 8265123213309972791320) (lf 130857454469224) (lf 792728653582860428)) (node (lf 1531287650685304852) (lf 1117004865827602484) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2105589) (lf 137998104789004) (lf 2105589) (lf 2105589))) (node (node (lf 3288473609) (lf 94565113888775) (lf 118756651302924) (lf 3288473609)) (node (lf 34638576050203) (lf 1026906484061798428) (lf 34638576050203) (lf 34638576050203)) (node (lf 1153045214564942040) (lf 105560230494272) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277083) (lf 138000520839194) (lf 3277083) (lf 3277083))) (node (node (lf 101715094446217) (lf 1008916276754251848) (lf 747680004065984534) (lf 101715094446217)) (node (lf 55531042021443) (lf 13422805064) (lf 55531042021443) (lf 55531042021443)) (node (lf 1908841) (lf 1008918473831350348) (lf 1908841) (lf 1908841)) (node (lf 3293511) (lf 1103503965637296166) (lf 3293511) (lf 3293511))) (node (node (lf 11208532131) (lf 123154363039840) (lf 108863999754272) (lf 11208532131)) (node (lf 58829979607107) (lf 864785694911365164) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023669) (lf 1035951068054077536) (lf 2023669) (lf 2023669)) (node (lf 3506553) (lf 1130531063107223622) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 9060401163) (lf 630578716770140168) (lf 1204357)) (node (lf 125355399856260) (lf 94568200896536) (lf 828755801064947750) (lf 125355399856260)) (node (lf 130305886871749) (lf 8265123224305089069100) (lf 130305886871749) (lf 130305886871749)) (node (lf 2040053) (lf 1130484879457419272) (lf 2040053) (lf 2040053))) (node (node (lf 80999653353768227677749252) (lf 1105972) (lf 8191237149027105013768) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 10469851164) (lf 16040452263) (lf 16040452263)) (node (lf 1117015867454455960) (lf 1117012562409111604) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3227907) (lf 137998641610772) (lf 3227907) (lf 3227907))) (node (node (lf 14161207443) (lf 123154362794036) (lf 130851816030228) (lf 14161207443)) (node (lf 8523341855) (lf 12482723892) (lf 8523341855) (lf 8523341855)) (node (lf 1035953273856082082) (lf 8486421118188385828936) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3309863) (lf 134703462531104) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236557) (lf 112158642372619) (lf 999900282413105174) (lf 18143888236557)) (node (lf 1026932878649892996) (lf 15435874390) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 58830516477995) (lf 119853881704532) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359067) (lf 1103492971191943216) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409359877) (lf 918817896196046872) (lf 1071938084301602824) (lf 1409359877)) (node (lf 90068884532267570048622602) (lf 774702704428941336) (lf 130854233178160) (lf 90068884532267570048622602)) (node (lf 5302214727) (lf 1116987274044571692) (lf 5302214727) (lf 5302214727)) (node (lf 1693419988264583272) (lf 101164197568520) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 647185) (lf 1106004) (lf 6051198665889813790732) (lf 647185)) (node (lf 3959857203) (lf 7527109337371195686940) (lf 3959857203) (lf 3959857203)) (node (lf 15101305051) (lf 8412580091001303466042) (lf 15101305051) (lf 15101305051)) (node (lf 3326217) (lf 138003206012948) (lf 3326217) (lf 3326217))) (node (node (lf 702645114753925252) (lf 102263910203450) (lf 972868788909555732) (lf 702645114753925252)) (node (lf 141300197744817) (lf 12482936890) (lf 141300197744817) (lf 141300197744817)) (node (lf 9003074085041038983332) (lf 1008916274808094792) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473717) (lf 1103490771363348516) (lf 3473717) (lf 3473717))) (node (node (lf 2214846487) (lf 119852807929867) (lf 104457765650458) (lf 2214846487)) (node (lf 1646665) (lf 15301689444) (lf 1646665) (lf 1646665)) (node (lf 15906676941) (lf 1117012562409111638) (lf 15906676941) (lf 15906676941)) (node (lf 3457381) (lf 134705745166440) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074183301) (lf 10470121500) (lf 738665108095631368) (lf 11074183301)) (node (lf 11068532857727317475340) (lf 8043699234030272217112) (lf 1044942878038360132) (lf 11068532857727317475340)) (node (lf 598033) (lf 109956800512052) (lf 598033) (lf 598033)) (node (lf 2056315) (lf 1103503963624030216) (lf 2056315) (lf 2056315))) (node (node (lf 1433735) (lf 16643981323) (lf 765688905285713932) (lf 1433735)) (node (lf 7986274327) (lf 1035913683047972892) (lf 7986274327) (lf 7986274327)) (node (lf 123710025195679) (lf 1008908579568877626) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326229) (lf 1130512368188047382) (lf 3326229) (lf 3326229))) (node (node (lf 13745439023113) (lf 105558888153099) (lf 972886381095862292) (lf 13745439023113)) (node (lf 14161584323) (lf 126456722931776) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526567) (lf 112158642438220) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473729) (lf 134702523793446) (lf 3473729) (lf 3473729))) (node (node (lf 53330676293657) (lf 119855828156506) (lf 130856782643226) (lf 53330676293657)) (node (lf 128106595147913) (lf 1026915279751774252) (lf 128106595147913) (lf 128106595147913)) (node (lf 958547) (lf 1008926171754922074) (lf 958547) (lf 958547)) (node (lf 3482023) (lf 134704671522884) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205143287027277830) (lf 85771235803164) (lf 8191102041038283653128) (lf 9740205143287027277830)) (node (lf 1062946280693858444) (lf 1008889887871205400) (lf 8560181070686570725444) (lf 1062946280693858444)) (node (lf 47834326425623) (lf 125351037141044) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007261) (lf 1130496974353940492) (lf 2007261) (lf 2007261))) (node (node (lf 401425) (lf 94566456066059) (lf 8560172032700990390284) (lf 401425)) (node (lf 11585104751532957843482) (lf 1116978477548781596) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140752589668568) (lf 105560230510656) (lf 140752589668568) (lf 140752589668568)) (node (lf 3473693) (lf 138001997414426) (lf 3473693) (lf 3473693))) (node (node (lf 828746454143238280) (lf 1035937874518523976) (lf 999881586956828694) (lf 828746454143238280)) (node (lf 55531042086981) (lf 123158993305676) (lf 55531042086981) (lf 55531042086981)) (node (lf 8121032807) (lf 9150611993433217990732) (lf 8121032807) (lf 8121032807)) (node (lf 3342667) (lf 138004682555430) (lf 3342667) (lf 3342667))) (node (node (lf 12013854883) (lf 1117019159478976519) (lf 15973416992) (lf 12013854883)) (node (lf 120410282221763) (lf 918828887621337132) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056439) (lf 9150621013826612281444) (lf 2056439) (lf 2056439)) (node (lf 3375485) (lf 1130525565817438282) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 286725) (lf 3506557) (lf 134705745428584) (lf 286725)) (node (lf 1351717) (lf 136348502573176) (lf 118760543928352) (lf 1351717)) (node (lf 981896882577490058) (lf 918828890439909420) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056403) (lf 126452293779558) (lf 2056403) (lf 2056403))) (node (node (lf 900803497552822404) (lf 1026906483658555403) (lf 882806691161735176) (lf 900803497552822404)) (node (lf 3154468903) (lf 94568469331996) (lf 1071984267817189444) (lf 3154468903)) (node (lf 12618104422856248672326) (lf 119852807929908) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1720444884832141374) (lf 1103490769752735756) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1204243) (lf 109955995041803) (lf 828744804740546580) (lf 1204243)) (node (lf 137451705688234) (lf 109962706092076) (lf 137451705688234) (lf 137451705688234)) (node (lf 6778806339) (lf 9150566950839874437184) (lf 6778806339) (lf 6778806339)) (node (lf 3244321) (lf 16846274586) (lf 3244321) (lf 3244321))) (node (node (lf 972878684850651272) (lf 109959619084299) (lf 8560027923010472411158) (lf 972878684850651272)) (node (lf 125907571876035) (lf 704596) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121032777) (lf 1117004865827848268) (lf 8121032777) (lf 8121032777)) (node (lf 3342673) (lf 1130514568553513002) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335431) (lf 10201653272) (lf 5534689829625983565832) (lf 1335431)) (node (lf 127005338427555) (lf 112160387203096) (lf 909828290939273254) (lf 127005338427555)) (node (lf 130305886822541) (lf 981879285223211052) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147479) (lf 137997836304392) (lf 8121147479) (lf 8121147479))) (node (node (lf 112711552868493) (lf 12885426183) (lf 8560181037701221892104) (lf 112711552868493)) (node (lf 4362477613) (lf 774704904928591900) (lf 4362477613) (lf 4362477613)) (node (lf 12765696389844703002650) (lf 125351439925300) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326211) (lf 1130493676355878932) (lf 3326211) (lf 3326211))) (node (node (lf 29139004497941) (lf 9329000500) (lf 909808493555613716) (lf 29139004497941)) (node (lf 105565935583390) (lf 704564) (lf 105565935583390) (lf 105565935583390)) (node (lf 107598678076773038304280644) (lf 1035937872303784008) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391789) (lf 134705073340448) (lf 3391789) (lf 3391789))) (node (node (lf 1279039888305635340) (lf 123154362794068) (lf 972885281718435862) (lf 1279039888305635340)) (node (lf 56630687883331) (lf 125358956118106) (lf 56630687883331) (lf 56630687883331)) (node (lf 1941613) (lf 125351439925332) (lf 1941613) (lf 1941613)) (node (lf 3539291) (lf 1103509463866605616) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630618117) (lf 83568655269899) (lf 828744803935240200) (lf 4630618117)) (node (lf 783720904639398026) (lf 1035911484024455192) (lf 1071978768916791344) (lf 783720904639398026)) (node (lf 16040714443) (lf 900825483422728244) (lf 16040714443) (lf 16040714443)) (node (lf 136905775456473) (lf 1130511267736879112) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 647215) (lf 15033171975) (lf 7010429357724455305228) (lf 647215)) (node (lf 417811) (lf 837755301054070812) (lf 417811) (lf 417811)) (node (lf 14832738461) (lf 918836587021303866) (lf 14832738461) (lf 14832738461)) (node (lf 3326221) (lf 137998775828502) (lf 3326221) (lf 3326221))) (node (node (lf 1237015) (lf 1008908577555300359) (lf 891813891221798932) (lf 1237015)) (node (lf 140750441922736) (lf 126456320278586) (lf 140750441922736) (lf 140750441922736)) (node (lf 56631493189671) (lf 9150620998433449492552) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424567) (lf 118758262661156) (lf 3424567) (lf 3424567))) (node (node (lf 6375596059) (lf 125351037157387) (lf 999892582073188378) (lf 6375596059)) (node (lf 4899528713) (lf 15436071014) (lf 4899528713) (lf 4899528713)) (node (lf 16040902830) (lf 123153758814294) (lf 16040902830) (lf 16040902830)) (node (lf 3457383) (lf 1130512370872401982) (lf 3457383) (lf 3457383)))) (node (node (node (lf 188423) (lf 837755296490422283) (lf 891787497707929608) (lf 188423)) (node (lf 95119232770189) (lf 1116976278525345816) (lf 1044943977549987910) (lf 95119232770189)) (node (lf 6107619411) (lf 109959619084340) (lf 6107619411) (lf 6107619411)) (node (lf 2056411) (lf 138004682309640) (lf 2056411) (lf 2056411))) (node (node (lf 7600842271574581133446) (lf 94567328546860) (lf 909804095509053452) (lf 7600842271574581133446)) (node (lf 12886417560) (lf 1035913683047989276) (lf 12886417560) (lf 12886417560)) (node (lf 123160269275294) (lf 900825485704495168) (lf 123160269275294) (lf 123160269275294)) (node (lf 3326231) (lf 1103509462121775126) (lf 3326231) (lf 3326231))) (node (node (lf 1261025489527685128) (lf 105560230330379) (lf 1044953870738718740) (lf 1261025489527685128)) (node (lf 14161633475) (lf 13422461000) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 1117004865827684428) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195205) (lf 1130511269750145062) (lf 3195205) (lf 3195205))) (node (node (lf 87046201075363972919787536) (lf 1035951068658057312) (lf 891803990382395424) (lf 87046201075363972919787536)) (node (lf 1044953874296258756) (lf 8043618180232095678508) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1007715) (lf 1117012562409242714) (lf 1007715) (lf 1007715)) (node (lf 3506547) (lf 134706147917892) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548875) (lf 3408255) (lf 138004683014238) (lf 548875)) (node (lf 55528894341157) (lf 6862891440528599253016) (lf 828753601907441700) (lf 55528894341157)) (node (lf 5167996941) (lf 1116987273641623596) (lf 5167996941) (lf 5167996941)) (node (lf 1728691) (lf 138001460928574) (lf 1728691) (lf 1728691))) (node (node (lf 352267) (lf 1116978478823964700) (lf 999900281473581064) (lf 352267)) (node (lf 11879702695) (lf 112160655638556) (lf 130856380842054) (lf 11879702695)) (node (lf 123709622395033) (lf 7114244148) (lf 123709622395033) (lf 123709622395033)) (node (lf 17249018049) (lf 1130525561656688652) (lf 17249018049) (lf 17249018049))) (node (node (lf 1812127763) (lf 5637570571) (lf 8559964871516177481748) (lf 1812127763)) (node (lf 69823350956091) (lf 119858310889516) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913024035) (lf 1008911878103760960) (lf 6913024035) (lf 6913024035)) (node (lf 3195173) (lf 138000118136864) (lf 3195173) (lf 3195173))) (node (node (lf 50031738707987) (lf 112159514869836) (lf 972870988067061782) (lf 50031738707987)) (node (lf 125907571875973) (lf 15435874388) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835899593) (lf 123151745466452) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473749) (lf 138004682588202) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597579) (lf 83572212269080) (lf 828743704423596040) (lf 1597579)) (node (lf 126455515504774) (lf 123155503644696) (lf 130854233096230) (lf 126455515504774)) (node (lf 1062970472097464460) (lf 1008900882987483180) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1040503) (lf 1130493675550572552) (lf 1040503) (lf 1040503))) (node (node (lf 112711552966797) (lf 13422878792) (lf 999917873659625480) (lf 112711552966797)) (node (lf 864788446912544912) (lf 981870486713958428) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610379350219) (lf 8456585268) (lf 122610379350219) (lf 122610379350219)) (node (lf 3514795) (lf 1103478675661520916) (lf 3514795) (lf 3514795))) (node (node (lf 46732801122309) (lf 9329164340) (lf 828752501322055700) (lf 46732801122309)) (node (lf 1581121) (lf 15435874356) (lf 1581121) (lf 1581121)) (node (lf 128108474425541) (lf 1008916274136924232) (lf 128108474425541) (lf 128108474425541)) (node (lf 3178801) (lf 1103473179177041956) (lf 3178801) (lf 3178801))) (node (node (lf 10537304204) (lf 9060565076) (lf 972888580253368342) (lf 10537304204)) (node (lf 98531217821735768159698950) (lf 14630764634) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742765) (lf 126452293746772) (lf 7315742765) (lf 7315742765)) (node (lf 3408225) (lf 134703329247300) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9463472261) (lf 1008889888475185176) (lf 8559964864919107715080) (lf 9463472261)) (node (lf 1417261) (lf 8486340027006813945880) (lf 999903583229689918) (lf 1417261)) (node (lf 1071978770998051014) (lf 981890277923356724) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 141303956054201) (lf 1130512367248523272) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1302673) (lf 15301959780) (lf 972858892767887372) (lf 1302673)) (node (lf 1387172460461703188) (lf 7527172387765978988572) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332690034719) (lf 102263037788218) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260687) (lf 1130494776001740822) (lf 3260687) (lf 3260687))) (node (node (lf 711652314142883974) (lf 102263910383674) (lf 130854232948756) (lf 711652314142883974)) (node (lf 5033730115) (lf 109964048269376) (lf 5033730115) (lf 5033730115)) (node (lf 128108608643271) (lf 1117002667207360584) (lf 128108608643271) (lf 128108608643271)) (node (lf 3473723) (lf 134706147655716) (lf 3473723) (lf 3473723))) (node (node (lf 12819095703) (lf 8456421387) (lf 107764488110106) (lf 12819095703)) (node (lf 57729259970569) (lf 837764092583641132) (lf 57729259970569) (lf 57729259970569)) (node (lf 893033) (lf 126452293746774) (lf 893033) (lf 893033)) (node (lf 3457387) (lf 1103503967247908926) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1237127) (lf 918820090991050763) (lf 130851010773000) (lf 1237127)) (node (lf 130304007577765) (lf 1035911484024733720) (lf 127557845844072) (lf 130304007577765)) (node (lf 119860928987282) (lf 1008918473160097844) (lf 119860928987282) (lf 119860928987282)) (node (lf 2105595) (lf 1130484879725854732) (lf 2105595) (lf 2105595))) (node (node (lf 3288473613) (lf 981879286095626284) (lf 101164465258508) (lf 3288473613)) (node (lf 136352328261784) (lf 8486511165991677591580) (lf 136352328261784) (lf 136352328261784)) (node (lf 193520556818464) (lf 918839884214009920) (lf 193520556818464) (lf 193520556818464)) (node (lf 3162395) (lf 137999715434522) (lf 3162395) (lf 3162395))) (node (node (lf 101715094462601) (lf 109956800512011) (lf 101165136298006) (lf 101715094462601)) (node (lf 46734143692867) (lf 126457259802696) (lf 46734143692867) (lf 46734143692867)) (node (lf 9076843046387410583718) (lf 981896876067078220) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211591) (lf 1130514568285077542) (lf 3211591) (lf 3211591))) (node (node (lf 2885984291) (lf 1117015860944044039) (lf 130853695258656) (lf 2885984291)) (node (lf 1663051) (lf 8043645201829859950636) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 9150612004428334268512) (lf 811059) (lf 811059)) (node (lf 3424633) (lf 1103503967784779846) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 5460866824533992112136) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 8486204919017992585240) (lf 891813892295540772) (lf 125905692565637)) (node (lf 7315496973) (lf 94565114232876) (lf 7315496973) (lf 7315496973)) (node (lf 958565) (lf 1103458883646619656) (lf 958565) (lf 958565))) (node (node (lf 1663115) (lf 11543085067) (lf 7305793433487435923464) (lf 1663115)) (node (lf 12819226795) (lf 123155772080156) (lf 8560289160376162697290) (lf 12819226795)) (node (lf 123159866572952) (lf 1026940568519524404) (lf 123159866572952) (lf 123159866572952)) (node (lf 3187075) (lf 1103464382010146836) (lf 3187075) (lf 3187075))) (node (node (lf 12013707411) (lf 9328836660) (lf 101165002080276) (lf 12013707411)) (node (lf 8523341883) (lf 11543593004) (lf 8523341883) (lf 8523341883)) (node (lf 15369789603) (lf 105561572851776) (lf 15369789603) (lf 15369789603)) (node (lf 3211559) (lf 138001460477984) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897410068490) (lf 1026932871938015243) (lf 882806692101259286) (lf 85232590957989897410068490)) (node (lf 8412634141899923931268) (lf 14630469718) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136355080093896) (lf 8456421460) (lf 136355080093896) (lf 136355080093896)) (node (lf 3408215) (lf 1103489672657010736) (lf 3408215) (lf 3408215)))) (node (node (node (lf 7158066364012550996100) (lf 900803497418096664) (lf 7453151213295266594824) (lf 7158066364012550996100)) (node (lf 32438747488291) (lf 136349643374616) (lf 1071978768514138154) (lf 32438747488291)) (node (lf 647243) (lf 1035922479409578028) (lf 647243) (lf 647243)) (node (lf 16712130791) (lf 1103478674856214536) (lf 16712130791) (lf 16712130791))) (node (node (lf 7527046286980976582794) (lf 13691314252) (lf 5534689831825006821388) (lf 7527046286980976582794)) (node (lf 105564995944592) (lf 1116978477548339228) (lf 105564995944592) (lf 105564995944592)) (node (lf 1126021967399051466) (lf 864793388808405050) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3227913) (lf 1130511268542185492) (lf 3227913) (lf 3227913))) (node (node (lf 86321931657363) (lf 918836583665713163) (lf 8560027921910960783380) (lf 86321931657363)) (node (lf 175926222913568) (lf 105565599039546) (lf 175926222913568) (lf 175926222913568)) (node (lf 9003074085041039229092) (lf 981894677043822664) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375413) (lf 1130507971080994852) (lf 3375413) (lf 3375413))) (node (node (lf 120956816359564) (lf 136348770959444) (lf 91262015504410) (lf 120956816359564)) (node (lf 1035937878814244998) (lf 136354475212896) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693645) (lf 1008926169741606998) (lf 7315693645) (lf 7315693645)) (node (lf 3375461) (lf 14497022075) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000375941) (lf 1116976279532273688) (lf 882780298318921736) (lf 10000375941)) (node (lf 26941055082509) (lf 900803493995544600) (lf 909834889216999492) (lf 26941055082509)) (node (lf 630857) (lf 1116998268757737524) (lf 630857) (lf 630857)) (node (lf 9445854497302812229816) (lf 1130514566271811592) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1433739) (lf 868363) (lf 675616911664529420) (lf 1433739)) (node (lf 3422871575) (lf 918820093004709916) (lf 3422871575) (lf 3422871575)) (node (lf 69825364418591) (lf 8265123232001670463546) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195157) (lf 134702523662358) (lf 3195157) (lf 3195157))) (node (node (lf 86871553228934) (lf 105558753935371) (lf 972885281584218132) (lf 86871553228934)) (node (lf 6644359235) (lf 119859653066816) (lf 6644359235) (lf 6644359235)) (node (lf 135805324288199) (lf 1035940071327039564) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375425) (lf 1103478676869480486) (lf 3375425) (lf 3375425))) (node (node (lf 35736342732825) (lf 1026940568519524363) (lf 891820483057057818) (lf 35736342732825)) (node (lf 110514274869385) (lf 94563771777068) (lf 110514274869385) (lf 110514274869385)) (node (lf 202317388120112) (lf 8412724223781565628506) (lf 202317388120112) (lf 202317388120112)) (node (lf 3375473) (lf 138004682752062) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9739988966106397196292) (lf 85771235786780) (lf 7231871349203642138632) (lf 9739988966106397196292)) (node (lf 1062946280693907620) (lf 8412697165899917639704) (lf 1044953873557291070) (lf 1062946280693907620)) (node (lf 12544308434414017740820) (lf 112158642372660) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105581) (lf 1103472078054785036) (lf 2105581) (lf 2105581))) (node (node (lf 139273) (lf 94565113888779) (lf 828753600296828940) (lf 139273)) (node (lf 32439015923739) (lf 1026906485403975708) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709958095064) (lf 1116998268757901376) (lf 123709958095064) (lf 123709958095064)) (node (lf 3326235) (lf 138001460477978) (lf 3326235) (lf 3326235))) (node (node (lf 119307280490633) (lf 1008916274136809483) (lf 101165136347158) (lf 119307280490633)) (node (lf 46734412161093) (lf 13690896460) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274597) (lf 9150593979034708475980) (lf 7047274597) (lf 7047274597)) (node (lf 3342663) (lf 1130525563401519142) (lf 3342663) (lf 3342663))) (node (node (lf 11476967587) (lf 123153758814219) (lf 14497021984) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 7527172396562072010796) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007267) (lf 1117015860944126048) (lf 2007267) (lf 2007267)) (node (lf 3539321) (lf 134706147934278) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335429) (lf 136348502523915) (lf 6124949611188743929864) (lf 1335429)) (node (lf 125355869642884) (lf 10200973336) (lf 828759099599880230) (lf 125355869642884)) (node (lf 112713566560397) (lf 8412697176895033917484) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007269) (lf 675614718748180488) (lf 2007269) (lf 2007269))) (node (node (lf 81000833945388945089052676) (lf 425995) (lf 8560172030501967134728) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 136349911810076) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 119855223881780) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 134700106776596) (lf 3252619) (lf 3252619))) (node (node (lf 945853788350218387) (lf 123154631229492) (lf 765693303332274196) (lf 945853788350218387)) (node (lf 106115691405487) (lf 12885426228) (lf 106115691405487) (lf 106115691405487)) (node (lf 1876069) (lf 918844282260521032) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 108859906113568) (lf 3326247) (lf 3326247))) (node (node (lf 15944730714125) (lf 9060401236) (lf 1044936278686892054) (lf 15944730714125)) (node (lf 1630279) (lf 868438) (lf 1630279) (lf 1630279)) (node (lf 13355992207901063921738) (lf 1117012562409111636) (lf 13355992207901063921738) (lf 13355992207901063921738)) (node (lf 3391835) (lf 1130514568956166192) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483101701) (lf 83571944095768) (lf 675614713043927048) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 8043555118842196099096) (lf 8191210149419573297200) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 864793387331960884) (lf 6375989323) (lf 6375989323)) (node (lf 1693419988264583272) (lf 138001058430984) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 385035) (lf 688139) (lf 6124985642184786214924) (lf 385035)) (node (lf 3557187619) (lf 837755298235498524) (lf 3557187619) (lf 3557187619)) (node (lf 14832853197) (lf 9150449853951027707962) (lf 14832853197) (lf 14832853197)) (node (lf 3178765) (lf 1103509461987557396) (lf 3178765) (lf 3178765))) (node (node (lf 85772108734610) (lf 102260353220619) (lf 8191120062033862934548) (lf 85772108734610)) (node (lf 141300197695665) (lf 12482953274) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 9150593976835685220424) (lf 1892455) (lf 1892455)) (node (lf 3506485) (lf 1130512369127571492) (lf 3506485) (lf 3506485))) (node (node (lf 4228128799) (lf 119856096297046) (lf 108856349032474) (lf 4228128799)) (node (lf 4899528773) (lf 136354743648356) (lf 4899528773) (lf 4899528773)) (node (lf 15906676909) (lf 119855223881814) (lf 15906676909) (lf 15906676909)) (node (lf 3506533) (lf 16846274744) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221666949) (lf 774704900767711243) (lf 747672307484590088) (lf 13221666949)) (node (lf 11068532859376786243596) (lf 8486421091800106762264) (lf 130855038550084) (lf 11068532859376786243596)) (node (lf 12396644405983100600336) (lf 981894675969933364) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 1040507) (lf 1130525561388253192) (lf 1040507) (lf 1040507))) (node (node (lf 1695879) (lf 16644137080) (lf 101164465209356) (lf 1695879)) (node (lf 1396180759832051750) (lf 1116978477548601372) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 123160269373646) (lf 1026922978078392378) (lf 123160269373646) (lf 123160269373646)) (node (lf 3162391) (lf 1130514567211335702) (lf 3162391) (lf 3162391))) (node (node (lf 18143619768329) (lf 105562445103168) (lf 8191246162823429537812) (lf 18143619768329)) (node (lf 15235326147) (lf 12885770304) (lf 15235326147) (lf 15235326147)) (node (lf 127008828350631) (lf 981896874993303628) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506497) (lf 101166210834470) (lf 3506497) (lf 3506497))) (node (node (lf 87045020344130017658339344) (lf 119855223881739) (lf 101166075904032) (lf 87045020344130017658339344)) (node (lf 128107668906181) (lf 94565113954348) (lf 128107668906181) (lf 128107668906181)) (node (lf 1007735) (lf 1026940568922259546) (lf 1007735) (lf 1007735)) (node (lf 3359091) (lf 1103503967650562116) (lf 3359091) (lf 3359091)))) (node (node (node (lf 110511187435657) (lf 981870486713761803) (lf 7231916385199915925512) (lf 110511187435657)) (node (lf 1433647) (lf 1035911485635477528) (lf 8560199085085080240196) (lf 1433647)) (node (lf 65427317907527) (lf 126450682986548) (lf 65427317907527) (lf 65427317907527)) (node (lf 1941725) (lf 1103478675124649996) (lf 1941725) (lf 1941725))) (node (node (lf 9731940489) (lf 102258474123275) (lf 1071978766500872204) (lf 9731940489)) (node (lf 11585104749883086422042) (lf 85770363551772) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140752589652184) (lf 1116998268757917760) (lf 140752589652184) (lf 140752589652184)) (node (lf 3490077) (lf 138002265882650) (lf 3490077) (lf 3490077))) (node (node (lf 972861642219094152) (lf 1035937874786959432) (lf 1044917583901622294) (lf 972861642219094152)) (node (lf 55531042021381) (lf 125358016593996) (lf 55531042021381) (lf 55531042021381)) (node (lf 7047274569) (lf 1026932873683042380) (lf 7047274569) (lf 7047274569)) (node (lf 3490125) (lf 1103478677137915946) (lf 3490125) (lf 3490125))) (node (node (lf 15235080355) (lf 126453166358630) (lf 118760006991904) (lf 15235080355)) (node (lf 120410416439491) (lf 8265060173910305767468) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023651) (lf 1035953267077333092) (lf 2023651) (lf 2023651)) (node (lf 3391869) (lf 1103509465611436106) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 548869) (lf 3539325) (lf 16443621592) (lf 548869)) (node (lf 29140078338083) (lf 136348771008632) (lf 1044943972181000224) (lf 29140078338083)) (node (lf 981897982089117834) (lf 1008900880974118956) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056371) (lf 136347898544234) (lf 2056371) (lf 2056371))) (node (node (lf 900803498022609030) (lf 1026906486276390940) (lf 891813890416492552) (lf 900803498022609030)) (node (lf 4228243499) (lf 10469408796) (lf 1071967775276744774) (lf 4228243499)) (node (lf 12618104422856248672278) (lf 123151745466420) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14093884496544902398014) (lf 1130512367516958732) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1543675923) (lf 112155286732811) (lf 7231799298206673846292) (lf 1543675923)) (node (lf 137451504287914) (lf 112161729380396) (lf 137451504287914) (lf 137451504287914)) (node (lf 6778806307) (lf 981890280339488832) (lf 6778806307) (lf 6778806307)) (node (lf 3277089) (lf 134701180551200) (lf 3277089) (lf 3277089))) (node (node (lf 50029725442067) (lf 112155823800331) (lf 828753600967917590) (lf 50029725442067)) (node (lf 125907840311491) (lf 14630469716) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835916005) (lf 112158642618444) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375445) (lf 1130525563669954602) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597575) (lf 10201686040) (lf 6051198663690790535176) (lf 1597575)) (node (lf 95668720124038) (lf 10201235480) (lf 118759605190694) (lf 95668720124038)) (node (lf 1062970472097464516) (lf 8486511174787770613804) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 991351) (lf 134699301470216) (lf 991351) (lf 991351))) (node (node (lf 95118293049477) (lf 12886007872) (lf 972888579313844232) (lf 95118293049477)) (node (lf 11215908654132681342992) (lf 837755296490618908) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12765696389844702937114) (lf 125352782102580) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3350935) (lf 1103473178103300116) (lf 3350935) (lf 3350935))) (node (node (lf 46731190542357) (lf 136348502523956) (lf 118757188173844) (lf 46731190542357)) (node (lf 864796144299262110) (lf 14630469684) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 107598678076773038304280612) (lf 109958277005384) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440941) (lf 138003608223776) (lf 3440941) (lf 3440941))) (node (node (lf 1279038238836817932) (lf 123154631229524) (lf 8560172038198548529174) (lf 1279038238836817932)) (node (lf 98530627489893313900199942) (lf 126458467762266) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893035) (lf 1117018059967332436) (lf 893035) (lf 893035)) (node (lf 3277151) (lf 134706147754032) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483200005) (lf 83572212547608) (lf 7231799291609604079624) (lf 2483200005)) (node (lf 837765199746654346) (lf 1116976278525083672) (lf 882809992917844030) (lf 837765199746654346)) (node (lf 14966972615) (lf 918839882200645684) (lf 14966972615) (lf 14966972615)) (node (lf 136905775325369) (lf 891787500862357512) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 81605370723245044590002182) (lf 15033491552) (lf 7231790286609372577804) (lf 81605370723245044590002182)) (node (lf 12550824099) (lf 864776895999770652) (lf 12550824099) (lf 12550824099)) (node (lf 1826911) (lf 981886979388637242) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 137998775877654) (lf 3162383) (lf 3162383))) (node (node (lf 5838675991) (lf 1008908580441292858) (lf 118759605043220) (lf 5838675991)) (node (lf 140750441873584) (lf 12483117114) (lf 140750441873584) (lf 140750441873584)) (node (lf 65427854647335) (lf 1035937873914544200) (lf 65427854647335) (lf 65427854647335)) (node (lf 3359035) (lf 1103503965503078436) (lf 3359035) (lf 3359035))) (node (node (lf 4228112407) (lf 7114244107) (lf 130853292556314) (lf 4228112407)) (node (lf 57729259986953) (lf 16643981418) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040706222) (lf 125351439925334) (lf 16040706222) (lf 16040706222)) (node (lf 3359083) (lf 1130514569895690302) (lf 3359083) (lf 3359083)))) (node (node (node (lf 319495) (lf 837755301926486044) (lf 909801896485847048) (lf 319495)) (node (lf 130303739125925) (lf 83571340115992) (lf 130855172767814) (lf 130303739125925)) (node (lf 5839151171) (lf 112155823800372) (lf 5839151171) (lf 5839151171)) (node (lf 2056379) (lf 666609718516678668) (lf 2056379) (lf 2056379))) (node (node (lf 1187857) (lf 837764092583575563) (lf 118756651253772) (lf 1187857)) (node (lf 16644571321) (lf 85769021210652) (lf 16644571321) (lf 16644571321)) (node (lf 122610177917086) (lf 900825487046672448) (lf 122610177917086) (lf 122610177917086)) (node (lf 3408153) (lf 138004682424342) (lf 3408153) (lf 3408153))) (node (node (lf 84122774184073) (lf 1116998269764829248) (lf 1071978767037743124) (lf 84122774184073)) (node (lf 15235375299) (lf 13422477384) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394310) (lf 112158642454604) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227973) (lf 1103490771497566246) (lf 3227973) (lf 3227973))) (node (node (lf 87046201075363972785569808) (lf 123154362876000) (lf 118758396182560) (lf 87046201075363972785569808)) (node (lf 972888033719779464) (lf 837764095804915756) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1007699) (lf 119855224012890) (lf 1007699) (lf 1007699)) (node (lf 3252619) (lf 138004682801220) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 3441023) (lf 130857453920360) (lf 286739)) (node (lf 10773132750418740527108) (lf 7084252369413516525592) (lf 828759099465662500) (lf 10773132750418740527108)) (node (lf 42336231399437) (lf 94566456393772) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224480056518695862450) (lf 138001997799494) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 614411) (lf 85770362912779) (lf 1044936277747367944) (lf 614411)) (node (lf 12819243183) (lf 10469670940) (lf 8560289158177139441734) (lf 12819243183)) (node (lf 136904298930329) (lf 136347495612468) (lf 136904298930329) (lf 136904298930329)) (node (lf 17248821441) (lf 1103509461450686476) (lf 17248821441) (lf 17248821441))) (node (node (lf 3422773267) (lf 9328820276) (lf 81366008152084) (lf 3422773267)) (node (lf 4362592303) (lf 123156845821996) (lf 4362592303) (lf 4362592303)) (node (lf 7181459491) (lf 1026926275271098432) (lf 7181459491) (lf 7181459491)) (node (lf 3227941) (lf 134701985955872) (lf 3227941) (lf 3227941))) (node (node (lf 85231410240267290920763402) (lf 981896874993221643) (lf 7305703369191469744150) (lf 85231410240267290920763402)) (node (lf 125907840311429) (lf 868436) (lf 125907840311429) (lf 125907840311429)) (node (lf 136355080093924) (lf 126450683002964) (lf 136355080093924) (lf 136355080093924)) (node (lf 3490133) (lf 134702523875376) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335443) (lf 837753097467133963) (lf 7010429355525432049672) (lf 1335443)) (node (lf 1035923583015338118) (lf 125354526933016) (lf 1071978768245702694) (lf 1035923583015338118)) (node (lf 8707854107422429315212) (lf 1026915280154820652) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986798679) (lf 1103473177297993736) (lf 7986798679) (lf 7986798679))) (node (node (lf 6346382602072256233604) (lf 13422362635) (lf 1044953869933412360) (lf 6346382602072256233604)) (node (lf 105564995961004) (lf 1008892084880834588) (lf 105564995961004) (lf 105564995961004)) (node (lf 122610245066955) (lf 136347898544180) (lf 122610245066955) (lf 122610245066955)) (node (lf 3383707) (lf 1130500273425743892) (lf 3383707) (lf 3383707))) (node (node (lf 83417800140907063963435012) (lf 864793387331960843) (lf 7305649324896429572116) (lf 83417800140907063963435012)) (node (lf 35738356162593) (lf 868404) (lf 35738356162593) (lf 35738356162593)) (node (lf 130307766132933) (lf 1117002666804428872) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211569) (lf 1130496975964553252) (lf 3211569) (lf 3211569))) (node (node (lf 14765236372) (lf 7114227723) (lf 999917874599149590) (lf 14765236372)) (node (lf 127007486189767) (lf 125359358771296) (lf 127007486189767) (lf 127007486189767)) (node (lf 893029) (lf 136347495776340) (lf 893029) (lf 893029)) (node (lf 3440993) (lf 134703463465030) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000343173) (lf 1008889885857349643) (lf 74768938385416) (lf 10000343173)) (node (lf 26941055131685) (lf 837753102030815256) (lf 1044939579503476798) (lf 26941055131685)) (node (lf 647241) (lf 1008911876090232884) (lf 647241) (lf 647241)) (node (lf 136904835801273) (lf 909801899371872264) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1433745) (lf 15436144742) (lf 8191020978444014092300) (lf 1433745)) (node (lf 11363716796102272647188) (lf 918820091528314908) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 69825498701911) (lf 981886979388653626) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293455) (lf 1130496975025029142) (lf 3293455) (lf 3293455))) (node (node (lf 711652314142883974) (lf 102263037575179) (lf 7305766418486741418004) (lf 711652314142883974)) (node (lf 5570601027) (lf 112163071557696) (lf 5570601027) (lf 5570601027)) (node (lf 128108608643239) (lf 112155958083660) (lf 128108608643239) (lf 128108608643239)) (node (lf 3506491) (lf 138004682539044) (lf 3506491) (lf 3506491))) (node (node (lf 14966579351) (lf 1008926172358901850) (lf 108863999754266) (lf 14966579351)) (node (lf 7047028745) (lf 900814488306352172) (lf 7047028745) (lf 7047028745)) (node (lf 7315726385) (lf 136347495776342) (lf 7315726385) (lf 7315726385)) (node (lf 3506539) (lf 1130525565012131902) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1368199) (lf 918820095219302428) (lf 828752500516749320) (lf 1368199)) (node (lf 130304007577741) (lf 83569997955096) (lf 15973679288) (lf 130304007577741)) (node (lf 46734814781461) (lf 1026932871938015284) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056429) (lf 1130485979237498892) (lf 2056429) (lf 2056429))) (node (node (lf 139277) (lf 1008900880973791243) (lf 855760899175350284) (lf 139277)) (node (lf 136352328261784) (lf 1008892085552283676) (lf 136352328261784) (lf 136352328261784)) (node (lf 123710025212121) (lf 918839885556187200) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195163) (lf 137999849668634) (lf 3195163) (lf 3195163))) (node (node (lf 119307280507017) (lf 109960223178824) (lf 891795194289274902) (lf 119307280507017)) (node (lf 46734412128323) (lf 13422641224) (lf 46734412128323) (lf 46734412128323)) (node (lf 9076870068535266164902) (lf 9150566957436944203852) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227975) (lf 134704671277094) (lf 3227975) (lf 3227975))) (node (node (lf 2886000675) (lf 1117015861950873696) (lf 104465953177632) (lf 2886000675)) (node (lf 58829979623499) (lf 864785693569187884) (lf 58829979623499) (lf 58829979623499)) (node (lf 679987) (lf 1026943868799320160) (lf 679987) (lf 679987)) (node (lf 3449251) (lf 1130525565549002822) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 83571943604235) (lf 5534653800828964536328) (lf 1106053)) (node (lf 94569074278532) (lf 9150287705672744402968) (lf 118759605174308) (lf 94569074278532)) (node (lf 12249124496039062568972) (lf 1116987273641639980) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 958549) (lf 1130480481410842632) (lf 958549) (lf 958549))) (node (node (lf 1155085) (lf 11543863340) (lf 7453367386077380771848) (lf 1155085)) (node (lf 16040452267) (lf 125354795368476) (lf 130857454731368) (lf 16040452267)) (node (lf 136354476007576) (lf 1035947767908483124) (lf 136354476007576) (lf 136354476007576)) (node (lf 3195139) (lf 1130485979774369812) (lf 3195139) (lf 3195139))) (node (node (lf 14161191059) (lf 119852807651339) (lf 855765297221812244) (lf 14161191059)) (node (lf 69823216705583) (lf 136350985551916) (lf 69823216705583) (lf 69823216705583)) (node (lf 15504007363) (lf 1116998269160849472) (lf 15504007363) (lf 15504007363)) (node (lf 3227943) (lf 134703328296992) (lf 3227943) (lf 3227943))) (node (node (lf 1286173) (lf 112157300195335) (lf 891813891356016662) (lf 1286173)) (node (lf 1026930679425286276) (lf 15033172054) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136355080077512) (lf 1008926169741606996) (lf 136355080077512) (lf 136355080077512)) (node (lf 3424599) (lf 1103490772168654896) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1089541) (lf 918817895927611416) (lf 972858892499451912) (lf 1089541)) (node (lf 58827831894059) (lf 10201579544) (lf 118759605272624) (lf 58827831894059)) (node (lf 647239) (lf 1116987273641803820) (lf 647239) (lf 647239)) (node (lf 16645021926) (lf 1130500272620437512) (lf 16645021926) (lf 16645021926))) (node (node (lf 7527046286980775231620) (lf 13690830859) (lf 666609712409772044) (lf 7527046286980775231620)) (node (lf 1466419) (lf 85770363109404) (lf 1466419) (lf 1466419)) (node (lf 1126020867820241098) (lf 8043645209526441345082) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3260681) (lf 1103490770289606676) (lf 3260681) (lf 3260681))) (node (node (lf 86321931657349) (lf 918836587893719098) (lf 828753600833699860) (lf 86321931657349)) (node (lf 106115691389105) (lf 109963645616186) (lf 106115691389105) (lf 106115691389105)) (node (lf 9003056068993060733092) (lf 9150566955237920948296) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391797) (lf 1103489671851704356) (lf 3391797) (lf 3391797))) (node (node (lf 1302559) (lf 8456405003) (lf 93461307195418) (lf 1302559)) (node (lf 1035941177416278150) (lf 15033417824) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315693613) (lf 1026940568519524438) (lf 7315693613) (lf 7315693613)) (node (lf 3391845) (lf 16846094520) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074117765) (lf 10469212167) (lf 891787497707880456) (lf 11074117765)) (node (lf 11068532859376786292772) (lf 8412616101106624823320) (lf 118760410644548) (lf 11068532859376786292772)) (node (lf 794701) (lf 105561572507700) (lf 794701) (lf 794701)) (node (lf 9187586568371679461560) (lf 134704671031304) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1695883) (lf 1138794) (lf 972859992279531532) (lf 1695883)) (node (lf 4228177943) (lf 981870486714220572) (lf 4228177943) (lf 4228177943)) (node (lf 105784551419033653416149022) (lf 981886980462428218) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227925) (lf 1130507970141470742) (lf 3227925) (lf 3227925))) (node (node (lf 1253401) (lf 105562445086784) (lf 8560172037099036901396) (lf 1253401)) (node (lf 13356277955) (lf 123158187999296) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 112157300260940) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408193) (lf 1130500274633703462) (lf 3408193) (lf 3408193))) (node (node (lf 53328528777241) (lf 119853881704459) (lf 1044942872669356058) (lf 53328528777241)) (node (lf 128107668906183) (lf 981879282806980652) (lf 128107668906183) (lf 128107668906183)) (node (lf 974965) (lf 1008926170412744794) (lf 974965) (lf 974965)) (node (lf 3408241) (lf 1103490773510832196) (lf 3408241) (lf 3408241)))) (node (node (node (lf 79791760533807327459983364) (lf 85770967367708) (lf 7305658325498614562824) (lf 79791760533807327459983364)) (node (lf 1062946280693907596) (lf 981868290106933272) (lf 130856380776510) (lf 1062946280693907596)) (node (lf 1531287650685190164) (lf 119852807913524) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2105565) (lf 1130493675819008012) (lf 2105565) (lf 2105565))) (node (node (lf 3288604689) (lf 94567328989228) (lf 118759604977676) (lf 3288604689)) (node (lf 11585104751532957909034) (lf 1035913683316555804) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1153045214564942040) (lf 105561572671552) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375389) (lf 138001863180314) (lf 3375389) (lf 3375389))) (node (node (lf 119309428007061) (lf 1026930675263766600) (lf 891795194289324054) (lf 119309428007061)) (node (lf 55530505183301) (lf 13690912844) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500755045) (lf 1008918475173527628) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162443) (lf 1103509463195516966) (lf 3162443) (lf 3162443))) (node (node (lf 12013838499) (lf 125351439925259) (lf 122058139484192) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 900814490588217388) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007251) (lf 123153758896224) (lf 2007251) (lf 2007251)) (node (lf 3187075) (lf 138004682817606) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 702645113813434392) (lf 6493884492663606050824) (lf 1597573)) (node (lf 1368103) (lf 102264782405656) (lf 855785095410728998) (lf 1368103)) (node (lf 121509793849485) (lf 8486484153190006341676) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023543) (lf 1103464381204840456) (lf 2023543) (lf 2023543))) (node (node (lf 81000834017446539126980612) (lf 1138740) (lf 7453376393276635529224) (lf 81000834017446539126980612)) (node (lf 8781505959783715651750) (lf 10470015004) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232909905995) (lf 123152416636980) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260675) (lf 81372115107860) (lf 3260675) (lf 3260675))) (node (node (lf 1220629) (lf 125351036878859) (lf 101165002129428) (lf 1220629)) (node (lf 106115691405471) (lf 13422362676) (lf 106115691405471) (lf 106115691405471)) (node (lf 57731139264581) (lf 9150503904843137646664) (lf 57731139264581) (lf 57731139264581)) (node (lf 3162411) (lf 138001997414432) (lf 3162411) (lf 3162411))) (node (node (lf 18143888187405) (lf 5772050443) (lf 130854232965142) (lf 18143888187405)) (node (lf 47833655337027) (lf 16643981398) (lf 47833655337027) (lf 47833655337027)) (node (lf 13355992207901063921706) (lf 119855223881812) (lf 13355992207901063921706) (lf 13355992207901063921706)) (node (lf 3440987) (lf 134704671359024) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630585349) (lf 83568521052171) (lf 6051207670890045292552) (lf 4630585349)) (node (lf 102816082665643) (lf 8486276976612030644248) (lf 8560172052492199690288) (lf 102816082665643)) (node (lf 6375989319) (lf 102260219002932) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161204) (lf 1103486371437723656) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 385031) (lf 1138772) (lf 6272559594774731063308) (lf 385031)) (node (lf 3557187603) (lf 8043618171436002656284) (lf 3557187603) (lf 3557187603)) (node (lf 14832853149) (lf 864793391492759610) (lf 14832853149) (lf 14832853149)) (node (lf 3195149) (lf 1130531059751780372) (lf 3195149) (lf 3195149))) (node (node (lf 83572884127876) (lf 102263910219834) (lf 7305703368091958116372) (lf 83572884127876)) (node (lf 106115624272048) (lf 119859250413626) (lf 106115624272048) (lf 106115624272048)) (node (lf 57731273482311) (lf 1008916276150272072) (lf 57731273482311) (lf 57731273482311)) (node (lf 3522869) (lf 1103492970386636836) (lf 3522869) (lf 3522869))) (node (node (lf 6375612447) (lf 123154362794070) (lf 14495776794) (lf 6375612447)) (node (lf 57729259987013) (lf 15301853284) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906480301) (lf 1026943867054456918) (lf 15906480301) (lf 15906480301)) (node (lf 3539301) (lf 1103489673596534846) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221798021) (lf 774704907143184412) (lf 792708304429383688) (lf 13221798021)) (node (lf 97318390292645) (lf 981868287690965016) (lf 909835988728627270) (lf 97318390292645)) (node (lf 1728595) (lf 1008916274136809524) (lf 1728595) (lf 1728595)) (node (lf 1007723) (lf 1103509461182251016) (lf 1007723) (lf 1007723))) (node (node (lf 1433759) (lf 1106046) (lf 855760899175301132) (lf 1433759)) (node (lf 1396180759832051734) (lf 85770363371548) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 1008928926708908190) (lf 102263037968442) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211543) (lf 134704671146006) (lf 3211543) (lf 3211543))) (node (node (lf 18143619751945) (lf 981890277923356683) (lf 8560181044298291658772) (lf 18143619751945)) (node (lf 13624729795) (lf 136352327729216) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941383) (lf 1008918473160179788) (lf 135805726941383) (lf 135805726941383)) (node (lf 3522881) (lf 138001058676774) (lf 3522881) (lf 3522881))) (node (node (lf 87046200935750735069642768) (lf 1026943867054456839) (lf 891802890870751264) (lf 87046200935750735069642768)) (node (lf 119310502109321) (lf 1116987273641361452) (lf 119310502109321) (lf 119310502109321)) (node (lf 974947) (lf 9150612001129799385178) (lf 974947) (lf 974947)) (node (lf 3391859) (lf 1130525565414785092) (lf 3391859) (lf 3391859)))) (node (node (node (lf 684626317392527492) (lf 1008892084880637959) (lf 7305703361494888349704) (lf 684626317392527492)) (node (lf 3288719403) (lf 1116976278525526040) (lf 1044953873959944260) (lf 3288719403)) (node (lf 52232641372183) (lf 7114227764) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153058959936815324) (lf 1130500272888872972) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 11879456909) (lf 102263909990452) (lf 675621309711040532) (lf 11879456909)) (node (lf 105015911276715) (lf 11543150636) (lf 105015911276715) (lf 105015911276715)) (node (lf 1859683) (lf 105561572687936) (lf 1859683) (lf 1859683)) (node (lf 3522845) (lf 138003608223770) (lf 3522845) (lf 3522845))) (node (node (lf 972878684850667668) (lf 1117002666804314119) (lf 828752501456273430) (lf 972878684850667668)) (node (lf 97926090784102505085681668) (lf 13691076684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8121032805) (lf 1035940071595622476) (lf 8121032805) (lf 8121032805)) (node (lf 3178833) (lf 1130500274902138922) (lf 3178833) (lf 3178833))) (node (node (lf 12013887651) (lf 136348502524010) (lf 891820483057057824) (lf 12013887651)) (node (lf 8043708269824413548682) (lf 8412634126500250615852) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023635) (lf 1117018059967381604) (lf 2023635) (lf 2023635)) (node (lf 3416479) (lf 134706147967050) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p36371 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bc236ec7f70db94e3e032803d01e205749b4c07526a7031c9a986b0a6b30a64379c06f044d1a663e986f2889f19bc333844f0d3202449ac938905324da413a81f904954e36333833706454e2610e93891f524da6333936906454e2e1479374a7134d647bd844f049a19bc15082751e0a022c9c5938901ee3caa9c5c667052a1a64048824b004a4d1c219934b01ca074480653898502019c3339388a6b31a64227824d0cce09941358f8d1f52023413f9359036e07440e6900d1dce3cac9a5806501ee4e269aa832d06454d66333935905320caa9accf2b0d32113c1358fa904ca3e347bd806704fe0234126866726b20c8c1969350a6df4dbc38953878b12086a9c1c7f70e254de6035807e8d331a6406993868d333a4c227937f1e5603ac14780890cde4e0c7c6827926f24e1c06c81d1039a40347738f0503361a640ab815d02b24e2234cc06526964d6434c80c7050a089c7bd5387889e4dfc1478667270d4e267618e6500b64bb29bcc44f26fe0a3c3339379270f4da419353799d26113c7958f0503364e0c7c6866f04f207cc7bd828500ce00cc07593590112199407081d1039a101c8068ee720024d2c08684a126f14e163fc86eea7073a4c227937f1e5603ac9ac828f01120934333866504be092c7a7803300863c140cd809b0d7a1a543769383064e03840e881cd080e40347739001021a12840c85383889e4da49bfc66f0cce09dc13d8093052a4dfa9c0c27b26ff07d4125537d88121994974841d1fee3f9c1a583bd0d3a40349bdc44309cd1dae3fb876a8d3b10dc03481c5018e1b1c36586950d3a1dfc3b7845d09920e9a9bcc191018e4dde37793738ff21b22227c44f1f794d9e38081de8d3304340328698a69f4d3c0cd80911d252246195828f068d113e9b38f8d0cce113c010806b0196036406d8e65064e3c1419b8f2b269e4ddc7d4444f8cce113c4488fa9066e0c9c06682ac91234d9c7c68891049e3d3c1288e9300ae02442278f2b26e639949bb8197268e02ba9bbc06301ee4d6413f808d26ea07440e6900d1dce3c149a5815d021a031c34cc6c70d921b2c34a86990d3a1c0437786e103be06442648148a6eb199c195537380ae024433880fd26e602ba227c89126ce3e3404686710cce033c06a80df04fa0a641478f7b1f52093c1288f4f1d26015c057819706460cb4795844f1cca4dce03f937182e606ba227c44f02ae057c0ae8ec31dce044c0a6444f81ee4d6403381dd0e021c1434a869d0d8e1ad4063844f00f54dbe3fb86b0a6db1fe436a536b90161f729b4c3371f794d9e333935b81264d6a9b2c6a30e352246333889106454d8e026807ea6bb2034580c7ff0f9122467de832d162a199c580889726ba3e3411b8891112a087419b93511f514d8614780ff05614d7e38d80c70d461b3a9aec66726b70a54123421da6b23caa10cc219003a08729acc1b91e094d5e273900ca6ab0a9c063872d26a71fdc36353518cca03ec153872d0d2a1b1c0638435086e4d229a7c1970332066c7618e93269b0154057534b8cca10fc21e93499fee4ba480053478cce4d1606680cf06554d0e0378299268307cc113408580d6021299fc8110fb31754355c6ab0fb14cf6310868526774a9c31d533980e20d5c1da5337803e00cc10b53358d0a1abe40486af26671fec335533182020ac2954c44709cd0c9631092a886470c9406f8322a62f4c5c3a341fd83f607f430746ad8d5a1fca997c1d709d9028e0518430a65b188498d532b8fd61cde3ff87368d531fb4354875906614ca630b846108e54c9e31783a309094c9607184e48ebb1d741995323a63a13b2990c6af0ea91ebe276861708c21ebc3c58472a63f076c199474190161d0298ec7890ffe1eb298dc65d0d0d1ce639c83330d521d6298cc809262f202c39a5315859a4b7633592dd0e7118fe309863ea627051c16f47e18fc217c2988c6f90f171fbc3c5479b8f36202c37b46e98d5a1ba2987c787261b202c3cd530b8d521d1416f53098be21e7c3f787e0a60f1e1c3c9c80b0f254c163338303060a0b1c12253038df24c063f787388a3700bc018851aa5ff131497ec0a303614bee31992f9828e121a97bc6030bea4afa97ac29304894bce30b846108e14bc600d8031072507de0fb81f5060d4bbe1818307012607d414a8244a5db01ac080807ea5d701ac1f18084a5870d7c96152e9812a11041af8406860f199c18352e780e20ec2371c7d30dc515362a685550c1d4b960e78154a5c7035c06e8034a5c316bc30a852b25bf19ac3dc92dd8fde200296dc07108820ec296cc0710ca218d41dc52d78896039232cc68d0cb14b5631a8656a5a700c40a052d1898210c2967c48b0cb14b3630d8658a597199c66f52c98b2e164431a86550cda183a963c06b0202020a962c06b07c2020a961c09508820ffa270ce550942397226ec4e101c21372960c66b06621ff43ff8756a57f131433f52bd8cc20fbc2d592bb89464ae6335879b256f202c3fd52b5852e091a959c6610b560fbc2d052b18fd61ede3ff87b684af19842dc8257255f19ac39487db10054ab6260867ea55719841f784a8a55318f434292a78fd24a964058808a547184c312863ea543184c313863ea53f198c160830b05ed08be0fc8293045d4a7633084c908ca128a94dc2a50b66095a31dc6130c754a6622a84591ae9) (ReplayFast.packedGroup 6 0x2f8aa00d46b05063e021d8c0e101be171c1d84cb985e613ac65c539d83de4d7a804c665087a10fc9ce457985e633521d8c3b1039a15e47decf7b05123f522bcc0f507620734a0081b701be034c03186671ef63c147958fd5201a4d2c04580c70d8e1fdc358870b290e3e34125824703d207d41268f4f007a293c9af80790422055c2bc8fbd2012501480954879e0a022c0db80632696031c36487f90e421bbc07080cd01a6199417981ef047209349a7818f03260044250900125d2100c2038ff708120d647f383c10d394e7e9cf8ffa88fb11f423c92b6a90b092c0f4822299b713ac66d535fa6be088aa00c1cf076350041d894288fbf1ffc3ef85f0a90707bc1799481849a08e2a3fc6650cce0c2c1888cd8a8fb19943338d07062a32daa3dc4d119690ec61d880e101be171c227547986ae0e4aa38c177027151961268e9a949f018ca3843b1949e0ec4a32547781c24c8606f85c69da74f3439846b5821a022c7b8818e8763057407881b701c2037c06c80630ce219b416b8ef52642022c0868ed3032e06c4a3b81dd068a1c1438394530fce1f4c7c0869b0d6a1b8436682850292031ca3c8077002a0eec1d0834907623f12a3cc0cd01be00f4a068f349da70b5c77a808b264203c40a281b7019a034c031947b28f200dc01c803d007e3a0479a8fc1015e02c49da824d083a3b4c7e38281086a4d52527c15d01e205140db80cd01a6018c333832d0646293c16b8ef5011651dca3d932128f200dc01c803d007e3a0479a8fc101624ed420e8ed31f8e0a0421a935300f551e677a810d011605140e9815d01e2038406c80d300c619c4332866d00ee1ac43fb8693002a0d2420384dd1f8e13f41a683531f823f141e883b0a643037c069866703d207bc99054778cce0c8c16b815d01e206dc0cb947903be1c143f386b528ee51ee1dd80e101b20f141e58fc528363f02a3cc667064605140e98665282151de0ae947581e251ce031807a9ee3199437787f90e0650440ef4a4f865a199c191815d0ce23d8418583111ebe293ca398f71035d51ce7778667158a06647548f7182ee3dc2a38c03d00e951be29e85caa8db3e34a228f4ea8d70a1c13f8f92a8d3038406f843b1fde4034a33c5630b95519607080df0b8e3deaa31c0df01b24d02a30c53d0451517e19682b2a8bb038406f85530b9550a607080df2851500607080df28013b4e7c982d71da54dce00a80c726e61a5a391c7a90e455166a2c8f04a88b07d4a22545b80da073c0a7545985e63e3261fc127024a30fa3b3c7e70ecd515e0fa8276a7bf044c9ef415180da05423bac7530ee9515619b82b2a8a702443338261048d5146089813ea89f0a442e35393a726031aa26c15705d5512e02b826503ea085aa24c6c9018d4dde17980c726ee063a36ac03b00c603c40cc80770daa04baa23c09328255056a0a8334a88b199c049825f0491510e9e781dca8830bcc0c7543f80c603a4a1f4eaf807200ec7528e6d276a3abaa1fc09b00ee50f69e686c0a8770bcc11c543988ca13242525437899237ba9ffc06f27fd50d62e38fa8a847037ca115433811a08e29fec61327f950c61478274a85f0c34198542d8516092aa09c667282550ae21c80c6a853171c7955427901a50963ff8748a8470334159542189fa1372a0fc0ff281950763c287530d89506e1ab83b0a833016c09f5417851a0aca9dac09101fe09ac9da54158fda1d62a09c1f90526092aa08c4e909b9503e3d486a0a81b09ac158540b851a089a31ec63d281319ac3f587ff0ff9501e33681730685501632782eaa80701b40898150a803171c77346ad8d5a1e3a9ffc28d26814ff6310863c968f20343cec7ff0f391fb63f787ec8d9f1b3c06346878cce2d1c5e483150d0d4fbe3cc87b310251a1e3338b470cca2ea45e4865b173a18ac2688687101a1ffc3a493ee8f131ffc3c453fb8c320aec166532184963e02965c32d26420c44965532186160c5468a474786624c843a353f9a7464fde29e85c2a7eb18ac2678686a7e70aec16553f185820c5417c53ef85f20aec59753ed9016202499646d58daa1fe435944e189c238929f5c44b0b8d4fa613f82811ea54f9e1a98014a7cb03f43b9534d853a171a74dc0cd01a64d32738d3e51d3639b40cc8e709d37067c0cd8e9aa7cb3a84774819d1ce54f8e227829d0cce4f86195829d27b94f7e03681cd02994f7607085c6a7b710cc2e3471f8fee1c7a9ecc0fd00fd4bae02892eaa7af0384071832aa7ab19947c292e91f054f4e3f38716a7a305b403f53cf8e0a4f363f386b4a797199472a92e91c994efe03393bea7933db49748f68a78f03ec06353c590161d1a9e1c0f701e638a29e0c61905964cac31e53bf807601d235fc7f90d7d4ade2f8866b256e1f729dec6af0d0d4eee30986af26594ee695287b4a76f149c9b5c5f126d61ed29dac057015d4ece3fc8720a763019c9d153af888e4e829d6c1b90336031c04e93938d8e1fdc35e47738122013405746a78ce2013402781b28d471dd406386a70da11a56389871b0d2a1a8c358877327254eae36580c6a7274e4c03c53a98fce1dba9d3c265048d4e9603380691ed14e8e0f78222a7431994273539fa5d23fba9cecefb25d23bf29cdc09b054e1afc9ccc7f90e5d4e5e3f386e0a72b1b843f386ca8e671a8c3995393800e0ea29c8c08b011a)) (q (ReplayFast.packedGroup 6 0x10e406386c70d921b2c3fb87f90fce1dfc37787210ede063c2e3843901ea035c06e80d108923fa41e28cc5016a08e20c6c4a1038a022c332818d1e1202542228027080d2f8e1288be2a7ab01b40c58f09050e518c2e3808b094203d40e280630872031c36587e70ede1b243fc87210dde1b1c3fb877f0d6201b40c380d701a211247f483c5198a08e405a818f020a000c03b8e8982ae053a662c06303d2004c0f783a928c23db205ac1970ce219bc1268cc5015e02d402c8426998b10e4338866f0cce10b47448099198a132c22e4f0989420714045818d28821a7678493d4831b199c7c284390126504c1258e9b03d250d20c5c18b031a1a74a34829d27ce3f3aa34c1870cce4f9c1958fcea597009c072469da596022c3329469012a1114201840708120d24a40827d053a1a747635481a8c651a696584a1030e199c7e39465853a0caa965c4a10cca199c17992cb004a008401380db01ba092ca4753e78116199c1798f870126504c14b944104963dd47fd81e903ea0a247a4803d00c603d421a935f018e14f436485cb0ff2112434b93e71fdd518e22285c6a59712840c5808b0cce0bcc9658eb50126504c14b824b03d250d4a20c66701260a5c12580330cca1114203543580c63fa47b6844901ea10e414485cb269314f49af52cb85e6062c7844f71852e171a784c43f0942022c0c386710cca19bc74d8095088a100c203840900660d241ac84311e123cf6045869d81ea0f1434e4f098cce09f414180e5049603fc7bf4e9b80c6199c7908f8501e2024ca09829704960f147b681f505123d04741c0c7007a384e36593cd00f1061e07a81868d6b403423f8ee6876310741f441878762038406f8e83030e3beca338f04830f06dc78481d1039e51dc0c386b528c5061ea3b8e831c263cf4a3b80df01c20ec47418f0903a23a6c0c39447272206dc0668063018e1b243fc86ef0e423b6a79ed47728c53c261d88f0928ee037c0708e83089e3a6a784d47707623a0c9a48187288e4e440db8063018e113c36487f90e421bbc9c881b71e12064c7c682f31fa93c260db80cd1f1a3b6e7958fd5269e0bcc1268195001e08e2368c6d1018d3a5e77184a11db9061e74183b1036e038406f8f0903a2073c0c38f3d1d2e519c35acfd505e63b9c35a8f2a9d2f073c0e88e830762511c9c881b71e3e3b6c74b815d1ee13cf6a238f8328ce3e3274dce9b050e3f14a338fd49d37511c7c08f8328ce524274bcedb1f063f140869440830f061ca3b8e831c2710d476546e18fce1a6a0c3cf09039e07441d894471e7a061c16cd4911fa9061e78481d1039e3cf41d89447272206dc03180c70d8e1b2436587f70ff21f9c38087210dc2518c79581870312065c0e781d11d0650d41d89447272206dc332819903363a5c0ae94a108ca137427481e50cb6384c7ea8ecb2596166c2cc82d89d2f3a5c73793b51d35518e1d89429a88e3e3279ec1971d0650d41d89447272206dc07080df28ce3c7c76d8f831f8a066c1438e87276a4e3c79e534981c2037c33285c726963fbca34948c9e133a0ca3b900d09423b2e33293489d8f19947e28fcf25d212847e34eb5a7aa12847c34e83a8ee113c74194771fa93a0e7418eafa8ee3c12741c3b1288e51dc7c68e830762511c9c88437036e018ca3b9491018e1b243fc87210dde50d406680df05e6063c00782391d4309341584e838762511c9c88437036e018ca3b9491018e1b243fc87210dde033406f80d901a6065c7418ea11ce23aac179949b032a003c08482391d6a093402c80ae9d573c340cc8eaa9d433a0c1d89447272210dc0db806328ee524406386c90ff21bbc75082f3032a00441e294989d43065c1d89447272210dc0db806328ee524406386c70fee1dfc3589435019a034c78683c5033639ec9da805501623cbc204803d08ba075c03b4e83832e0ec4a239391086e06dc03194772922031c36487f90e4250d4150818928c63c247418005007a3abc7978e7728ca08e2741c3b1288e4e4421b81b700c651dca4880c70d8e1fdc35886710cda3b2c27c81cf1d0650a47638ea1078a056c03b5429833250a474b4e838cda19c476584f9039e13a41d89447272251dca488437036e018c06386c90ff21c840c494631e12065c36387f70efe03340698e831d3650a473983c50162102422e54298762511c9c88437036e018ca3b9491018e1b1c3fb86b102ba0f1403b4ecb8cca1374a144e9b9d9e39bc7658e9b03da5202a50c06302ba0522784c19b1e1a3c240f68253047150a6a3b81970612074ca14819903363b0c741811302813a0e1d8944728ee524421b9391036e037c06c805d00aa526c7415463a8c60ec2a4fc3c100f1527606680df056152661d89447272210dc0db806328ee524406386cb0fce1dbc06f80d92931526e03180c70d961f9c3b783c1069652661d494978a7a08b2a4ac01d0451524e18581dca9230a1c7c646b582ba1ad2a47c4071f0952269e68782a86b522407080df28690fce14382f30022004c0ca83f30479522607080df0b8e522479542d985b20b4c95b548da5d23feaa44c3b101c2037c2e3844f0cda0d14a4494470cde199c7ea8f051f1a2f8c13a81f30762522e06f80d9044d522607080df0b8e3f541528667166a038406f85c70762511ca2c54879fee10ec80054058d8e031a5f1c32f05e6) (q (ReplayFast.packedGroup 6 0x33546ed8dd7046e0c5c7c0538b82220a34744c69d1d0f1b2c3f3876f0d921fe43778f091e7a4e547e341119d0e061c9c5410f8222043c95b4e879d123a1c0c386652922139aa4fc7f90ef13a267448433086e10d4a278eca9d133a1c0c386651d12139aa09c09305160392201c09508053a6e03183c5293d3a26743844b1f7a3a241e294129d13112c06e808b0386018c06386c90ff21bbc36387f70d6202d40c38e9b05e606540828003021a01dc7448ee69d37022c0e1806328d2031a743ce9b1d0e4e7ca51944f1fa94e7e3328439086a4e7aa51ce87289e3ef404581c300c615e4063548380c6031c36387f70d6201e4002935e9d0f3a6c7438fc508923f52743c4331d3602d4045806303863a1c7de80c71fb31b243fc87210dde070c0458ecb28d20fcc36487f90ef21bbc0e1843301a2035c05a808b1d9651a41fa82f30812102c20681931fce3a4c0cb805901613a1e0e1843301c6035c0458667088a11247f48f690512031c36386c90fee1fe435e86ef0e421de47ec83f5000e0fcc7c1818d048e3a1c126809e9fb30a2406880d701161024205840d1fb23a1c0c680591f06520c0594e9b9d36513c7ea8e9b289e3ef421b808b00c6070ca5180c6a94b3d4c0c68e78a947513c2bcc66d0ce213e405a86650cce4034795946909d615e2a4fc3a706920d4ca4a90009d373a6c7e78f61038a3f540718437016a022c03184451f8e0d4ca4f869d1e11527e3b6876f0ff21f9c3bc86cb07ea031c206828529333a040c68f809d3710dc045806303863a6c7de80c70d921fe4377949f0d6a037405a81872931527e36587e70ede1b243fc86ef03860f1421b80b50116018c1d38011032a0bcca344e9b888a070c21b80b50116018c33886650cda19bc27c949f018e0a1c1448e9b1eea3d4c785818d09d610b473c840d1ad1527e22280e3086e1b2436587f90fce1bbc3b793950d3a3cf2a4dc0dd29330554755c1c301c6035c0458667005e0414089824b032a06441798eaaa72b070c05a808b00220d4c0ca82f31d3508ee0639395029102d605a8665030e08ec27354978cce06e41958f14a92b1994203c095080d08ee11d80b52923112c7ea423b81ea08eaa47c06f051a03929bdcf8d031a3a4a11dc665016a061c9bd823aa91b0f2c22e5485812a19942038359004e100c337828d01ca03fc968423b816a061c332823b0866139aa33c29b28cd08ee11d80b5030e1994a0984e6a9030a342e3534980c64d22a09c44708963fdaa08c0d10a8f038c158423b816a151c11d93a7a0024aa622587c98536171a11dc0b5030e19949d3823a8a8f4aa4143808b0386018c06386cb0fce1c5c36487f90e420bcc05a84c70cb6199ca098f6d03de08f411c93a30b5a14242ce85470f921ffc4068683169508ee03792a9050e022c0e18063018e1b2c3f3876f0d921fe439086c70fee1dfc17980b5030e19943338f09282214f420483ef081a52544a6823b09ce0934068844b01663a4aa09d2a9050e022c0e18063018e1b243fc87210d8e1fdc3bf82f3016a061c332941107de08f427381ef08963deaa08c665078a504422e52a9816a4aa4332818726f54e9e07184e6a55302d4a14818725524ebca4352a99f1a024ca0983091f7a070c045818700c6199406386c70fee1ac47a792a91fed3d3e1e28093030e018c332866700f200e401e84e71d263d3c07193a6a8d31b1c3fb86b11f1a024ca098f7b030e199ca36828b149e092c0ab8025005e0b5c0a68ee6a8c310dc21a8fe8a8a70a0c1448f56a86b018c3338f691f06024c14b9484a85319940c393d4a7cf19949eac44b09cd4d2ea4b8f3c9fbf055c0a9418d8516514a05ac0b5201a02d47ea80b5031a3f7c0e2808b05e603d4143934b00c6031c36386cb0fee1f9c3bf876f0cca4ba47fb934b27aa4f9a965d2cb080d4f5603183c527a94f9e3338b4aa7ab025433284d109960e9c22e8349081210127efc0b51fbe3f562278fd49fbf3f7c071827d01ea02d4332818d25d202542038359269607140458063018e1b1c3fb86b1273b018c7fb8fe7007e527a7efc0b501ea50a47ef422d80de08b27efc0b506123ef40c6934b038a022c03180c70d8e1fdc35e8fdea6fb00e404f4fdf812a022c0c386650cce3e34123824b049a00cc0fa84051e9e10249be803d013e3a4a66dc0d10565063605a84a12001062e338866d0cce13e466d8f20816b199405a818b012a4ba422284071fde0d647ef803f0782022c03180f5086e171c13e829d1f9e070c709418b816a3fec045806301ea10d40c580e304fa0a6c14e82971eea3f3c7c381ef038606320c5c18b0b8d3c2621a806306a63c2279ec0631e130f141d4418b816a3fec0c58fcf030e4dd20c5c0b508923fbc1e2835301ae10d407a808b00c6070c0c58f87050e331606386cb0fce1dbc1d4869d8a7a17120c5c0630cce504c1258f7503ea0a247418f48816b02d414e827d01c60354250866503163b1c7e38403080e10241a48f3c831702d414d827d01c6035425081c5011619940c5869d25d2100c203840906924fdc6624e139c26031a662c1c50116018c07a84391e7a4e747b4469d80c63db407a843903de06369fb935e831702d414b80db0942071434e40b58b8e02d425081870cce11141958fc6816b518c0c6828727aa12840e2818b0116018c74b810d01ea) (ReplayFast.packedGroup 6 0x3a0c0a680d11d570a44159414d8cda19c422584f901a201b400783431d5605347124eab801e3b8c7e78e5d02da3aaa771c0d100da003c7718e41029b05b403f801b02993b8e00782f31d5605b42708cce9d570344036800f029a006c755807f09c13a0e36487f90dde3e047c28ef11f0e1284a4d46d98fa61b620c3c44b289d003e0078187053a113a0c3c667030e0cac00742d9851e0caa007c00f05b23bd2271c4330876519c7e242d985b2138c7418713888a1f22271c4e305b2514c741866525d2003c0318445288252541ac8ef71de63bec7778ef1007e0f0407980790d621fdc38993f885b30b647414317865e077216cc2d90f92138c16c83169dbb0b5c7714317a8a6003c0c386651dfa3bbc273800f1ee23bc40f7808f1de603cc2268eff20120c5a707ce0f1ed90b6627182d89d9f51aca008f7e85b3003c225844d01ea112421980e31de63bf477d828305b13b2e16b8f7a9d373d4c16b8ece89c7138c7414e899ef60b5c7734e8789d63caa741c00f1e09274e1448f5289c7003c77a829101ea171c271828708920a444e9800f08961134222843305b23bf2707c2d71db9138e00784e3288e3bc235ac76b0d61138ea2780f5001e111422584490d6a274c271844d051210cc14882d893a7003c77d46b5801e3bba271c00f1df911360e58efe85b31a74088c063011e1a8c784400f81ea003a087c32f196d02d6a3f947c80f710cc7b8400f801e10dc21a939f28523b2a007c00f089e003c08882d9030e19944e9800f1faa1134049800f1f7a022c03180c70d8e1fdc358807b021e3fdc03882d91d9602d403c83bb0796506c7f340b58116018c06386c90ff21de437780b5006e001c001803907ea06442718e930812065c12680b6889b003c7de844c85b3003c35a8111a88e0b647ea81c30116018c06386c90ff21de439086ef0d8e1fdc358944702211ad6007807b1fee111c9c5800f021e3ef47ea80e301ae199c2268247049a138e0458063016a51fc9aa444d8116018c06386c90ff21de439086ef0d8e1fdc3588111801e01ec05a8ecb1f1a51641f984e308aa0fd2087c1111f52003e0c3866728ca01ec08880b50116018c332865b0cce1ad400794470f925004225844508924e2c7078fe91fde3f140878f82801f01ec0c386651d06274c03d86b51d06022c0078f611ee20a042268f80801f022c031807b0d6a0a0c06386c90ff21de437786c70fee1ac474180b50cca170c74382f309c60654008800f08aa4d241fa93c89d0f01ec74185c30a7a171c14b808b00c6031c36587e70e2e50d47448551079e3e2a741c08b00c6038c225844927163da47e28289018e1b2c3f387170d3a3da403193a328691ad6088808b1f263e640e184491ee2519c7bf8f5728a611360f78317a692170a03dc44d089e0c5c0c3866513a6113403d94471d0501ee22683170116018c7de807b1e6a031a03dc3c5030e199436386cb0fee1f9c358876f1d36139c35a806d030e018c35a8fdf00f5113618b934d062e1f240c3866513a60c5c1e281110116061c031844d28d6031c36386c90d961fdc3fc87e70d621bbc3b784e305e63d84a41807900f614f400381570b960e9c06d814702a63b5a226c111089a3a1ca2982811ec13a1e18b83c50116018c0638e8928820a5ca378e869d13022c7a993f7290511360888f931efe510414b9468862f113479a8317288e11342278e8385b23d3a271c0b50116018c0ca800300f1113607181870cce112c74180e3030e199c195844501c6044404580631d12111418b944701c6044404580631f023dfc14184e2862f0c5c2268f3583863f52226c3171e6a11341188f4f878a022c03180c70d921fe437786c70fee1ac405a807900063f54a2c81949e6b4e247de444d8cde044407180d70cce0c5c7c68247049607d413d8033073a022c03180c70d8e1fdc3588f351e9e113279ac39d0cca101420e939c862f038c0c3866708960c5c741c32b27150c5e07181870cce0cac22280e301ae0f14088808b00c6199c9ab8317049607d4a348f611f263cd41408e82a8d30444045806328a6138a9abc44501c6044404580631d1351ac271ce89018d0c5e071811101163dfc7c08f5305061a74a414111830e044418b84330cca10dc21a939f1d96138ca3394851fd14d2e063949f0d91043e179810e862f04441468187062e070ca4b49d389ce4e2a2bcc4eb13a50c5e18b8111030e0a349ba4317862e15e49a581870cca4d5a2bcc111288e022c031946905b2031c7ea84c70af151a618b934ba90204427ecc40d13210c5e088828d030e199c195831699b3133c6dc4ccf8cca199c66c8cd5099e333a18bd34b062e070c9c584471f890c5e18b8fd50222511c18b82d90116018c0638fd9269704440c3934b03860704a488ed6a6970c5c7ea8111288e0c5c16c808b00c6031c36587e70ede1b243fc86ef051a01bc05a946905e60654008934aa92301bca05802f02a90c5e0889447016a022c03186650cb6199c225844508924e2c18b8fc51c1e3e0c7f78fe905e60a1c087ccd719b2031c2cc859b0d021b243fc86ef021e06529c5c1c3038a3f3a11bc6710cda13ac27c8236862f11142258111288e022c03183172716031c9cacf15050e3c3218bc111288e02d404580630ce219b427c938b018e08dc2758fcf050e3e1a11bc6650cce)))) (q (q (ReplayFast.packedGroup 6 0x22c33284e700ce024c33380e3048e09349a84251829a063433683450ce213e4795832f0cca1b848064239812619bc3339381048d064e0a6818d28a6070c045829f1f52064c732806b04a2024407e80e5088e4e947c682f30af21b243fc8721047207bc7bd423981fa013404886710cde08e412680b3084e4b142e9901284a305340c6866d068a3ea4337866704ee3e345f1814d031a3ea47c681ef00ce514c0e1808b04a21fe43648e2c84a30bcc0458721047209447494193829a063433683451c2e1dcc08794530326274c7ba418d831a199c14b8093048e09340a694530386022c34e8f6d1f3a3c84033832f01ee01ec9aa469d829a063414b93dd0cde024c14b8667048e092c0fa827b03d2009412694530386022c007807b0d3a112c07280fd1ce638da34ec66d068a514c0e1808b0ce2199405a8e7301fa039422484f9274a1a747858ad11ee91a7604581c328a638b436587e70e2e1a741114e73801e38c471493c300ce0cbc9aa418da8ee06325f1cf0b17c639e270bc66d029a0d14661418d829a063470b4e6f81f650aa70bcf8505e63e74332866d068a3c8419793d5197f19943338cb7197e51ec7fd4be58d9a031a05acfa3094202d2564c16d27b11dce338866f0cce09dc0d8877305e62b245f284a11e4e2f8c7464be58cca199c65b8be5065e09447394ac98cca199c7888e7f1f46066c2508abe8ee719947bf8e7b1e1a3e1c0cd832f09422b22087c00f0cca199c7198e371c521384179810e831b06347a982f3029a3d5c332866d0cce0d14785832f196e12849ea8f748af310d49e3418d829a0634a2986650cda0d142bc93d5032703f403381c30116330c17981ef1c5a1b243fc86ef0e4208e412687731c2e065c0c9818f021a3a5a716c435018e03ec07c8f109c2f03f403586710ee606bc0898167029d330e336867109f219947bf8f0d1f0e2b4619786e1894213ac68045798cda05341a286710cca19bc21681b127aa19bc13b86710cca19b433384f90dc20bcc2bc84a1157e330c66a8cb717ca02640ec8e728dc319b433884f91efe39ec7868f87081a0cbc2758ce8831b003c71982f30cca4f54226414d829a3abc0c68e171fa9063670b9001031a385c744418d829a073c70b818d073a033406f80d30cda199c7328ad104961b841a182b295a33a1c56849d38942274a70bd4770299383e9b181792841333e24684fc95a319b433884f90cca199c7868eb51f0e13ac6ed831519a915e63338e8d1e4e066c2068aba889b19b433884f9001e199433384e11cba38a42758cd4847b0bcc7a7418d829a0384a278fd5029a0384a279001029a0384a278e89029a0384a278fbd290e4e9404580df01a619b433381cf1cca3a1c7c6944504961b841a180b509423d24793818d1d1a103407780432759053611e8f05047a3f5411e814d031a15e49d7844d20023b2c667494387b6020a370c101128515e611e814d089a4004049828b0cce091c126824b274a07a4118808b1dce4deca368ff7021a1b82226c667029a024c1458ab9049508f6333814d01260a2c125823d1dea3bbc55c8578847b05342268449089619bc338818d085a199c049828b049608c4332823d1f8e52647e78fc5157210342508ed708fe3572226c28b0b8d08f6045823d029a024c1458667048e0934125818d288a4e94a30844d1572383c0c385fb289e03449d2808b0cde19c40c6842d0cce024c145824b03d2009400e8247049a511411886650c06333c0868e17094202d42e2807f010615b4a0383e105ae06cc7548f65294a06742098ad09c2f3fbc7a48e8d0dc30d4c021840d01de027c00a86e10d81333e3378671085a19943338e971cde103466183151ae11136007844d1ca92ae6017802502a9250e012801d27a111360078e311c5a385c1448043081a03bc10ed393013d05360a6821d047b08f477a8187089908f60c3938a829b08f47ea823d029a3a2249bc311157108f60a6823d1dea3bbc2bcc2d71d8908f60a6823d199e01c41ce8449275e0a4433886650cde15e408080e5012210b449b8fc71d8e3f6474049378cca199c1798943129a24dc74b83ef1d85333e3328187199e3f1c7e28fcf1dae11fc2508b94999f061c17986710cda13e46678e971d363b0e16b8f6c999f333c76e8f749d37128474b82d71ee915e60078e311c460b5c720423d9d363e020a6c579029a3c1411e8ec29db73f3c78a86710cca19b427c84eb1bad274e338866d13a53b0e7ea90010cca139c743c6710cda403425089d389f23a1a11ec14d200205349c885791cca3da49d789d31faa4e9421980d105e608f479580f9018e1b243fc86ef0e423b6c0c9423d85e64e9421980d100da3dec79581ef01f2031c36487f90dde1c8411c823d049a0fbc9a7818f000604249d68ec31d2601540b393d89ed34004336867109f240342508fd51d0f199433382f31d0e3352732c00f1cc905364e98f691dd203e40a6944e9ed3513c2bc89d30896053479a8f8b1ed203e47934f8b81f23c827b4c2f30cda19c427c8f4f8942333a79ac0f91e293bde00780f91c5115e62bc8f8c9dc7059c03f4e83809a4f622bcc291001e38cc0808ef11f0a01b44e986710cca19b478680f9029a4f9c07284f91f0e12842bc49d393a60a1c1428f6093a7274c7c0414d88924e9422584332722031c36487f90dde) (ReplayFast.packedGroup 6 0x1fbc3a247b98fde1ee23d9c7ff0ff91c963ff87248d371f9c34d470f8fce1c3a36bc7e70dad1dde3fb94048d271fdc34947618fee1dda3afc7610ebd1d463b087508e7f1d8439f472b8ec21caa37fc7610dfd1bae3b086ea8f631ecc3d847a38f661e8a3ccc7b30f311e3e3d9878e8efb1ecc3be46fd8f661bf23e2c7db0f991eee3ed87c48f531f6c3dd46a590161a923c2c80b0f8d1d4e3a987848ed31d4c3b447118f521c42383c7d30e0d1a5e3fc86968ecb1fe43b2470d8ff21c32335c8070cd52006402866a8ffb1ff433547e5900619aa3f1c8010cd517c63f285f08fbb1f8c2f846a58fba17c200ac6a500291a8635080148d3f1a7c00a469b8d36005234bc69700291a4e34980148f4f03c403187a68ef706e43bd4e3381fa01349bc4e3180de502a716c61927e538a633094389c4b19749fa4e2381264bd270dc61b25a9196630d865887ff02541ff40b7812202da059c091016514d630e8534880302542004405812a1012115c06f045508a603782288497024c125424581260912123c093048d092604982488607199c18146518c361942259c665096512d633284b4896f199425b44b18cca12c21d9c071076505560368154810301ac040408780d6021a058c091016102be04880ae829f01b40a745338c3a14ca29dc61d0a7514de30e85368a73187429c408380d6020a329c61b0ca5195e30d86568cab186c32a43058cce0c12180c667060112e633284b8876b01c41da43b780e20eda377c3ed0ddd094604982509c2f003c9e5416982d24f7a707c35f25b5383602892c6845f01bc1174cd5801e3972668c00f1cb133160078e549987003c7264cbf801e391265bc00f1c6d30460078e3297c7003c7184ad1801e38a2564c00f1c452b0e0078e1a957f003c71249d3801e39024a2c00f1cc120262dd867e8ff705a4a0147c982ae500a3d3d44300e91dee04581090332063a394c7db0e511de607993be82a701b40a947738b7e09d23b7c28301ee0cbc1534749809a01b45644721a7321c8238dc0cf0b911c5e2df84268d8f39bc27586c70fee1c0415281e4877301c41dc449b8c9e126a377c07f051e199c19580e10b8e4e22376c4cf18211b363a9877a8d97014497646c9809e3b8a343c6bd0af31fdc37644e3811203b412a80430135135e00a940f0e35089e037802f044d11f613c844d81fe0aca1f9c03107310946333942c831b003c71e414d80ca019c766407f829a01fc782818d1dea3ba4779832f0cda0d1414d806f26823bcca238ef10cde3bb413a824f160508de0379340831b01fc77e814d288e3c142268efb06a610ec14d8ef51de20a1c9c880c71e060f0c7748069037a03e4662418b83e6043e14d86f2818f0a342a985c480ff01fc7e3814d288e4e440c58fd509c63c540dc8f9301ee511c767844d1f8a01a406386cd0fa61e9c7c08e0d0cda19c4332865b0cce1f2422584f91f9e12842758edb19aa135c2cc859b05ea11f203fc66d03160d140a6944700fe3e747908f85065e0bcc9d38cbe816b07cc10d407f829a062c3368345021e511c05a8f8d05e6063411b807f0cca08f606680d109cd01fea23866d068a08dc03786710cca020c03f94210cca123426e42379986274c1798fa31e4e0cbc2bc418d8ce219943378667009e013435380531ce210bc55f8ac307de2aea05ac14d089a0a6c0c5866d068a043c0e194471d9e4e443e480d108961dcc6618687016a013471686c90d961fe43f386ef0e421dbc1f985c5288e1134343806f0a7a154c0c683bb0105063621a83a90ba63fca087d447021e4aa4732418b831a062c0a68e6502020a34a23806f0ce21994336866f05660ac41a193ff1c1e09e20c6c18b029a0a349f5418b829a511c9c8938b03163f1c7e784a11faa3f3c21e800f1c82040478a944700de113479a8fc5046e13ac0348353018e1b2436687f90fa61de43d383f509ae102c23f8fc11dae3f2c029816f00fd062e0a69447031a3e141798ffb1e4219c4332866d0cce13e40c584eb19aa1344668418d829a0634a23900d13a63e320c6c14d051a511c0c681010566511c3a48717089a1a1c11e82508e930a1c9ca8f87094208da38bc28d27b508f6336867109f2511c07c8f0d047a3c9a343c66d0ce213e433380691f063fbc78f82f309d62512226c44928cd09469c594472722031c36487f90e421b1c3fb877f27fe04041469447272201bc338866f0b8e0ac406b824d04f201349b18083280e0eec0d7940b016207a4204943b1e1a3e1c275845c831b003c71982f3089905360c6814d04a23c120c9c093256905360a6818d1dea19b41a28eef28a63bcc77480f71dfa023c0de80671dfe402406386c70fee1c041978eff1dd203dc0078e2500d63bf434386710cca19b433784f909d634040f283ef02ae33a4741842c831b06340a68fc703263f52370c62d256d064e7b0825103251a7603580510105094622593212741064e78a81b901163e4c07b806705023f3c21e80c70d9a1f4c3d384a10cda383433886650cb6199c27c8edb09d633546ed84d70c561a14404880d10161ffc3fd874903260bdc15d8c9283271664335418d831a40040c9818d04a2073c74442518cda05341a28251016915e63328667196e12848064193831a064c800429f89d6078a0c9c14d031a064c7d482511e56514c7bd832f0386)) (q (ReplayFast.packedGroup 6 0x11c2a53c6130c761fac2f2c7b70f66179429351178fea18ea86fd117033e437aa52c19903364312879c19d21e5528e02c80b2a9432e2c5ba837716c9526e2ef85eb090952662d6823326664f1417b41ff83fe08043075497811a09fc367549183e608a2a46c06703d61a4aa43c10d04755216047843d0eed520614481cb275551fe0f5820ea8fb03fc13080b2a8f718a434252578796495aa36c3cb228551ae22483b6a8d30a2c15853d98b5e4f629f6d3ed0fd1519e23184a4a5634ac431d54658a0614a2a30c40d0816431aa2cc61328a75024950544f854a4b02a22c5d50d561fc27e7cfcf074d50fe5a384a4a87710dc1e28fef075550e601c840d013950d625083f4a85b0f2c8d2542b838204340c754298ebe1e92a10d43d0135506e3d88800a81f024c14a80e4a817041c08690b6a80f1a5c359423b80ca08eaa02c0d1019e171a390c27f054e1c84a1954018a7216ec2de80b6a75b11049d653f9861208c418053f78f46204c3d087c50b3a4fd62ef8682a7e709bc15ac0ff01650abe15a80cf055d1d669808758a46308cc91853f1898a4fae05681b4a7cf2cc42bf8b2aa7bb0d1c0e682d8a7b74a9434153d98a02149a9eac46127a94ede28093b6a7ab3894239878b101d4f4626184f682871a3433f413d8286006c09e53cb8b5e4cca9e4c30906854f1e14a8328a77f185c3f253bd889617229ddc68d275f0b8c32a53ad86be0eca9d3c6ff034d4e8e29287b90f950e6e30c87e487230e4400f839aa7431f44395929aa73f0d641c9539d8ca217f429a539b85721cfc16553998f1e20029cac7890f6e14942f5847089571344255539388c24e463c48470a71f169c2d0538b861a0bea9c4c2b906220b7a9c0c7e50f8a168a9bec6090a6a14cc02f835b07254dee1848302a6ef12fc259536f8a2a00d2253c4cb094d4d9e3c787f30c7d4d8e045808f259e4d7e231879f26af1e2c23953518c4218fa9a7c7eb0c7d4d2628a851300694d0608f81b4a67b0a9412c53218256069a97bc7c50fc94bd60bb81aea5df19ac2ee863e85fb4ccc15d93c505f94b9615d82fca5b7502431f52d9811602240ec81a4a5af1e7c96ac7ed0c7d4b4e28185a2a59f118c25452c58036085a95ac4c525fe039404881b0a02712f425b500d86ae0f4497347dd8a961eec3ee4f3d83ba3cf404d500980b202c2800c05b04353fee35f876c9fef0d4c1e38ff387523fbe35a80789fd3067c04d4fe78c3a086a7efc4c303693f6601f83c107523f3e35a80769f97013405844fb891a13d627d867709e93f1e14782b09f8b040402992c49f8303bc0228413013d3ef602883e301053ea602a813e89af135c1114fa3819a0ac27cec03d00f1137e24e84de8abf00c408a8117077215662ac855f0c1d3a2674484889f3338cc0d6436386c60d843074f93811a0a1c9bb4f8da6de088a7c5c35d07253e1e1ec80809f0b10e43bb4f8380da07340724e8380b63a0c3f04f8180720f2c20980771eff50f404e4f7b82023b6a7bac01b26f13b6e0278eda9edb0a44158432183a20c827b4d3850e0607727b2c31f01c93d860e88f349eaf0d2c1d34f53822605527a7c14f00624b9a7a4c1df013a3cf635f87029dcf112c7734f35853a4b5a795c447076d3c9e36b86c09e434f3c0ef4f1f888e4b9a78ac02f027d3c4615d82f69e1b104c04e4f0b87be0212781c2cb0e6e1d5c1984e9b8a623a6a77fc7a309453bee138867e9deb193c29e85949de70ce433f439580660e52777c7770da21ac43ba8079000e0e9a774c77726cd3b9e14e85c89dc707dc10b4edd832e050276dc17326f13b5e0e884de8db31b6434f4ecf804a085a766c0cd06553b2e9e680789d8f11241ab83b29d8b1a9439a4ec380a24de275ac5431d5f0d2c1d44ea98892039274dc35707a60e5a3bfc77f08b93a5e1c485bb25ee14ca749c531072d3a362428e898f3217c2743c1cd02a53a0e01781409d034f34a394e7fa79a01d273dc357072d39e6335875f06650d761ae835b0c1d39ce14e83289cdf1abc3414e61809e4de272ec28101da010c12a8e449cb3044c0a74e558c9e1652363c0fb0d8d393600f92d29c8b02249cd421d81120872720c06726bd38f632e93bc9c6f03ac9d641118876044234ac0690d29250e0dd938e90170234a1d480781ea523236ac1090da9201632e93ba90070224a1f43258cba0c923ffc61b25b11ff633392ee8ff301c44a147f7837652823f7c4371e791f9e044937c89c3198c9f8400f801e13823f0c05b042d1f6e32e933c8fa701b497247cd8c364b3a03cc06300f101d6031807480ef018c03b45a18cbe16822d1c65f0b45167e32f859e8b3b197c2ce44ab8cc212aa253c661094d128e33084a28a531854294418f8116063a04fc089013d06460458190832b022c0ca43a980d20ea204dc08901350fde04783f6874f01a41d343ad80d20eb21d5c0690755088e0338222829301940a443f5811e0fd204ec08901390b3e30c82ce859b186416642d18c320b4223bc61708ed11d630b847488e7185c23942cb8c320b2a341c65d0d050bde33182f68953198425444a58cc2129217ec66305f90bee33182fa85f3198c17c46418c261902238c61708e11a1632e86848d131974344452b8c2a14aa292c6150a49149e30a85268d9301b436447c78fde1f823e1c7ef0f851e5e3f787968e8b) (q (ReplayFast.packedGroup 6 0x1b403590ad235e4a241e2807100d62304456847b07d60f9c2c6858b0ae60da446588cf0b5e140429287bd11d222ea781c2b91e0541fe159907e9fb30d2c7ec556ba7b24e9c165556981ba03642725531aa622302ab2d5632aca40b4036806b2acf0564822556580da558c0359060aac7558c0ae815f2209558e88f815b22e955860118017027d557e0ae91f6aabb231c0ed88a6aab7037406d807100de18d42e3856eaab301c49315557865a5512aaac3110d12554e19895518ebe2052aa7c4bf035d553639b82cc92b326fc0ed8958aa9754dc1cb554987462302aa3c4c50725551606d80cb05650ab612f82acaa8712fc33f54cba9964feaaa0c07100da01ac8cb908702ba47caa9fc853106a0e8c421553d904a54ee0a388c0aa7316f429d553780e201bca9ac5110ad954ce00b8025043554c6412952f913654b445d49bd824a26f2a96c4612a564c1c97d552b82524ca2a94c3e3010d549e00e86f2aa4b1adc3b883c5074e548e0038076aa2b0a0472046958d2a088a343c0ef038a06742508f0d0d0e5452a90c4bf03693b2e22e8ecb0f05547e02680fd01013c2e0298f0aaa3b11241d9471b81a21c6aa8dc41d2a330d641ff55178e020772a8ac109033a0642a89c1fd0de506562508194aa2301741cc550f82360552a86c0fd01052b661f684b495631f943e2859c94c31f143d0451f8c2a1cd439f86a50fea147c31d4a1395622984509812915b12986092812b14c12ac65218ab1024e31eaa85c06d00d605f2a84c06f045200ac072479b8f360692a83c6670cfd5416311863aaa071a3c33f5501809e0212a7fc37929fb140c29254fb8bc2178ca6754f9898613e29fbc5a709964fdc2f585e129ef1674a7ad35d0d0553ce227829d0b894fde26585a727ee53b2a78c5eb08de14a2a77c67d036206bc02a80b2a9bb1444a6e539f8a6a14cc02f939ea74716bc28193a30b3953b626584a2a9d714242ce54e98b7e02b413b54e7870a0e3401a43f380360fcaa72c311066543fe30c90fea9c715ec46954e191460b7c06a80d30656035c06a88e3062a171c92854df8c6a536e34686529f1b1f8c98082ca9c5b3e3403c4a078c264b6a423c847114528063c38793090d23e60939328908f211c71688f9136a2804a6d8a06a9bb162429949298c62142495b488d925204ac44654db8c2e5366160831521dd535e08f8472a98f0254a61c4bf096952e61428776a83712fc0d8511580561bca86dc095012216ec2164e2d85be1a3406a80c91c594366a0d84ec9c5b0ac41a34989a54a1a12476c5f111d31e3c238485f8f1e17c2423c84710bd239631f87eb0b661eca42fc2df11d223b442f80910052006447281410256246688f91150336430a476c62711d90b7e4c494c305be237486d88a3123238b4160862711d2217c472812b20030b3439f87f50c7d38b631388e911db18fc3f58789012206c40d684bf023e21044764919a956035401586f3066e246471694c72002440a716c85b2972436248cd4ab01aa00ac3798337067a0244049861d0b7a09e433f8205123206b486c885a9233047ca5c8627097e18fc3f587370f1238b44878841123143664c890df05e64362a55c091012609dc13985bd29314e9e3d4873aa23b0ae409282cca2230ae41665103812206b286dd0db11450c963098315064923362bf88cca2034e9c33550d98122436486f50ffa5ba38b2875c7eb0e6e38b286dc2df11ba211e42394b910b6264411988d69343140c29349918126436c4c8819b033a44724c8d0db0122024c85f819921d5262606a80d3012a0cac03f484781ae03540698021012206b40d892b5023e12fc4d093fb0e7a1cfc3c78847131221044c848478cc6184c42349a18cc6184c484890f123216e4a5542df85c6532416f484ba9962102423c5b90cd52106231847285bf0b8c16f882d908e212c416812b1081212e0938125121d211e4118863025221d216fc84700520b8c00c81392986024c420893b121e0b0416687350e822684319814722060b7a423c85b114600a417180190272035401586f32986211c42549bda1fe42d40cd91009097212c160809329b20b3439a94d72206051c16b89bd03124442881d10305e643faa6cc919122a06240a390fea9af0b043a093c505f206244de94d58c664c4a425c2c1105a212c16681890e6a43fc88893c505ae0be2423c2e3012a211c25b845f0582533c44f54d38e7a1e3c2394847858200a400c8139097612f4423891d059a1cf43c793291385211e160889f059a1cf43c79329108e025404881d708ee42e4892840f117153463198147024e121c9838472a99f11cca66c2cd29971cfc3c854c9812200a400c813f0359531e0488093298b09e48b4c67d0361436686c82d721fe45a40cf90d4a987034c0148154a1b302448da9111033e4362a60cfe704f152fe3e2874c8fb31f643f251138fca1ea429250db8122024c86d91b7033e444aa52c7c50b3d3fde21d8ff6a9330064015821aa6174bdc2cf48f78b4e16cc47b51218afe149a877c6632931437e04890df294a44840ce90eea3774c2c40750dfa1be46ea88bc73f222d52f67068346a9770aec98a54b9805200640a054b7899612923f3c03900ee50f43f354b5812252ce26181b0a9631f1c40754af81aa032415854ad8d561f92a55c46326af4d5c3f154a9a732) (ReplayFast.packedGroup 6 0x40ac22d807100d640cc22d902b0936411a83ec07100d6418c1de9064a08f01c4035903b212a0f24852503b878614be1de909c893755dc90281770a5e0eec24d5021877a408281ac3bd20f914be815845b00e201ac2979033a10e19361de90848a5f40ac902807100d614bcabd90328a5f14bc263920508b640ec81a864ca077008c00b84c328e255da326c52f08b640ac814847f0c9940a6036806b077a411a326d02b240a40ec2979109205219fc32689cb1392161416b87daa213131c06e806d00d6009c3328ac9292a11fc00789b8a07701ac01180172afa386281ac6750cfa13e2814d02b240a01bc03590732af640a2817c15d1e433c8403a502b879640aa04fc255013d40ae038845b078a494c902915102ee01b48d1902f23fd2566288853288b70eec0138017072625649028023002e55f422d502780de01ac07c905ca04b38dc363d545067b0cf433f445b8a5e1b1c21f895900d60f141e19039221201ac8158531204e116c812502b8112023c80a841d20694096035806f205207ac815806d204a072472080dd01b601ac29e85c92075442636383c512b20f0c0359039240a193c8ae46c792b214bc9d3845900e201ac81983cf22be0eec891957900e201b4884806b2066057489c81c901ea018420486c7219210748ac94850d623a4c527912e8d8f01c4036910900d640cc0ae9139039210e407a8061011200e45f2821d0e0e1b1c0f29557227d44e6037807122720a04144913f229e0cdcaa253a792b255ec9024edd862251ea4e7c73f05a125662978edd139e01ac90284c700de01b41e283c312b241cc822847f20c213ac9d384f90c920b5c4e487db13954e9e035806d274e411276ec52f00e245148f984eb00d601c484395411dba47ca4e7c3bb0a5e01c401380170726130425e84192b120f1492f91cf0942273c27591f2ab1301ac0138017072612f420c84c12112414c25089cf09d64182902c52f098e01c427a9589240a564627588c6ab13131c27a9588ab1b18ec995d32b0599562e06d80d90d1e0ca2ac4c3c500da01ac834904b09d64e9e23f89be8a5f562c1e2852ea51f07bc720452b8b6e083416893a70a5514be947852f2b16563403883bb0796562493c558f850a4ec2ac6c3c500e24984345868f05cd562e297928f00e201ac850806b07760ef484c958709fa01bc035907900da412c06d80d90d1e0b5c1949092a7db4fb49fe558989fa561e013801709820e4a397c70d0e5d55ce88b9110a42b009c00b861d072d14be90a852f00d655ccabd908caae714bc94792152ae60eec03584ef09e20ef4ab08177031a38e48429585ab0619faac0c0db01960ac2377c6ef198955ce90a852f00e201acabd9086a42b14bc22c80712ae65604ac281772aea3b7600b83bb01e201c40368023078a0f3c8cb926503763a4c90a8a4f0d6e1c1c76e81deab0b55842975583804e005c1cb85bb07255606038957b078a47caabfc3c523fd55f60bb813eaaf705dcab055738046005c0ab813ea2bb0eec2cb452f88b2231cab9807100d640cc1e7915f22b655dc75b915d15860eec27784f10a5e19faabcd5770776009c00b8392aae70f14ab9502f82ba2092815c06b00de40a406d80cb05120a048179455205555ce035903b01ba036c2e3556d8a0616a4293555d8a2214d2aacc5970b2a144429c4e3781b6032c2cb85bd056115be0458e368ad715bc2fe856aa36b06ec8da5195a32a05748f84e93804e005c74955338a6254caa9dce7f0d8125ce0cf8972a37b54ec8de819d21e154ee0cf819921c554be038806d22ee056c891548787764a264298492a35f0704a4350198fd61cdc1654f279e4e406c0ce904e9e4f067c0cc901892e70274793813090a746bc429864f12e545eeaba908692df008c00b8157027e55924acc07100d6421c1e1908e90a7214c94489592a5e056c0ae8157235e01c4035849507d20da446388bb08c24c8c23a4959aa5e4a24429815b02ba2564038806b12de26fc1f4899d06d213b498e84769fe7004c0028ff290a70364429928901ba01b4aae84e522f554be429928900da01aca97955d207954bea9d928892b3214c944952f293625640a3953180e201b4035904d07864122a97c07100da0f3c1e291ab02ba481aa4dc07100d641ac1e19064a5134a24947c459118d4a268d78825092222b2429d52f10a60b8c4124853aa5e1a348d789730ca618d4ab4928f10a6556403795732451214e4bd849110a5278601f807707021d943594973aa6246bcab688ad12e6161ca98811f2512278422c89a493c311644f05289879655e24f2c461264d27864df89e508c24c9c983847492e7009c00b91af2a6255b41cb811f0ae601ac9448973134a27841bc85af137e118423a878d0f0e1ea43c9852529360f148425289a51255b60118017092204faa98d1af2af654c42488071004e005cab683972aea22b2abdd52f235e55ec2488824aaf754bc036806b2af605ec41a557b80d6009c00b9579210a55b41cb557980e201ac1de9086aaef01c4abb83c507964542abbc07100d640cc1de9030aacb01b40359564aaeb0f141e59252aadb55b4463452f804e005c2978396aa5f54bc46055738a8649c2947c07100d655cc94783cf214555ce1e283c3216555c62de867eaadf04a423b51afaad246baab6c58d2513116445651af80e2))))) (q (q (q (ReplayFast.packedGroup 6 0x41c0f88149272e1c140ef819920a107c61dd842300d601bc90a80dd01b211fc83d84e509e2561200ac45b05b61e9c4388881043a1b7c1dd9215020e01ac03089bf2b0e560c0f890672936005404783531d261b1c1d1905b20be011c0f5828109ad07c61dd8881004e005c40f89bf0726102422d82db10e20874ac19587091e13a41e184370dbe48540ab810700d608ec1d1839f08fe120c23d83ad0d5207c404790a909e219fa0f8c0f9037610dc083806b00c21b3c1d0896726ca527c0ef82d50ba20664a8a93b103e2206c7278e53256d206e1fa83f7094a29842cf46a988b60b6c3d388711102087407c81bb086e1b7c1dd921502ae041c03086a9011e0e844b3949f03ca077c16b83f503320cc4a1484a48d5301ac3639080875b0b6c22d8107103e055c440821d086e0f0c4df848f077608ec23d84832b06561c90a836905120a0416d83c30dbe0eb44d986a90b4e27fa354c5d527261f5a1d6c63b0fd61fd43c4875f066211c4a818952847703e40dd84e9103627240a4939705ae08ec382828103ca1aa43204015877610dc08380dd01b601ac03090672936023c1a98e9320b6011c0f580150eea0eb4a37906c937f0b6c40f83bb08b226fc23f9288883710241c9421d91020eec013801707260eec440802701ba525490a87a70832106c363881911021074204887105b6116c0358e4720be406c21b949b01f608740e0904e843b0104035806f20ba0a04030821d04aa54cc82d4e4791021074204887102ae116c08382db00de01ac03081bb1c8e407480f80f908b20a044b38f2703bd391e0dd815708b6010407584591e91281610b85389117186c24946df81b603649ba807e87431b7c1d09448910301ac438888b05b640d483e8881050203dc0dd815708b60ef422c8a0503be066482a4723a8661c8ca4b4a058376041c035806112ce022c82a49678e0a1c049cb877707430e840a4488b90e2207c3d3815705b6116c1dd806b20fa411c0dd864f1c6e5604aa29559049a0cb413590210082067c0758f3c910301bc03583bd20e921c61e282da903f116c08f950b103e116c0ad8824909b067c0cc90e6907b04ac4ce481f903e01ac037907905ae424c035845b023e01b40be82db07760ef422c9099109a561cac584fc906f0984158481f80d6116c0ac90688f4f116c08f956500d6116c036811f02f620923bcc7110421108e013801708460e4a343c1c908fe0522240c3bb09310dae1e583cf24f50b6e16d845b00e21a1c8f9877923d60dacac0826f0902032c00b80b100e23c6c0358cc30d8e22d42618453118d1206ac0826f00e23c6c0358cc30d8e108c40f436b80e201b48bb810700de479408f952f00760eec0308027002e43c404480e90f4e20dc360809b013a0934204848123be293c0f586b30d2e0dac1c991fe906f01c487880e9023e54bc01d8e7e903f0f2c8ff47a780e246f23bcc45b00e21a1c16d87a7237a116c16d868700e247cc3d3819700da45dc08f952f00de47943bc86b105ae1ae439986b30e1a4e0c14080f300760eec0658017015e093415383330ebe207c1e79206903f01bc03891e52a5e3c6478e806b00da207c8ef8265104a47a40be8ef52761207e12681eb042220762d7866a8f4f01c408f952f00de47943bc86b30e1a1afc01d806f00e2479407983bb0196009c00b83cb079e55fc9038e9307260e5c8ef84090a3a07ac04e821121e2093421181af015d1a1e22d82db00760eec038806f00da03c40af881d0d0e1e9c0dd9189231e0f2c1e784590ef2468c8d586b30d6e1c3438381e700da01c40379189004e005c7498397230214740f582a504211e9e16d845b02be03c401d84591e411a1e40e82db01e2116c01d807100da11643d38687232d1e9e1dd845b05b620741e583cf103e20dcaab87a6906f01c40358cc300da009c00b8ed9234646a48d5864f2a8e40923d3c15f007606ec3d3481f903a0b6c22d815f023e01b4035881f02fa0b6c22d815f103e0f2c1e7849b091e21c443b888b08c2189431d93910fd5207622d82db079606640cb815f01e201c40358cc3019601bc0368061002e3be48de91c3239e45bc8ea80b10376108c20e842523b21b1c047843523921de414093528d0f06ec817449b88b22202240c0171d9d0b6e038806b08b60b6c832849b09d201ac038806d209206ec083815902924e5c38280f903be066482b436d833e03ac04e42db80d601c4850806b00e2116c036904905b6056483242db85b601ac038849b210e01ac0388e4919860eec24c88370c9e1a2c2609585208d0b6e03580710936116c1dd80dd0196009c00b848f06da0b6c27784bb0982130c851839307fe02c482b9095213e408c024868686db01ac038849b20ca01b4824848f09e2428c240849b0d1e01ac0388e4b1c8e036c065907f0ba24b6c3d98967140a2034197868485b7116c0358071093641947248cc30776032c00b84f90cfe131c41e95830ae6425416d8197033e408c05885bf015d0b6e22d804900d601c407c806d209206ec24d84e9020e01bc83b8e4b1c8e01840ef87050dae04c4230836d05aa0b6c24287950f321f7c3f981f10c82207434d4f49833e3d2241ec07100d642942c288d8906f20f41dd807100d6009c00b883707260dd484a4973808203ac4b9449b80d601c4832959100e201aca4390a088b7) (ReplayFast.packedGroup 6 0x3b3e222829723d5298676785d90bb6168c53084a89d9f4ccc827930d1d9d080610081f50a6947ae1258033080d44fe63b913f18fd47a631092d721e547962bd9504a3bf0e24a6e51d986d214ca8eac63f0fd61cdc3c49032a39308141b48538a3871bcc2b851bfa03219028dec739222146ae7038de50cba457a8d1d35f21e544fe89f8c82a31f15fc81251898fd619028c0c5870a2244e28bbc5010aea16bc88949598b0e25628b7d39908e9457e95c90f2a2bb0c243e39159856e0c0a8a8c4cb21e62d1c8a7c6290d0544fe9fb8c78a27318d42b3512fa8da40b2891d30105a1442626584cf1b15286609581291431440694e8d90a1e7118ca7650f188e20ef424250e788c64b3c9878470941f04ac0948a0ea153495c84550a3803e086a4f7c9ef03054286155827a8287186c0a1509f857224a2840c1f50a7141fe0959328a0fb0de4979507b8ae215a42c592e6a0ef11646a55075891613ca1c5c38b0861414630c8dc71ba216bc32e9050a0db1cfc8885067857204ac99592a0991b32b47128c8ca0cb4e3c831c7c510221a1282fc38f042a14e282ec12b08c22b9a821c65d2085416e98082cca0af184c30b8c80a0a31f8c9809110a09f197c9c050478cba1ecc3f593fc905705ec4155043a71e169c97b50418fd618ea81fd11f09d6452281ec615205d40ee2c08f48834707640d1503583f20a4c125502f8cbe16a4817503388e617bc16642fd8cc60bf2817c503270140ae30b812b220140a632e862125b5409e2d78dfea04b502432050239e4613ac801502185ce3eca80fc65d0cbe32b280ec5af0b4e329280dc5752ad53b2e07a8eca9f27070c7c94e4581da391216ac0eb05a9405e33c94c09fe718a42a44fe981ea54927e5c06729013e0607a943a8abf11242af411181ea04424d5c5a913551b7e04886de813f010c04f4195838a06527a4c5a929fd3cf601e947e9e1b03bc7864f3588c25342793c0411fd112ae23284aa9e4303bc7c0480b850e202a36ac15f0da9200e01c880283f707ec11543f5886a0fd21b6c04106d93c762d494649e33169ca754f058aea4f6277ec3110d1139ce0e88e728ff304043fc47cd8d161f32778c08b011e3bf40468ef128823c1277cc0d900d601c4661866501ba44242738cd49deb0134a864e539ca602cc00e801f048a038c2004ecf8bd612a2749c4b30c1a0c1a73fc08b011a4b92729c0cf01a2091401984009c9f112c14b80e49c97111c8064e47a6060b3271bc1a7025626ba711c65d0cc227724bcc89d12f22352710c20d04b51ab635692a292f3023c046938f0b4a197c30c92f692db122c4bc837b12d9387e95782589c3b0a341164dfb805e006c10d4d4583e608aa6a0c60b0ad927fe079869493df054c7a981848edf093c3b746959fe61a524dfc44b1dad26ae1bd946492cf169c2d885af1af1254e2d98c0a909b213487991be8fe716043f949218b0215f42c28dfa91030f141b548718af62db240fc30704be1ff240dcb6b0fe716145de47a786f60de45b1470f8aea16042bf8d448dd3350c2bd8d40893743ec84e803909351b7e03580fd1e69146607e8fca82cf013c089816702750d76307835d0a3200d2363c62126761a0a1fac34d08160fd2354c307065517162a8951c8b8707e4711449b81d2508403a448180960f24291838088b72a1454b820d150d108e0e68328877f170c07185c4875b1a1440787450f860b742f6854a85b70404a94423b803e4b9a0f8c5b50a49042e15c92b6802b01b4085801508b607c4035811f02fa45e40af882483e301b4035904a821701b4035801505b6042c1e2903c82170b6c1e2801505b60eec013801702160e4c11d410b88b60054036806b03e2405c0cf810b023e126c1cfc4c5036907c6035801500da38747108e1f02162b243d382db077608ec21183c32a621164327902513de410c32087eb0ba21eca0b2c6c10e1e0842085c01510e201b4035953105b608ec0859533207d042e036801500d621c41dd87a715920b6c11d92152b0e54c4327845b075a07c482180fb078610dc037904100c2011c0f5882511b22064460828107460e7c3129515044618ec38a87e90fe61a5c3c986e9021605940df8486875b54c41dd9587242a13a4036806b1592009c00b903d072e0e4cac18e930a3a102481f83ad0d8e410a1d6c06b00da01bc82081eb02ae0a041d6806b00da01bc82081eb008e03e406580170d7a1c04385836d0422405c12682a5015e065c0f343ada706552411141f19c6e07c211dc3c52051005616d83c50476005440f845b0f4e0b6c1d68159090201ac32786a9077e418a1d6c23b002a207c3d382db00d60eb442a864f20750eb600a881f077618e424c423b903e1e9c11d83ac89af118c23843ad8776005440f87a705b6116c26b83ad02b6009c00b83970dbe54dc32384988dbf01bc03586a90dbe150c82e46df935604a449046a980d641aa26bc45b02b20eb600a881f0f4e0b6c1dd8027002e0eb4323954b2a7d0eb600a83bb0932207a1d0c683254e18fa16ac0411e9108ee3278015090108760f5951483e30cf4177401588b60eec0358027002e21c44408015012e07c4ac38393098a3c9c24d41f1843a220400a80970776009c00b83932b0610b200ac2db08b6207c4388881043a1b7c037806b002a409c80e845900d601bc82e81bb02ae)) (q (ReplayFast.packedGroup 6 0x33646d5c5b308b22fda66cc38919b22bf2693c6612b0133661c48cd899f7457c61c4ce588b2339266cc41d06d218641cf811f20ee1974a104afd88b2349a57bc7af06b22bec30c8df70cba2bda57dc405097e394ca4b4af7985216cc6d083690b76106420e952f1bae118c3f1878b15cf4d0423a47af9bc645443d7895392a62b9c22b8d8695cf300430c865d0fc64c0477f95d6954b115c676495388ae355a3d7d15119b2378c33384bd0b762b9c4a9959115ee16cc61b8143154a04ac5f781d90f5e305257bc9530b66419c5524ae799b20fe41fd91511bc62bf45738e07097a16ec4ac83b920ee10c42c693e507d12b9e6f18cd922a212f42dd8afd1b561864333865d0fc61e2c573814315f604aca7d4ae7a2a2378c66c84bd15fa36ac30c865d10021bf499992a50fc61e2c2dd91a312b22bdc9948ae719f607640d4809708612bde0958af72baa453a8d1cafb025653fa6d5c5bb0c3236c46d7865d12b24ccc6d592a52a66453a8a8cde31b4237dc5778619185216cc32e87e326023bfe095911099b3378c66c84031802111477f95dd22a13bfe60086191b42375c577866108c604ac9ab4cd987da3364ac889530b662a9409591a299b316ec77f83ed15fa1864aed91ab12b23364ae455db9b6236bc4ac8cd895fb18648148db120ce2bf2ae6c11f035d4406999930d2201378e6f191e9897e525c72985bb2a5d378e77f91e91bc6100c600844522a34ba430c83ed2bb6186432e9333254a45448d5918119b145466d791812b99378e77f861d0cce16ec262867f1bc6254c8a8868d2bc316cc61b5151ab22454434855918b6630e28a8c95907da16cc61091511869378e1f68de30d1a36bc6f295911c0d378e30c83ed0d222564aed8cd98c32197499992a5261a57348798de319b2453aae6cd9b2b9a36aa8f4d1e91dfd577630c8c012bb947a6af089530b6630848f48c38abc318648148de72bbf1984a2955dd87da40a4aedcdb12b93379c23195c89dff18641f68dd7185216cc77f55d9ab5606ba1aec667006a0b1c1ae55d788ae2b52aeac4cf15cd574e267932e9dff3bfc6e045298cc21864ae487e30bd611943dc8dc7182a08342944f0386123c0aae8c7370f29573e1ac8404980316c42d98c00ab9b132c8a755cb8f2e1e7a77fc4650cc237dc40084d11dfd30be2d985af185d572633088010f464a74a768dd0ab8f1894a14505b854a08347815001a0b617742f49000ab8b015405755c3841a4e6aae0cc390b6e3802adfc46509454cee265933aab7b020c0c155bb841a2c3aadcd4bb184556de68283111bd156d610695a6ab67083458b4dc389a2132c6e155b1860e0c0c14a8244a0b7184c82d55af8c020c0a31ec6130c7956b618483049c8f0ae40928e47034d56ae08f9110a0b750a43f185e320b51d7637e875cab5303dc10e55a78c324e6aad2c311258153aea75935d28f5303e30c8da92af2303a840d0810489568e1068b8aab434a746c9559f88ca364aa7ed4eb26ba453a474d4fd11d21ef2acec4611b75566e1068b028147131405155998c2e1eca96fd2df29f9457e32e86171842457c61455978cba185c6b9915f1ad9565632e86171bba457c6f551c38c02470aac9c12908e5420628a9080a3d30fb48f4557d8e7e55f2ac8c61723d246aaac5c5b52b130deca54558786f211c2ac2c667257d560e2d68800ab03118ca54534f85721f7c9a7557f86f64e526dfc4d11b7d53c6a7892b6aafb178c165557b825247528dec1d92379468e61091a3185155e610693a69493049c52455778be617d42b3556b856e0c1aaacc47f219d555e1189288aa97533423b5549843a42f2a20d4410f7938c600e8e30aa8f197c4d5554188c2534aa9fc2b90c621a92a9bc5a90b5a2f6aa99c4cf1b214dbe29d8535071e4dbaa98c65d0c4250a2878c7990f1e18ac23084cf21e154be25e84b30c1218343fe8539083a06c2a92c60b0ff95456230950da9a64442a54c6172951534630b94d1100154161069019a0324a82a7fc6171c0e19743f1878b29f74ca46e754d18f1e54aaa60d4cd2a551bae0a387910dd605827a4c5831e9115de3118576816f015c05b54bb841a526e15c82ca93570dec2d5861710021f8c817877d0f72105c12989aaa92f12fc74949cf939e19aa5ffc5a917fd521e2d685ab17a1394e72981b0a7374e6c335548198720834168547fa8fe16dc2da8c00a8ff30bc2dc8d7897ff16b42d58bfea8e30264400877d082d39e61888e78a3ab53ec8ea51bd862246f2a36c12b100250cc166878f0bde11d2a32c5ab0b5235eaa20c78f08ed50ee2499226a2570814165511ba23644ac0cd90d28aef15dc31d54338e7a1cfc3c7866b0bce11d2a14c61925b51ebe26787aea8434e6423b5415862232b2a04c35f088210029ecc3e500a60faa9d8c46308c236da9d3c65f0a0616a49c8d2df0a4d406615c90189563197c28185a915614e060959362a6eb18d42b8535f8c56134471e535381c20ca299dc4cf1b6d4cae31092d4a62f1f2c3dc94fca61f189496d52f7805e00c412580e3080d4b9608f93faa31f16bc8c752d78062007c09f52d388c21f1a903c1290599009e0139206a573186c345867ea55f505431f52898b524b4a93dc47324af047c9f852158c5a0c44342520781ba101a902d3171e2147fe3318619297547ae23a878f0f79) (q (ReplayFast.packedGroup 6 0xfbc94e8c16840f1864aa9934110021e8c231836905721f8c980819705e224a44f692ab06de4af404584cd031e1bc4103961129b9081e4fd820693db3604288858923450ce61b484630c324d04aa987e3260220043d1819705e235d44f889ed18560ce41b792bd038a584c0c782b7059658643784ba9aaa618649a088010f46368c6d78d5907de56822dcc2010b723004b0b8ba8a9db19d429d51c983ea54922dcc201239216e29b3c6930ec60e02950c2050a6d34de2888536930308c4ab545b98b7258524bfc20112fe260469b8c7308a6318a69bc97f040234d6af490572bae514a5fcc28b068926066368c5f194231e4b008c9292ff08049b394ed1a6a554c69b93410c3219ac39f88010f461e3c0cb92a108c6186417884731a4e048c096837506de26044bf8bf91a924af495584cd031e1bc4103c69b040e526a950d2991a3d34d630c8c011a6a1fac9505619840e1a6ab0bc65f19b1472633096150b4a189c8e456158cc23362b00c37517f7189c5fd54eda9da582cb038cd8a6cf4d9cb008d2908a63562b00c5b92c0233629b3c5b92c021864a298da29a6f34dc2298d6ea393118c30c82b90c7e1fac39b87890fbe0b2c26b84ff23912fee9b384d68d3f063c34c869e8b732fec2dc85ab18152fee6ab85ad17f5584eaee87fd0a72584633e81aeabaf521caeb8bdcac1f319c63b913f98fe0fbc89f43399aea0ce46ec92ab1be9583600e8033072534d63c487b30cc2179c32f8d3508e1582e330865f1bad5826aee87fd0a69254e32f8952a5b74bbc39f82cb0bd2178c96d54b788c652dab03d6070b5616b45fe56079ae616e461455978a2a144cacb4d359ada0dd469a5605abba16ec2998535070e07dcacb560398f2316e22c8c5aac03198432f8d9aabff13142dd80a9071e10c21d6c62d075957e615c862705b9577630585152b6154be18183052be20b1caee54fb898a16ec30e86670c1e53ec16492e3080e10b4048959501b2036c1944595827e06ba19ccdd908c6368a100c339256a57d426285bb09ca035c06e83f9088e112ca979013070e0e241c785ff0c1218342358035060e170c10085710b2957d606990f2aa5f0fe421352b58b7654bca615081812202542164a0588c252a21aec01510690ce65028389092641441ae95f504864ad419c9080a56b0e3c1c385bb2be257e41825081871e4204011806b00da57fa840d08101a6035406b92b4a1030e3c1c385bb2bf242027a9c4dd24d50d76502838909260e3c1c390512bea090c7a983392be256bc1ae55f1804257527a9c38f070e57c47a995b0abff060c09f4f53859204fc9718f53067e3f140c195fd80da57527a9c31d063e3d4c95a95fb80d6060aaf8c38f071200ac017813f2bf60cfcaf88fc5030557ee09f84c5063e3d4c97e95bcabf30804aee435d8a5a1654afc9597004611b41ae55f9805e11b4a7d4243898a06ba101c0250406090c072435d8c3a53ec1ae92e300de01c406d85c70ae157de267952cabbb5774acb55f58d224142af9c02b2b61492e8cc922705ae492aaf8c15501be4c12840d595060d009e0138426940b16ec8408033003e144c5025081898a16ec21385bb098a10c40548091004e101caca80e321020c1aaf7c91d1236565a62cc45918b157b623292faabd714242cf55e98cc2197c64c55e788b23172af2c4c9191d578e22184e4abc3578464e84c91921578626784cb1909577606d8244abb7161458f50258c264092aebc5b918e15756181830501265652ae4c0930609565ead89595858e0b2401a5591812206ca98ac619262956061528c36aaa7198432f8de4aa67132495e52ef8fea4bbaa92c28b048953fe6008c291bae342c1528661258153ee30e8667058e145430754ed9aea115469e54d387de4fdaa40c5a72b2151c6267946d8c561a0aa14c5a70b663082a10c5a72bc14d069a085ab0b5a300a9a0cc370b72361294dc3090b3e08c418246578b0e195a600c5a71801477e2678cf8a357554c3424cfb87de4acc67d8afa99d3485467451a3a25614da8afc5332a4a14ea8a8d44527f9448e2b685692203112497350f381be0744982505d8b76477a828c61d0b7656126f5d2150622554a6f1c5730ba936ae32f9333261a1f943e284cb29da17ac2f085a31c7a33ee11895ac95fb08149e04727a2461c9a57dc59d0bbe1a124d6d4d3059d254e32e86611bcd1ebe30c87e30fca4c0439482cf0f5e096a3adc7290eb60cc23d7c097268114a63d78953135a2bf457d836526ee1ebc61783ed0a5233ecaca837b2b2d33ee700837b1b0d2bf626289530f5e26b457e84b30c1a0c0c18481af023e414499493d50f22380439f948095fb0fb43d78c2f12a626b467d86192b92186432e95c32b292bde2488e1a8a531ebc61783ed15ee14a46f34af78c321974999930d21e62ea2577c60d26f638924d6cc2f0c32302c6d88da5041a2bbc25f9497135a394a577c65d07da44046cd49ad898a26b4605949707f212cc6c882310c1a0c0c1848e2525fa2034a078725063e4a6c67949538f5e30bc6148df71bd61974ada47af95ee1ebc1b4861907da2bf46008953185237dc5778d730cba51c257ecaf70f5e0da41c48de31b562bf483b86190cba1f8c3c583692952417423b4de38c3236846148df715de16cc32e946c99b3189ca144af78f5e0d6457d838915ee) (ReplayFast.packedGroup 6 0x95c63586170b7224a44a982572bae31d462384cb17eb4ccc9528efc8b73095c20489532bae2fd46518c9f18f2324c30b85b897eb1024aeb895317ea0dbe89f84092bae114c1b78c6097eb327463b8c5d0c2e20048788c849253095c34690512bae190c6518c5f18da31e46498375193e135c3c687870f8a4a9467d464398b2190c2298c6529a63182321c45318b90dbe1f786171b56114c632425798060dbc321868d20a2095c25f89fb125256c46a981af003a00bc684813e925312fc3068601059212dca6d844305c6100400f859484af24a422b82569253300c1b7864304ae1a3482889531252361c6ab8d6d0c5a0ae460084630c324adc27f8bf49a131244171865892531a348288c0112a6186499992a50f0a34644948d0922123602494cc010c32254c99992a51252346c6ae8ce91ad5346eaee8bf4925318646b88d830572118c4944d1992a61864346905118024ccc3c985110c6a536c5bc82e317ea353a321c20106de1a3482882570b1a161c68c89fb098e115c30c8c010c86197c3d9880d08b234848a78d1a9a331a34828858d180218644a987b3101a115c22c8d191abe348278cc45716f13b8e24882e49a9f353c68e8a589bc701640d94d1d88ca132497d49ed8cbe1ecc3eb845718362c1a321c4591a390dbe100864313da12fc4fd84c72bea214ca928ce50c1a12dc04a934106dd35de1ba94a89ae71ecc4068d5f899636026adc619213d354eaee95b10ffa007401983930a6d34eea7385329a1b0814ad34027abfe13142dd80272b2e14ca674c4cf229d27b632189ec97eb18643f1878b0cd61cfc2318bf50cfa338eae6847297eb582429a82b7225527b64a9861913da3004335873f2bba33a24f6d5ff0b7627b24d2cce50c1a578c25b46438402190c4d2858d0ae6095c32f861918021ecc3eb845708b2338c60d8bf49a13356c6cf8dad19e30fbc78c46438b7613148408643256a5774afa956919e23b8c29c83871a0356546724cf1898a02a40d84ce5860e4f1c1814643abfe0804828864b0c8619242c685bb2bba3b8c29c83872a5e339430694fa99cb131418395b1052a00bc21192fd2b7a165260dc2a50ba92696100858d04ae18644d28c01183627ec2638cf10cba41da60dc2010b1a269460082570c32254c3d9907718360c4467249a584020abc12b861920a219244d292b5098e340467985b31629340632e8d1518720a947d04cf38b1a33c63d9880d1b0241da4d2c2570402161c828864b134a16ec2c6861912a657fcaee8ee30a720da41c3952f0612306c3c487b309ae50a260dc80d20ee2ff63168684934b0efc1578cf318160a9491d47bb8252530212bcbb70402095c3469051134a2ecc32e96070c321ecc999880d0f0a2ff467d8c1b0cba186499987850f6620343dd82b90c5a4aac34294db061256ba5fec20104ae1a348288bb30cba1864b0387b3101a354c3168d810d0a131c18489fb060a35a41188d5f0942410a4d2c2010b1a095c346905116f611545b44257abba186410089a52c0e095c6bb8df70cbe19ac39f8bfd19d30ae4a4d82cd040a047cb08853497fb163422a8d3e84af2694b0386190cba095c3d99333101a1e145fe8c1b93f6131c34186890bbe4a6a5fed60719d233ec68047bb9aa633ec6cb436fabba0dbc3dd4ae78cba581c10085730b0e1ecc99987d7101a1e1457389fb098e453c5d84ae78baa53bc5fe8cfb1835095e32e89a52c0e18641008d731a161ecc33587e3101a1cac3c58cf104ae27ec2638efc84af30a468582a51b4235ccb0395dd0c32375c2318d090462095c12c8205012e14d429b867d06d22b9a684c619060a0c24a7f4cf18b1a115469d49a58c3255ac32f85a70f661f5c4d28d0d13e6378c61649a58c3255ac32f85a70f6620344d292b5180f131c6c049a58b7657fc4d289eda2be54941c380d901b60ca4a9749a5abfe080430c956b0cbe13142dd85a70f661f5c4d287e30f1619ac395880d20a257742c38ee30a7227b41b4838708c611d4a97811f061206cca3d841d1a124e7c61349a58b4e26946038cf11bc754941528de2aad730a44f38df71a160a94a92865d0b6615cc3ec5525898a16ec8af838f21025812a77c2a516ad4aae1719315025229ca6afc61910021e8c23192ab094a13446af4d01a42a34029cfc2a50b6616ec2ea8573085a14d404b820504b927b660d8d01054a161c32582af077e48ea100c201180627b46398457194127b61008c0320ae30044f6937d0cbe514a9bec45718e14d06afa94ef1beb034427249ed8402300c64f865f20ae30044f64d818c5a1a0a601c201040e300c6fa84bf08ae4d046c08d84a3d30ca498251a38cba197c7034df5980608049a08619040e12fc6fa865f0fc64c04aec4da3888610026c0c65f17530ae45d44c03840e08046008c029a6b0dd49794c03897e57348004ba9ab9a4c524fdc4bf23d212d23f8c4c729851eee9cf937d096d081e100820720ae575c5d489fb1935152e3f887bb0a952ea61038ba9190208046398ca120ae118c65595e525792ea610082071a6927eeaf4945293db4c3c643497f993e31b4aeb95e90b734ccc952878519f51336094884086df58248af82c70592539a103c20112fe16e41038baa86730ae498a42079752118c30c9553268220043d1878f1a4e11cc08f8123025a2f1c19c82071806)))) (q (q (ReplayFast.packedGroup 6 0x18b432e861515de39ba5f7c20b17d618b40138c2f0c1a0c0c18395b1004a0c7c184861b0d1a12fca8385a50c2a170497f940f07f2530c2638e3c97d7185480f8c91195a16a45f58c9d2bc211943f192bd0f1631d42628e5297d732b42d4901f0c2a30bc3068be1860e08c46384a43a5fe0ac2494cc89148611944944bd5804e082c316868d0c3612fc617950708be17fc306846b06060c1cad88309003a2f541718655068e06c40d7849128fa108408f94c3098e4c6c406878908e611646914bd5897e095a4d5c2e3068514a628087de866b34849ae8688841714a4013820b066a26944a989ab17c22fac99d8bd517ea1864a698ca497ab26946b08c6f0c562f525f5cd7d1c02372c65384650992186495e4be19bc236dc99d862b192a2f5630c8be09357343c6888ceb29a6340a2cdc3ef13550cd6013820b134a14a44a9833517aa166a5f0c3111c792f565ea84cb0c2a2fd25ecd5ad1c492f5630a8bd5180a30e45ec8c1897ab1854335873f17aa2f84a5d8cac97c31854999930d07de4a74aa38d9497ab52ec63a459b804e14a41058335134a254c2cd8615154b1ecc40692148b37166c6124335934a18544a98bd51b560cd45d48aa497ab33bc67f8d0717b234524fcc4cb0c2e1ecc4fc880d27e92ea630a87b3266620343c286ed8996140c37649f989961ecc999880d0f0a1bb694d86888b730fb415286150cd61cac12e80970fca1ea478e83690851166e30a89532b8632721f8c09706d20fb421443358d5e51b467c420b804e2bbc013852912a61bb4105933b066a186499d85b8866b32243158683101a33cc3d9420b8812254c6888ca71c0230cc4fc8dcb1bc21864264846526664c3425284a307e218643d987570fc64c0415286330216526ca2783350b36082c187856f1a351bb60138d530a5213745d48bd5098a254c376830906060c1415b8231062218546d58f1517d62fb45f7862d1f511bb629484dd175218545f085290dda18b471e46ed89961bb25f0cbe117a9312e77e8c45a632526a5f0c20d098a254c0d7811f18892f56af0895317c20c241818305056e0b1c122828b052e312ca0a8d8717a9312e3168615189a314c6258fa98a06360423294b097c318b4af086151c792f56281861517ae2f543168efd08ca203458087df130234825d4c615098a14a45d48be09e2b08343d74ba9898a254c5d44ea984ba025c0d84c458c2a273a5f0ccad17c23244622878f1ca706bc08f93291905387e26584cf14d136ae26591de9b0f0a949224d83a0c634826b9cf7120f53486281859e8e4f0a94aaa425b841a1c9c12d49a1841a096c69089a08a5314a46b8cc2f0c1a0c1c68c95f519c9346625f8e53096930be25f9377096e57d4af14529804e14a4577c5a7185d14a65778cfb1a3218346728cfb0c1a0c1c2e182312be617fc23486090c3212fc01380e121e63dc425a907b07da14a48278d5f8a122ee26a9c5a9185d346667d860d1a3233926a7c65f25bd348639587be9a3333ec3068307046257cc5778619097e43cc25a83ed205e14a2577c027203e34646528c7b2a6e185c3d9880d004e329c6448aef19f506ce09b80a90365346601384bf203a185480f8cfb0bfe182430684692be60c1c1818ce50462170c14a830901c243cc2e381af036212d483d811f012e0fb468c8b1d1a362f849ea8bd49a370a9470f4d19990631fca758c7c99f7404c9bb83f92bea1392679c61718f5338e330865f184131e6330865f1bb931c63f2850329491d6698f8759059931b639b86e698cb404c21081b098c3007478a4c5fab96121a62ec0711d51316e1068f8c98b304a419c478d87de0dec26b878d0f8a555c1834c4f86f628125ecc4652a65280630a9578934b2ffca3f490b86f623a22cac01d005e1652324c1292999095e0d78fa9036108062308a00804f192401382570402242c4d295250b1a580a324c649004e12fc12b8c9f17b2185c643846113f73114491c78f19c5192630b802704ae1924100892317ba16cc4fd92b52a4a131c80f8cf293f7095c9be8649804e08044fd9051256a131c42995250c96161c3248bd1877e49ba4fdc02704ae2f424d2c4bf13f657d44d289fb040212fc333934102852f46627845717a1313e30b84bf188a1e3c0d7811f2652115c6344c458cbe560a601c63f254e1a125e7c45716412b9e08d815093db0a945a8497fab964a7248dc15909d9081e3099028804f095c1038c9f004e246c103825726f9081e12b82071926009c48d820704ae115c6354643854a2d52103c02704ae190c4bf95ff040e16ec1c4858d0a66145428995ee92ff190c12b8c791946185c4bf49299b024fbc97d4643804e190c48dc3890b76081c2c6915e8c87190c12b8c8304ae185c2318c752bc24af2321c2572c1e254c30b94871ae516e699992a51b010dbe2218402804f081c12b80270d1a41443218c6d08aa317a013c0270b0e15cc4a9825706de4144324891b193e313c63c8bd90b4e185c2dc491b98b60abc1df891b17ba314c15292429237254c22c8617179e31142d685b9a95a306a1b7c0270ae6095c1b78c9f18f2328c30b8ae686df3004af3836f188e319c638861713d9009e12b85b9004e246ca92402784ae316c2dc85bb098a4204013836904ae579c49484cb10a65492494d4811a4d16e62dc825718da16e412b8c670b72) (ReplayFast.packedGroup 6 0x80e101802723460b3c7018ded1862369c6ff85ad0c2e178c30687b3101a1bb460393768bc70b3c10180272346380c6f68da70c2e37fc61885ad0f6620342f146ed93f2377a2f1c303061238946e442cf8406468c62f82cf185656d465042cf8406317c3ea861523460b3c61d8bdf186e140c2f1860d185e308c23187fd0dd9178e1018c3b2346178c611846309961fc23fec2b90c5a1f1a3f8c30306120ae431687afa9621a222f1c2031876468c6178c1708be133c3fe42cf8faa0b3c15b860d0406317c30a91a30bc6316c1018c5f0c2a468c65585030c5a30bc64d84630f8e1bb63e5880f0dd9178e15b86152346316c65742cf8faa080c62f86152346178c3d782cf1bca132c3d9880d06060c2434442cf8a06080c62f87af0c2a468c3f8820d0cd61f9439f87a9057218b4a7882ce8fe3080c62f8c9b0996140c183823118a51ebe30a91a32b8632ba2f1cc5f0c2a468c25f8303060e0c241188bef0bc632ac10687ae8bc70c1c1188303061212fc62f861519221ecc78a902f101a178c1f687f1263532461818309097e06bc08f93d5191d2fbe5f78cae98e352ec6574c6f8c1a30ba62fc5b70b5230da3d7c4bf0c5a0ae43d78e3d0462131c7494c539b024d742cf47d58406468c3ea8c809897083430a94bb057218b462587350d4a131c22f93768fab303410687d52b4d30ce21a9372985316dc613c5030c2a4c2a612d41d08b9301607d872097ff185496d87b31a4e148c8c44bf9841a4b6a5f5c5b70c2a1ecc99993a70fae1e142ea824f1a412f8698b8d208e4707bc13f87228a3f185415c86a511da147c3f482cb0a4618ea4f3c5b719b12626313934e8fab16dc2d48c0a8a5318548c744a58c66051c62f84a4840714a41018027175d1cae4c487d48b870b34ae884868a53080c30a872b185216dc64f820d17c20ae429485c32c163e322e1c68d0c36009c25f85c12a0d14a6101872b193e30a410685b70a52582c15c86151f1914a6101872b1b421cac1018be11bee18b432e92ff193e0ae44f389eb0c2a370467d84610c121834181830706120c7c2e1940f07f2530c2638f61088e1a249ba880d0a5237c25f0c2030e5630a464f8d0b17c237dc6eb820d1b8213446254be19ae2080c3958d0b1852327c10682a519f61834781830297b30c24392459b8cbe166a2dcc5a90cbe18542dc8ab08e57080c5cb82030e56197c2818bd917c21854315846509a22fac5fac683181e203a5f5c20316512f8628185a90cbe324c6da862b0572185495b84611b2d2f6630a8ddb17b230b2392c62b08ca1344a1f931a87e300bcad8425d8a0616a440687b70e4a2c0478e825d07e216725eccdc51946083415c846517ab18cc762949a975318cc15c8ec494df025496541b3897e0fec0d995948e5712fc28185a90cbe1854101861b004e1cac3469507185e170422f860d25fe57cc18183072b620c2418f831d0462009407283f92986131c19a8d211b8a328c60787ca8e5730bc30695f306060c1c14a872b23d126ae3dc8f048e5730bc30683070b8608c418183092be612fc4d584690c1217fc10185a901c243cc6b981b1096a025c1f692890fa21cac7108c2d29d6309a4d5c5a9040630bc3068303060e0c241188ca3190e18ac6c149298572481a3fec7b3101a18b434492b706124562105c20d1631080e105868d0c36009c0cb82f11356080c3fe89290c322ea46ee8dc714de2f625d4c027041626ac10182f1032e1ff4494862d12a6186c3468ba90c324cec7374ba98b4a56145ff49298c5a4cec3468bdb194a325449485ad05c60d0c63d83091503185c71e47fd92a60cb46e58de11c0230cc6538465099216b430c87b326661e5498692fb1c52314c6d442039356082c346861b004e12fc617950708be18243068aef0b8257cc18187fd060e56c497f831f0b86080c1fc94c30896111c9ba8bd51c02329c6fe865f1ab526ae105802717d62a045f0868d0c362ea44d58a6f8b4a5614a3f49ab9752197430a868d0f661f8c40693010f162fd4265868906122f646c884cd135629ba5ecc65d0f662034265868906121a345ec809317f24c125fad4bb18412ea630a865d0b521ecc4068ba928e22e525f0cc2f0c1a0c1c11883030612082c30d868d097e541c2d28a810cba2fac30a87b3101a38945f08c1517df083415c87ae97c3185432e861b0d1a12fca8385a517c12a065f5820b004e2a0417889530c2a0cb40cb8aef26661f8c986878b17de379c6e88db11c521324a958c5297df18543f2872926664c343d987950fc61a3419681970a062fbc5fa8c0502ae0b8c1a382a1184a118ca3392bd18a630646b3820d098a3aa2629c7e30f164ca486c877b037203e47b44c259b2a11946074c058f16301423184cd14e2303e15c86330f8d30166ca95ed14cd2fbe28186150fca1f8c3d4878b17de2fd42648c191b2a55e481d85731a1234c25facdbd1b3e0ae431992d297df2fbc2648a71099a36525f7cdbd1b3e54ac53b4a8197d6082c0138c2f08be17fc304860d08d656c401283070b860c0c18f87fd0c361a3425f95070b4a18542e092ff281e0fe4a6184c70896111c9ba8bef187237446d88e05041a0ae4319952d08b2140495b8a811a9612447a24bef8c2a197c30d868d2a0e16943f1878b04ae0b8ca6d81af0ae6047c2398c0e97d7009c5f58bef2bc2)) (q (ReplayFast.packedGroup 6 0x276c26489ca94df05d40d642fd8c320bf24fdd0832282057c8f749f99b1a13446cb49e79c3e29cc2688a6a936729dc4d2c4c914e1268602e813e92470c5465948f58e8a203a479c4c3257123a608a81170c1d1ff63298ee30ca11f562c386350ad91e7687593fc8f33311490a478d861a51ea393c5b10cd51bb605081b08dc311ac259469f861a2c6a341c315187917060e883288b730c747b2459b898613f2294c3eb27b24de21f8c3c102c50c7e06780cd06510b3e2228a6e83672bbc1f88027059e1a3c0d984c30cce14a4313857f0c761fac3c4831f0c1a17e433f85c118ca166c23184730b2b047c19a431f8c4e15fc18f89530c790cd626181ae84bb134412e431f863e0cd2167c1b3059e0fc415b8aef0b2a166c34f86610b722f722cac5f9004e130c33387fd0b82165433f43f187e206ca2f8c28f065116e630a85b728a5166e3ce8c988a5331fca828c0a87e3197c29442cf83660c0c184830704620fc404b8aef0c2a166c2dc82cf0cba54c468d8bdc859f185416745b98afe197c3ed8c291832189431e459b8afe18542cd90471a29166e2bf87db18ae26845f9449f8cba197c6d8425d88ca4be212cc37b17a906ce12c85b918be17e415b8615004e130c33381b30b8219fc34791a30b2a127c2cd825d08c6349c1bd8d851b12140c370459b98e632ac5ef859b19351656013868f0c1a130c9bb84b709b6136404a8401036247a400f80cf0165127eaa98c5f0c2a36bc6ce8db30a061b8430a87b31562203424f8d8084bb341461195b720b506ce62f85f9056e183401384c30cce1654347867f0be206cc8d18c6504ba30dc6e7820d08c223cca68837914fe333c6a4425da346009c30a84c30a0609743168bab04061f520d9c027296a130c6c989b31b5e197c6d981b31b3a080c268868283670b2430681b3096d17c63478615098632046558c8f0cbe140c23086330d4a17c43da87992076318c66794f9148e131c97c459598be0adc8d185950dda1ff43c68503186e373c6f28d131c0e1344393478d8c2a1e3410187e3256e4c043168c7118751ff6164860d004e130c9bb84b709b602548f480db036706cc12b46eda34630346d78cf50dda36cc2818c4a8b2b468c30a8c55190232ac6478caf0a06118431585948f1b36ec2308ba88ddb554c6c98c0d1b5e367423286ec8eb7083458445b9859230822cad4b124290fc6a598026866b0fc40134259804e09644d288f5066a0fc634784c32b620c1c0d781b1003a51f41a384fd02ee165219ad1a307e20cd44f38203234618542dc878d13f116e66c487fd1ac90cd61f891a3066a373c23089f8866b0c1c11883030612468c30a80270986346426381b1012e0cd461d8d1b1a2d0fc66d78db31b2618ac1818307061208c46c142599856096418f8c5f0c2a0fc46e78e070ffa37921f8c259004e1a3c62f83f1098609742dc82030eb6364c4748d2f09fa123412b47d5924617c23adcc5f0c2a1ff2341c62b0a0618545fa8c808b730c7c5d543f98c561ee4341425d804e1a3c62f84c31ba636cc23088e91a9a53e427e84c7091a2a0c2308633028e121c3ca81af0f12535a12cc25d1a26560461b8c5f004e130c1818307061208c40d880970eb6096212ec9fb2346317c01384c317220fe412e82030b7218ac3ea45b9982e16e467e425d98be009c2618d05184636ec152862b1936083412e868506120c0411893a11a4116e62dc94a90a462faa1fcc9fb004e0c0c183830904620a541fc84db29860fb494487c510222ff24fdcdd31b66118461d8615004e130c4fd4781a93e1e02603c635180d30ae1f88c20982b1a2c2618c149843009c34584c304ae305624784fc894b119425248e986f216044744c078d16122c5fcc58b0ca11f562688683101a1f541834ad98d162b625f7c68b091e4eba18fc303063a0c7c1fcd5f3004e56c497f802501ca0fe426c94c28ddb140c30a86ec97ab0de468f4ba98c2a2ea4adc4ad9891613f24fccdaf2b1236124f3cdbb189e35ba47ac0270986199c2e092b891e718543f287a929523c746d7445f891e0b92101c4632b3d009e013845f1776009c101865f100b2bbca2c45e38c264c3a22fc45f0bc62eca3ced50518411a7e30a92ef0e7e0b2c1068ce319b1117e10185e30c4e18540cb82f1100a117c4a989e7184230e447a88f31816118c26589890c7e141428387eb0fd21e243ce92a509ae11cca5b932d06fa048c34f49e792a616dcada469f83861a7a402c5e3165d117e637845e8ffb4dec9af445f88be1ff45d9451f8c4e147a3fec45f0ffa080c2d488050b5254c2402c61517f230b23fec45f16511fc631581471dfa1ee69f7848688bf178c3dc845f0406009c3309505182a2bbcae347d584622c0469047b988be080c30a85e317ba16dcaef45e38b52080c30a90290bc5117e10185e308be1ee432e87d513ce30823eac5a90c2a40a23dcd5e1074318841d0445f8406178c18183070faa30bc184845f0f721fc460a8e252656203a3f8c65d0c2a140c4c447b984621ee23eac02715de08c418484bf0fa91ee610685b7097e197430a8f150fc617b43dc91208fab197430a87b30fca201440687c5098e323456c92888ddb083415c8bd48bc7009c2f182030c261bb4167c2cf18711bb601385e30cbe2cccada8b188bc716a4ae042ed82ae0bb2167cbf91959) (q (ReplayFast.packedGroup 6 0x238e300860b0acd22ae2d9944e82b7056c8a0486f807239121b5c573078e0daa2e5c8dd0b96035406988ab131a216c437832911c60c4486f498da20621be08f88ab113e0ae41668735254a48544714827856612d413b80c901aa0acc45588e31146263444b45cba9c2008406980d7019203542b98e21012200a400c80932b921aa4300886f29b60b8c2e594c90272227c413885b024a446a4c6c30d01260a94918923d13d6132c4ec49098b8e15aa437c6011a8120ee00c80290272034c0a78091131a21bc41d8909028e26f2443c091035a025489891530a46221c86550d981225182850c3151c79427e0cd81dea103035c06984e4a0ef035c06a85c6a0eb16ec9b7506b8b7614ca282c5830a0941a6218842d06d20fb49d14cd78cce199466b50638cbe169c5035061a0c2397a814c3c5079640a2423c5f90cf2024c0488c7f04ee211a814d0291fe141861e28ff0a0bf523c2b4505b8c4e445ca4d5057ab762eba827c12b152141262f682caa08f2c2430e95a2a0870d1417350418c3a186c2cb503b8c3a014410d81f5043219e477a8e0d04ed40be9b58524a0533f8402f8ab49fd30a047d34fcf83d63ea614082229a9f10741cc47f781ea1fda56ec5a91a9d2ad630e8e7a936b2b740948ab4911b047c33d861b2b2222344da4f8d82562a527b4c67b0ce613f24d9c9e7136629ea7b2c685277255b27a4d22b233a0b5c9274f458cbe140c0854f2786163c7633192c09e2b0d9425784069e1b4e548204f0584820c1a1cac01d07293b8e33087e29d2716f429a4de780c6019403490488e5f03cc13f81ed007a093c153872f041d1ee66f38a4e816718ac3dc931a809b01340594e53985a0d6403f4505a5623d2217bc31505820bda1b8c44b2699004e7718e531d25001e12a8013000e1c5435f870d013e08442d7850506e2444a781c5bb0a753b8e0cf8e929da749242a1921e8d5f06f407c86d08baf197c2d385d70f8a167457d85d90d5d175e40887e50bae1a123a3d29f06161d1a762d55129c93aa686691190336449a749d0ed03324372729c19d237123c64788bbd0aea2f0a714cbbd2b662cc2478c57f0af62ee2443c88711e2094c4c84e21a22a039270fc03d00ed384e845815d2331381e08681489c0b04340c84e01888654626fec1bb02ba07726fbc1f90aa608a26f3ced3054d37962a186949bb70a243bb4dd986a610ec1d44dd7807201da6e8c1cf02a51c860f6824f0e41373e0ac90c28d8b1da43624dc980a2086c10b85bd0a65370634584fc9b7b14442c38534852707e414986f29b7708dc02880cf26f136ce08094169b6311041af83b89b5f364425b84b30a6e0d646d14dab80ca019c1704da1853608b26cfc1292a99367625984b708860d642dc95d49b2f1fa495149898c3226226cac67512b1364e2bf85df8b5e1854a5385df0bba4e426c8c609096612dc1b38da29b1b072c18c8d849b0f51ec9dc8f049b0b03ec21c935498c7318c1a282a122a135ce345848b0ca127fe14089fe96ff169c2d88b7e9ae318b48dd86889adf16d46c24d6780c6384a4edc1fd0455272e01d8109033203c40c88c9f00ed26e62058480933b04240dc8190918f03cc03c483d93b620f446388df10ef133c1d0483d93b6244441e811f13964d443f58737222120f64ed891113960e844dc899d23aa20f4aa788769ac318ac8dd8e249ab7464423f92409aa712fc97a4d4da336557c8464d4b91824bcc45d4d4980da57ea697c0f500f1077607881dd1a474f3c03b49db91b2231c69188529373231c4ed84cf099626e2691c8c1099e237a690c07100de488c23f92289a37056c0ac906a9a33501c03c47d58a2201c403787d49a2b130483a4c3782b230da56cc4c115b1344e25f84b69a1f1a3ca7c46df8b7e417a076c1d10dbd027e076809e993303ac79346e1897e1b82646c5bd193110ae32e8c8c821718640854429885619f42144c37837630da3fbc3cb007e01da001c15d1fd20f1437187f70022000c7e74d07811646ba2f2c6150bc9341615582a901c91926a9582bb0c9133f697889a099f7013c0404cf580ba0e4a679c23f060933be0ec84ec99d7169c2d88d8499c709ec13c82a90495337e2658688997b097c19b8304996702848504caf80a60212217c091012a10ba656c095096d32ae2ff86010239329606980d5065257c2059c0fd0165328629d85350a260e4a64fd3850d65327626384f69937101403f4c998a2a084c29a4c0d981a345a648d56320c2559c81642f985760be2647cb23163e0dd45904c8d8cc6197c66f4c7f81260c1a625c095189531ce0e8830285f30c3417c4c71a7c601fa123c28b048d31be27284b498cb08cc17b4c6386121f6a62dc05f0a6531560228f0c989f00bc9624c4b86b200d2622c613208d30f6202851306b214e261ccc2f224e40dc0ae910a986f041c0a44c2f985e412c0af9178985f05640ad9068985b525403f4c2b9b8636ec2678dd88e731ce41654c298c32415a610c299045130663169388982f11fc8d74c0d86163382605c30d0665300e25f846b26ee368c25b4bf5840656746ce4a71862229c25f9c03b00ed2fae5a5830b16c12f7e08d860e97bb0f0c1e7908697ab073c0c14ba986220c5459a4a83802a22b253fc29b045129de3108c0294e30c5465e49f9a21227e24f9c30d2636509c17d49db93e6) (ReplayFast.packedGroup 6 0x43140db80e101be018c7368e6927fe42ec01e8da10de60a4c03a853d0ac2158c85f93cd03fa43245508ff7087e432c78a90ce8f73037c8609015218a0cbc14180f1046e42ec3dc824d049e42fc0fc8244818303d46b3402583f242fc0f990bb005600944a185630182270c864494383f242fc0f990bb006600ac012887b219211fc8678f611286040a669c56310f53336869827f218203044a14cbd839a055265dc293217d32960ab86f3005e054263fc435069a0fda637c353075126e61a689b88ab70a6c86940c18aa6434406880cd019e03240609015156a26c2060c5632192154c86880e7007a0f1c03c86b1018210dc63f90c8818342e407380d1019a00f429e808d1cda39a463790c9078a3e0469786b70e0e32940608287218a434c2ad8561197642d40ae847f219e39cc272832d09d2079265dc15517bf04645ef4ca580c624c43bb4c6f807a155c86883cf1a5e14f4358938318de42f463fc56321a531be0f682850445250e6378101202a42e44a190bd019e32948648c7f0451329685c8101202a05740dd806301ce0f14001847f1c3e433c9e68aa1218a3b9c8694c7f806603441dc4c6f886a10dc8658db12191250e046828512860b5c21c90c3218a433c8698c0d866e39ca57dc15702ba2b6e0a790b4934f11fc4d34ab7820243041ed8a70956b01ac08080e4954706f414187769543023414393aa94e3174c86845cba19a0f8c2e590c294cf517c0f24a49928e4baa51dcf2b0a7a155caa44a3984fa09fc14090bf217a37dc8694a19877a431c02990cd0776251c0424a158752150c8684a0b838a42da4f5c03d1a5d230e0fc81f304e610dc034824d217203e44f588c313fb0cdc86149a782aa42d2461c1f9217e02340f490c5134e0a1ca2488c3216d27ae0fc81f31b6609ca4ecd2e701a2020a4e1cf612ab126c62e990c0934f06f485c49919c62020a4bec237217525761ea8418855b034414a82ac92af0234947494da19a251e0bc90c28ab314f4140800b004201cc1508e6d1cd2520c21b84392192434c867807102063d8486282d7216a073c2ac400b8002002c716455982aa543c08c8558927f054c8618171219924ee85c8931837242da496c087124b05b4861491987a61712009c013123124761868b3a922b34441858cdc921f0c4418a8cba921329c460649039e6e104c73a48ff909a299a47bc8f711fe2a8c0948aa091ff04940938bd291ef28ec505812b147123768ca908491af104c20590ca919b390c4518e50816b187405a48c3a766202a45fd5230fdd0e6602f83988fcf03a43f348b980aa0502451c0590c3a228a458c05d0281228e1ac8d4e913f186c81048978c360bbc7584887943a289c0958a0890f711241dc48758c360bbc71c48678c360b9c7dd486380b22ad242dc011074d117e328845f0ca5214650a8adb02522aca426ca1914922ada41dc83b109a076c0eb8a88909b2d5c0ea8a94907728b451081d9141120ce666830b19ed20c6669830b19fd209e58e959b16b1063e08686bd0d8615e43839493031d14be1e2852e8b9704040bc8086895b040420cc0530105085e0808086834710642568e0081af0074019839681ab0174a284021834623344188217004223dc33081a30c2615cc2bd88d707de1ecc9998743101a1e1406a85ca805b00b400c8ca481ab23dc06b80d518fe5724300860b0612171c57d892d13fa57e410f85688b9720c433081a3004223dc10b861326661e1446b88a30b9608cc44b45cba56620c210bc0210346006401585730b0a15ec45c82170b763c0caae838912f9008601085bd05bf0354064809101260acc13b4021906616f42e58573104e0b7ca6e80d701aa034c01080c907a2388441d42df8b7a0244049827704f20b7ca6e80d501a600a401586f310760f540aa81829077035c06a890885bf32f416f4833906622c2418c0910052006441881412836230a419c585034520c604881ad1062216c06b889f117e228c09595c9269a446a418c091035a216c331889f0576235c45f85a7105b04ac98a45cb8b96227a413d4e30345208e4268ea88b97068c00c8029027e02440d6882d200247542d389b08b3303ec39043279d8a3bf20d1c1a311b90bd606b80d3012a31ba0d1c5cb01ae00b41dc80d7005a172c97385cb01ae008404a8091005a00a400c8093005615cc0d1868d1a12537c3ff82df060e5754806813f0c160cdc21481ad107652ac41682170a6e221a0d1c9eb0c6a276406b80d501a6032404a8091012615cc0d184910ca241dc19384e50cea19dc41341a393d627640488019005204fc0d6882d012a208c17a81a3124a0aec2cc8947122a253217ac823003200a409f8091035a20b4419890f10620aec48e886303b2264417a910e906323fc49f893b29a220c2419c091035a198c74c8e6b1d3e066c43348239206257441989570c9224c20d1c091003200a409f81ad105a2494166873d0e6e1bf43ab8599034621444a389a70c92270a2ccc82310f621d43248866834702540ec899103464494199859905e62532492c091035a025448e8863124a24560ec89910b324492487c091003200a409f81ad105a4c5448a890f15634ca430b939893d741dc31a80d701aa00b4049802b060e182c379907a910f436444349d98b96035c01688dd25ce301c1dc49bd8c2a2ac24c6c5bf257d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x172c01080250a86434c8648771852231722e5d0c30b961dc406d94548ee301bc85e806d12f9172e86980210ab24054012829101ca1114865844921923c243ba86bb079e1ee42ac901500520094a398afb217115662ac853d11ae172c3b890c08ab3156486888af0ff243242ac90d1118642f42a189b10ee31fe486490d30ab2434401090b900d60094148892505660394865832d0f7210dc1e1844b06a6433c1d481bf09d61dc49d487070f06079422e815728c22466029937891871fe486490d30ab2434414d8a7f11ae230c2e9894291af156486888af820226c23fcd0d30ff243042e5ca710ab3434c2ac90c907b6171400f894d010915662e590c114721ee485c8919216a06ec0328437219a0f8c49681571b9e32bc86383bd115e4eac9d485590da2235c85e492da19a0f8c496894d144524b686683e3077a431c4a38cae924b11141488ab4923300a40128925029d1b4621b83bd1d5d156621b80871e16021406790c7003a0ef41a582290a7a0ea20cad0c9217a0a0403487b9086600a401290d3088a112c86590cf011e0d4c0ca855883f3434c22290cb0896433c0ca8353011e01a43dc8433005200940fc90bf04fe156650593ab2752269c1d341fd926207f2195c447077200cc53f90d2855b1dbc2ac90d1023b154486940bd86ae246205dc1bf290900a685b8a49218a00a405d90c1055a008c012876f0da2434c018801b1ee20caa05dd0d3023a42f437a90b5011602ec86480bd0052009414887b90da22ad480a90b902ba10dc8618c17219e207e16b8c0d21891b4686986f5216a070404580bb2192019405e8433088a112c36890cb219e1dd41a9847f032a0e9a195c32b2b2a1aa2178cee7219d0ab6869811d217a1bd485a829d101508ee78490ca823b0474017822a823b047486882278aa6434a08ec6f5017615cc08e829b044d047665588e30ace182408e40bb8dea42d449f82f1217a00c437a90b505ae431405e892d0a7a02ec11d90152186207c86083370f72255c85f90b701163904a4181eb077642ec15692e6903f08ec80a80bb125a14f405e80310ede434c22492e70776002ca41423b8dea42d4017823b1476431211dc23b125a008c0148025075e2adc50c423b8062006c4ec40bb803602ec80a8a49218a207c11d4a498dea42d40178a3b85ae42f42ad86f2847702ec80a8433004600a4012823b1433039414e90d284772adc11d8a158872433a40fc157194a021205dc6f5216a158450a80bb086600c440f4a1580e610cc37a90b50d624e0c21c90d3219e0bc485e82d7142a43148618c0d02052856496853d0dea42d4011802505ae563c862940f217d24b6018892c9387112486942f185e2434a49fc1bb2171207ea3983bb25cd1bd6012893e8d9b432c29e8db08acb0f44866455d8aba159430740bd84fa00bc37980bc85e300c46694195878a286480a40bd84fa434c05e85c6817f432480690cc817b42f414490c504fa009419590d3088a432c22490c906a6112c86780230502430406280bf017a0414018801b00520bc4aca90b70942065437886f527521b341fa90c7103e42ec0f5869b007a40547e28a19142924c6019892d90f6434a3fcc449004a0a4455a801900421fe486848d78a7a150c86883e31ca9092e70e90bc84773c7c11d90d1003e1fe4860835f2196023c21a90cd217203dc4988a3b149242ea11dcf1f06be0d5c863842911ae0f244a68a52804b08ec012892d219203841e5824b2199009601284391386433a527c3d91c1d0096012823b847640522e6c01f010108ee49690c904764332012c0250443022c85b4025a1721ee41108025217a06dc7338e6b19ee43444e19483219e0a2414084eb218a293ca3986b70e0e07942e692c09a0f1d4c22e4cf7925a43248698551218643341eb8e548f7303e485c42218a7a24b48648221202a1ee4652c3d921991ee649690c901c20eda110c53d125a43240db80e104421ee41d993ad06ae432c863808f19490886012822121791ee629e90cd125a43240db83d1218e00fc6b3808f0f71329601f8d66925b009485e8ca5216a07348628289217203e44969015078a10dc34a90d301c2037ca37492d994a42d467b892c99ff0ef47ab4cf7886e329485a90b7011606dc01290bd00ce42e407c81cd218a0a249d593a919ee4332652c025217a329423f90cf03a2202a67bc3bb07c60f7c8688eb5218d329685c80f9086e009485e8067036e03340019015216e022c67b8cff1a0e4eac9d483ab0776329267fc025217a038414290d31ee242fa67bccf7218a42dc04581d1219e42e421b80f9000640548668025217a03342a190d107c632941108c1699ef009416b90bc994b055c043492d819a24b2527c1cd2172057485a424ba01a431a0ffc1ff0495270e01290bd039e07444bed0b510170b5c86247b99b62432a3b7c0f721711c7e0798a4e804b00944e19014804b009406f8ca50f72009485c80f1216e073486280cd01be01d435886b90e3e1ccc379829303d207cc85f90bb0ede202c75090c08f73037c01e897c83fb155c1144025938642e485a901501e20574869948b03e642ec01e80750d621b7401281fd0f7100960db80252816052211dc0e1019a0f6411d80829387033406f86f3003a25349bc4943856243023dcd45d21a115860ae90b883fb1ee4869901501e2) (ReplayFast.packedGroup 6 0x35062e991ec9893185c30c8c489a73185c30c8b229497169c6ab4a0d94962af40948a0c949704ac0928a4a9993332477f8ac09a6745048f781592325302e1448287243524560cc8c0a921f243c48a4d2fa0ce3692695c6010bf2181c30681fe9a2b046465e4d13862a1a22688cc2b1bd12bde0dc8af6983716cc60d4cff8b6a55fa4a1c1b9128514be1e1852e99ef169c2cf41b38a3a06ca63fc40b18fd27ae1e789ea8edf17d43b74ce78d1e4f4211dc4c10475334e21b8cfe932304044c8419582ea0652492c0951249333e0748dd6999b12347b44cbb888a3dc24cec199133932ae3458d14994b17ec30183bf0ada112433292e9269a01fa636c65d1cf123b630b88ec94c319845304c5d8b52360a485c5a91215314e30c92da97ff19845ff4c278b4e314a60bc61728650976315825c981f1864607425b8b6e096a606c4c1199d2f862d48be096db34ac69c84cf1a652bee707842c95ef03ac84f4adb8382381a3c0c43d081613ac1fa8781100d1dbe2fe860b0c061dba563c29904592ade1bd8f0c9003118c4008d270f46102c2514a7f94fe009a557c74505b90c9e267832694ff16fcac24a718a0214349b34a638a3a163a524c6130f65291626790a09477051c50c418b8c6a4604a9a818b2ab928e62c594de94330c541608d60864f07641934a158a2254d4954856694170b04a6a49fd8c560c34a1795512635166e347859a9397511431d45618c2e15824e1c5bf2a0d138e2d987e2857f1874ab842558b162bda107c20d203504868fd919f02ba4242003c1eb00ce095402180890e2a001c35f870d0d2e138c04f820f057e16c40909314937f051c3dc49b1a3c6461c0ae9072934f14040f8497d8c2e4d5a362c04506fe1b1404e45278b6e08343db87372092149a4abd33f0d11251e4a381b0800710dc001494d8376077a4a3c4bf098626fa4a1c15f139524fe0928129158d24ee2a98da092430e2478147a78f4e24845be493180ba4b5c1cb492d86c64b9a017c02f0066583483a8396924352843d3837516d51e9e3d394a090a32144490812702562912490ca63024a31f246bc431097a101c21448d38d1e541a461d2c307cd22be185831519cd207e14480c0903310f4a1a480b836201540d742f784660bda3fcc05501611ee6092816118da44423b7c36307691c462b685730d8d1c3e6158df88deb1bd42ba857d16d51bd65b68581177102fe49080be847717cc2fd823a8dd3014404246cf8b52309a0f8c37b03e11b3633b84308acb16c46bb4561824e4d5a09cc031003e04e22adc12702522aba2acc68f0685151e1b8844e8657384c8fa42f78b4e57aa178c5bd0a710ab6183826503590a1639f85b30cd509b611982f6849711841bd847084534ddc6898c732bc5089e0e884e48443055c09e8c9083fb1074ae74195809e3e1a08ec6770369040e07c8f84817f1c3c3744029801603fc13094688017040c85e86f5216a00a400580bf27fe42ec6668cba817f156405f41038206430a088c2e505ce193c0be4103801600a414090c10512431419b831e8053156401480bf8206002a014c0290dea42d48698439017e433c85e881f218502fe21b90c90872433c8698563065500a637a90b50ab240542b082210dea42d400590b90376039c0688559202a018c3bb93690d6200fca3990c7078a02fa012c0cf0de5002e49d819500524324088811d217a0a042ac90150ede0094863803f0796359c005808f0d99009611390bf0126065401490c900e2044408e90bd0502156480a876f00c600941ab81fd2756023c865844101ca0a5c86941fd805243240fe92e70052270c8644227832a00a48648111023a42f41408559202a1dbc031808d12ae4eac29e93cd03f2431c1ab81fd2a3a434a0fec559202a4f340fc90c70052159486441f9807e0f2c6974195a19a285401490c91c96431c2ac9015018600a48648111023a42f421a83cb21960ab46d84029873a044408e90bd0502156480a876f004a06541e2843721a61a5429e8029217e024c14b80e500da42d40fc881900c61ddc77786b1028e51ca0fcc1c703f24312014c93b005107e60e482f08053047485e808d086e156480a83c502220a043b78063005200943bb8eef0d6251cc0ab814715b504762ad8111054204744d890d0823b089c08e90c90222009411481f92a1104762ab81fc8223430412590d10222047485e85571c390476860811100e2009408e89c3282504763dc90c1022201c4388824b21a2156480a8063004a42fc04682852b1e4d94136811d01ca10cc49d86ce823b0474469426d8522434a11dc5bf2a05044611d90c90e22009413690cb0ff242fc0499413291e42f42a3806d216a156480a893f02220a2445747f9a1921c442ac901504da432c3fc90bd050a24ec08847f984760094037828d1c4109b613687f88a8f0094aa2941284db08ec0128095291e42f4869829101ca01b485a90c3066e202a11dd0c901c609b415984330e22156480a8547217a42e407890d30896111411d90cf21964ea40478fcb115f27f4862423b8ab24054222823a8a8f151c33e833d85264ffc13c426d8e2243242ac90151cda39a48698f6d1d5611148658f090eea1aec457803d217609b419e90c2915f0f1469747f99d56434a388c53d077e434a2e5c1eb007a34bc10887110d71092e2e5853d0496)) (q (ReplayFast.packedGroup 6 0x24445b349278c2a444a3cdc79b095124460eb89be91bf01649f948d99f8e0d0a467d2010816482206dc63301b5232e150847288fb11f413a48c18c1218346b3456188c2158200ac015148122ee00a8d00916b005461f402f802a00ba456c0152691229e00a8d04913700546ce4893802a312a2dcc0150b71215600a959490a70054aea4843802a539a41ec015281d20d600a8f6081cb00540724035802a00d2415cb6516d616bc5b38b6f163e11843198f44904b0dec529481787de26f23fac7e326021cee92b91108d5b270c0d94331866208c415094e88bcb037481245e1a952178450345c38b7e050a1d3c48f1b810ca667f918884b30dec570417da50249f425091d681bb197c5b740d99a5209646a14071897613da036c5e50fad01ae00a949726ee090463740618cc24aea011c47f1589005e5ef814e802b01c4030801505c6209406c806100e20054171806d00d6008c00b813f1871036603883291505005600a817d00e220f406e8824802b005441e80710652037406c883483c30d2c1bf407183c201c4ab041e180e22094ab282eb00e320f4038857311b22a0c44d862703c20ae408f958c80e32364541807100d60fa41b486270c7e1fac3c48d4a86bb0bac195c68f068d0ba6095950c83cf10dc7ec41e1891a542a05cc1e7017207820bec06d00d60caa088c46111d903762478d4881b7051c15c85c281b3055c0118017027e0d72061c437074d01be24e83fe80c30054456883d00de018424588d880c3018400a80d9119e01bc46c858b1159018606d80c300c2556c17440db919e036606e853d0186036c03685c92a7a46ca065c2b90f75030e54188bb018605f403088a700da01ac065857301b2186c2c5858d0c96044408f8ef9054a226c4678893119644444c685010e7622d43d481f088e702b42df827a819701c403580cb07d5071e2de88f28197018424882e68187230403080db01960acc1738491038e301c06141c780e201b46ad885282fb01bc036806b0046005c46c8491028205f20c0c5b5156d03ce35692f281b30b9c03040c381ba036c2e4924280df2b2c030c8bb01b20184493806f00c22442037c06112de01b403592a308c21fac3c48473023e20aa030c96f1506036445388df107a048c096812b023e0eec037806d09d2060424688551086189495184610fea1d7c03084c7038e03cc0618d21230d030e03b86b70e0e205c038806d12ee030c21f81df232e0b5c19940f381e203cc957497780ee1adc9e687071f960ccc0df81de838f01c4036806b208a11fc8434061a5461fd43af87e90f26189440b84e900de01ac242848700c20ccc19881bb01ee077c3828701279a01dc71d9073203226241aa948c80c3205c274806f00d601840e382d720e60c3c8f180f1086e3ba20c0c4e90776060442a884300da01ac951919921161fd43af8977037603c469181de92ef01bc03683330612492a46fc0d923aa54544e4435d80da01ac0bd8c9106b91f5631a865481b303645414329891620f206cc8df114e1f542c580db01b20ca406e85c9062249423eace0301b6036419488a7002a381c038806f130625dc18887d51bc63b4c4bd4e07aab600544bd85751bc5380e3e6883c9bef16bc2bf89cb8c4e272a2a5c5010a95378e037806d1e9129c62858a709a5f14042ba85249a5701746f14ae18c2a45da440c4d109960624570418180d601b40c04295852a34aa297c8810a5e429260bcc17059a17a42f7916e8a6f1634a76858d0ca217f429b45158a2a07cc29a4af39a5e2bca6f6d0571651324e28c93e509821c5a643d5e1190e324a6f4c81b1f75375e87c819f23f127664ec801d1bad206e6f4857f103537a63f98b709baf1bcc07192e69b930e5c1c985bb2ab936fe93f83bd2515100633185b121fd00960f98051080200926d9c089011e43926a2c08d0116471a471cded1c0637fc9fb8dde8803351420088e31a8935062d38c4491c701444714c6f88d611a401a4401880207cc028821b0a223722471c1f3270d1a8e2df92d0880335140f98dbb07aa238c1ef81f30de60a6c13e80e326864ffc149853d077610046a09277236648cc94692932486071c032808d18de03ec3514d41886e10d494348e387c236fc1ef83d503e64d0c6d9829327fe1bcc6a2833f0536238c1808dd71a824944197923a9baf2d845d492769b9f2c5c1528b5e88030d641c484009b7f0f7c0f986f305364a5a6ddc051043536ce0b68dba8a8f151c03f4ce180ae086a64fc65d0cc6338203ac99d193e01d2651cca3037207048b94ca3a36a45aa0adc15b2105273e30c812b139d2b166698ffb1f8129060498e4e93ff0f144ff4937926e29045624c87994613446434db19b7e37ba698c4cb099234c2012c0250105082e1058b329b4b04d40d64d019a020c8a03ac03b01e2057c03a4da1811a09fc9d54d838cfa19d427e4c5f86f651040f84c3198be30c42d68dfe9aef16c49994d67925a15c256ec61515b9285e0948a1699830c446604d3b8b125572640c2e702fd2b7e36e8c3691ff169c597484d909a23fc56f8125190530fe6468d3a959718e41734a6580be3a6a49bc93714830c2c18a8aca941b30fc5068a40948f0eec03c4a17a99621024daca17136a049c0928c80942f299450b812b148d310e1858c429aaf04942b085ef2629353e8948d1b22f9) (q (ReplayFast.packedGroup 6 0x115c5124d7b9af6377c1f78dfe9bc30a4c8c54ddd9c3a0d1215ac0570569371e11986ce9abf140c6af4dbfa3c246140ae90708a3f160428f4d6f8a061a9268fc5a7204d2f7698888f8935726ac3f140af803a02ba06cc92301b1295ea328d6e8b3316642ea41f186f647ac0f84a559a3e2f7481c482594aa209452b4da7874649825eacbd513dd35e60719352996b1994aa14831996a20c2557c62d0d0a2abc4074cb5862a0c4465a4d6d8cba39ba6b1cdbf07920f0c93c49239ac635b46d348339066247648e89229adb0dd41bc8d7a9ac70ddc1bc8d5897f74a645fd4d438b6216bc6bd4d118cca350a615d4371bc107260e491d08e1f30ac3878d110992374a040c1750101056e0ad9192922b19c4332866f00fe394c48a4d4f8cce260c69fc781089d34f60dc8abe9a6312848554d1f9a9e057c0ae910c872f00c41cb4d1b88b211545bd4cd9a40642740ae91a698f30744a7c4bffa85a412a5b6cb6d16d1265e4cb83c9079642ba5fdcd1f08ae34f25eecd1b20992db62678b7293b7276c83947d58d1a1f52528d22d0a86499a520d261078a422a4edc3c52445265e93f83cf2131262623f8002925b38841a149158862100a12fc25f23911ea61b192e312591e0614e93e08e7729045b68d311a7d19a625087808a5f00ec01c800a86d70dac297465b997e0ef4661464d97ba1932290c52122f5193684783c524c9178e0a38b848a77161ca6f452586e213d2290d5750c99147e30b87e50f520de429285eb29510b661a3834305b20a3c7d144718aea140462f437d8cca12fc15f42f985f224549fd418194a22cbc2bd8627057256341b98a51165e06045ae86270af618ec3f492a50572563408f954f12a6409490a94808303294459782b90302189c2bd958d06e72a6c0958b8e858b3bd413d418194a2189c2bd863b0fd61cdc0c0873b165d060652886270af618ec3f587371d423a640c082c506e61984aa78d6c858b16c416243738b7a189c2bd863b0fd61cdc7508789165e416c1028bfb06e6553c6dc437388c2262497942c59d3206042de861d0a3a189c2bd863b0fd61e241268a510c722cbc82d8cd908e2081432d836906ea14e429d80dd0c1217f428889db05ce3d747da83e30b9638ea0c0ce990c4e15ec31d87eb0f12065c5288e9b02ae184c0c089991af2358c4cb846125e60df41b985e30cd2148428f8eb5058a1f7a2f1c6270af618ec3f587892652047c5978d7917fe553c6ee41819d32189c2bd863b0fd61e2452881811b8e4ca408f8c7912ce178a63cd54f18f12fee2318bfb131326241b484ff0a711b6677a9072858b0b1416186d89d6b1e24313861308c24ca43ef82c5025d3abe77a8fc504f53aa62d387b29d4356ac5974e9f8cbe16a48124e9b94a228cc5288e9b165d2eee2d78bba9d3715ec313863b0fd61cdc4948e9994a22e3a73cc6130fc539ae2d38e6a9cdb29e422b8a5c94a3169c32f9458941f547ca8081b4927f283c49f8a509cd7197c8124ddd8af637741948d6c87e312241f8847480d7531c03546ad898a1ab2017c02b005d37d61dd8e6a853f03e414f400381e2000a697c5af1a5d300e0188c029b6719c40d84d198a2637d217fc08b1b650a5617f829484a319bc13d825104f1207e01e881e995b018c9b4489b995a226a3d7c65d0f5d117e0318d1883871a2c22f418f8386063a0c5c587031537961e38de4855b0b2415646cf8cbe1b3a017c01d005d2a8e07b8aa2820706fc0814e6b879e40a257ec6192a7d0a7e0df829e95c3198c87f48c18bfe230252cc37906ee29622f0c315141515ee2bd857f15c215ec2bf863927ce2bf466c457b8bc215ec73585a7178241745bf4e6b90e25162734c67504e90ad613582b49ccf3a1c1a14e218306388465e49ed93da2c2272ac48d1ca31a3c27e4e4f8256197c19c451f88c2147a718c68f181938b615c8e129c4306140898182804747dc87691f123e6008c8ba4d29a67634a26b0c0310036214a5f5cba917d521c632e8d608bc317844384e138256552a69bc2b910590dae1b583c3079242522f0ce130a2217842b995db1d26314e10290188bc317842c28b6497ef0c445b945e1abb6384c2c28bf701ba15cc62982050bc20da469b447188e217825fbc5a70b662fda70fc12b001511c62f384709c2718e440d4e0782565502701c177068537d61c3906a949716c45254de38a2254d41ab91229b83130ca814d9d8b7a540a61ac5a70b6630d26bfc5a70b6235fa50ad55d0cfa19d469b84fd142a13e245ac5bd1169359e33e85329ac3197c5e448718b0a21c250ace4b142922b60108573108622b42994d5b93f22e4a6a5c12b12f933769728cdc9a93118426780b327aa047c0a2817a9a8712ec33f4d2d845e524413a4d299b623752691cf8d171134860668df49a0b4e4c4064d01896219ec307424b8f12092a67fc3572201330613a8ce104ed160e2c18bbe9963017c1f44c6f89ce53e2625c1d101c930fe32e933497bf044c41149ad88c204ac4d64afd8b4e2eea570c65f17752b161508ac495970ae457e4ac58612260a55bcc9d1c792a0e6e8919894a7130427e4a4196da132c2688d2c940f02b426281b09393051c6b049bf828e13446b8497b831225ea4c1c68f068925ee99993c509c122be4bd88af196125ee1858cc092ef4684849815d23f925be5458b1f1446) (ReplayFast.packedGroup 6 0x59c01283bb20ba16340c081ee83a71dfc333832303a51dfe33284dc8643033406f86710cce10242748a5309f23ef40e783211c2e32dc4e98de70cb62b4477b843715461dfa60bc5310ce216f421847b18c32198c2d887b10cd50cc69f8811f27f61cd439b93c50eae0cc47884acb8c2e305a3d8c73f1595166634288110d5631742d785991ec906a6092911d03ae06a23d6c65d2b4909565d78b99099e37a454b8255145e4cbc3d6878911f22e2a12acbaf1732133ca38880f0f621fb45ac845716fa11645b58255177247945de82e31d8a12447a94255a8e211645b5880f0fda33bc17182548f632e645d787b11bd22a5a677d2a317791ec640987b1099e33ba6f4cbaf1bd2115c5be4de9975e2e645df947117162034230878924f5188e30e85390cde183a2e6c5971bd115de1dd85cd26720ed4018815117fd152e311854b0aed251e078944328e903b60768946994b127426e4915889613e2457c2191c523d2a3c0c8af003e245433380310066405480d83bf194a1e042a8900100fd406e00f89151cc94056457801f122a1994018803326b201fc97490019126196a457c01f122a199433686671cca1e04a3b940513a601fc16788af05220d1248ac6671dea020c0689345122939462478ed31ca13fee2d98d4a907b074441e46578c6a195a7e3c66b2afa18f26bdd20527f523d631a8d7a85bb18b416e88f50d111d6615c83110eb10a6e28885870c6a448c11b80e305364b9c8c04f878e6e1e247c34fa3840a0ca27c3c2cd0bde564a6a2c5a70af64542297c3c50a5d1d7e6a28b5885f31d7c39f875105f13e1610a8213006914be297807693fb133c4fe4f6981f211740f285b105464b027b0c41314c70ef4360876727520d2c36883810a7a298a366c6750d99001e0f580071f513d26368857507013d1634683449e830f846574f3982a605440668f749b97161c7494d29a1124234250905298571c3c2828c2b1a52372a4d5c5af1355159623085649237133c230947107f2203440987890f62246c9944f2f9c1e4ce42134f158d1e3b9e30e8ee69e1b1544a354f03a0ce2d9277cc82d16c93bbe21a840b100d3bb604694b890b71b743b5847f087e216c3434c2b9a5230aa66dc0e319b50e5e00d839698f7185463d4ee78b764ab22e6c3b7076a03442e64ed38cee0d1a766d223087e48a26bdc5870ca535161528b1091c735ec47141ef89ba0efc3878d452506459c8ed9235245e0124084806703de4d9a762c665097a170a75ad30710813a9626394f68edf1dbc99c8532901313144044af595ea3a946534b158b66169c58a4ea5825636a263dc6170c3231ea750c893085906a698181a89d3f04ac5c845eb8cba17aa74dd329263a574a2f5d4a90bd6249a74cc6290c562e6a73cc4cf0c5639de9e48e3c9b272cbc1068b149a0328941bd8a268a37340450d4017802e146c0a74d918cea0d1a60dc62b09a235b2395c72b1835147e2d7851e9a0b3414a384d538c5e133c6b64d3f8cee0d0a680c20d1439320e30a93b687171cdc56540a9898a02a41c54be98a0a060256ac57107ae15a2282c57f0a092246448834294b34b9c2238d0e8393527419f41c1838207248b641c1838207148cd450595aa141450383729007395c4018e8a8a0b14141b980270856147452bcaef2049149e2758dec8a0b0dcc56a8a0706e62b54262832d0a0a19043f587370a4e06cc5658a568a0b0dcc3478ad50c72147431385af03662cbc64182d90a0a29641754a578a3a2bbc5f38a5717d1301601990a295ab0ca41028d92959757349fd416982d206ba55dc21906512966718882a86e715fc74f8b2f0c4e0dccab94a57a7fa1fac3db956d0a062c045e6915119ee082460249538c4e2b2c19448f78cba1f8a412ca591049094615c865d2629092628e89528467147452b419da6f21a9c7198051003a0944027867100a63a9447b866704923cbc79c8665003e19bc21884051e8239dc2078eed033a2b541198aba92f7198c4bd4cb38c2a40ba522c62b1489318e2d38c6298f319d463c4c458cca34024ffc43713fd28360cb8a0c865315ec6228cb317060ca45c94cb3988a01ac5df4c4580d6259c6224c3d819e30f2639cc7309c930f67668344980715fc5df4a4b8afe2c424a9c377105508f611e84f49137169c8a8473b80fe0cdc0c6449f987a01fa1adc4dd24d6498484583c50e750bd61c6838510a501ae03586270af6184c31d87eb16fe254c3d9406b9496127c0c082f500d610ac313857b16fe18f2035c5bd097e32cc0358d9105e234ac1c9835b1135292e24f82f5004e189c2bd8c01085618f217ac49f0986187417a85bd1496060461e950311a634fc03f4a4b85ea16f430e8e3b03010bd6600857b0c4e18ec3f6861305ea254c3f142f58af6189c31d87ed093e060452582f50856300473c484387ba13ca17ac0270986300c12b916910164fcc1958d530b3501ae25f8c0305ea3644178838d070a210c035885310aa09040e8831d0d51320e6318c82949718746e08e3b0c0630f429c807f1b664d1ca51449f8af6184c313863b0fda3a64525849f0fc53a6674c857b0c4e18ec3f587371dfe418c54d4e99965e169c737c57b0c4e407c31e46438c862c32729c3dd09250bde5198a1b14620bdc50f4e3b8d1e344270ec4bb09652eee2d38bba9bff38cc36582769bbf)))) (q (q (ReplayFast.packedGroup 6 0x31491080e920e6478c03083bb0206276c33a835715f633d2081c4c309fa53e472589da81d303144e99220818b03140cb800309d2206491380e9032a155491183bb086e232a074c1970d923c8483940c581d6478a040cccf01d23dfa001c003244d01863648ccf0d6e1c1c57b91c0800702041dd810502ea05ac8f19073230e000c91183d107ae488491591c10e261b243fb86b30eca1ac436e8021007e488c0dd806301f220647ad8f591eba3d7c045810d15b618cc03081030eee48a421a922d244a20d42af835f243e0b4c062869703d200d402d8137241a045c24040c5869e0d4474640618d921fdc35d87530d6e1c1c01f81bb10323d647ae827d018a018490f8f6909d648a42238c4a80c320641878c0b1bfa065c0cd90f504c25712001c10523c605ac8c381bb02ea41cc03180f901020eec7ac8437000611fc23d922902760f7491580212382022c0f086c10de24eac161921d034643d401c819b013a1054702943900c10b0e40c8283245a20d490f41a3820a05d4839806323c605ac8c381bb01f20204001847f245204ec1ee91c1011610dc1dd81e127561bc4086922b06d211ec24184910d923d647ae94750d621dac1bf920d007a0b0c912841d06b2068c70084af1b5e5442161c3531bb2117c29f82c311da1a946cb8b9086ff0eec15081bb276a09ac15a81970712251ca15830f1e3a15ec61841e1a0e61b24740418784fa0394225922c827704140b5918723c605d48398437073a03e404086c91eb23d7491083e9007e1fdc1a58fd90ae61acc8e0800308f6120c031808b021a1a5c161850d0fb9041640c8cef020a04f208bc8190812104c3fc90f4820b0414910807323c602041dd81972382022c0dc8450820b478c082811701aa461a08bc08107a2488c1ef907301f20eec364800308fe48a40c384dd093a06ec0cb86991c0a4702082c08107a2488c1ef907300ba478c07c83bb103204ec0828117022647046519187000611fc91484dd093a078434c8191033643d4804841d2025078683986c9030f1adca394081a3c6489c040813d02d6461c72688190aaa41cc0c39221007e018c08f86c91eb23d7461287f716ce1ac435987650e461fe445c8409020a4704045863306fe489470792230696078423d83810b5e25f21bfc761069a31fc1fa838106fe1a4c281846310820b0c42f47238d9248843fb86b30d7e3d7487a872324461f26880922c81032064913855520e6061c91086c9032e020479090f48aab05d467d4081984a065c40c80552382022c0dc808108a303e4364881920e6018c01f87f703ba1ac435b832d0e0e077c228877704fa0a8c159921c830f489c24a91e302d6461c40490730aaa488c4ed800308fe48a44158493030e161c1df922c830f48ac2e9921d030e48b22aac05d1eb63d7c73d855511624ce428888e90c6a50ea08ac117022a0d5c7ad8f5f0f91155602e8357072639ec26290db00ba0d5c1c98a071b42313c02e8e7b0aaa1444763922c8aab017473d8357072616ec7ad8f5f11d214d42aa83b49b4301741ab8035244e017473d8d3d14ca4ce424986351bc534f601780bd245933be73090729973383c9124c2590320ef41e59223032a41ca364c6c923c51f262a683b48d93055c40c87c920e61b248c381591cc244da4d8c81926f11b1620986c48d931f24839815710321b244d89226982f20644d8cf751e1648848e091370332516c91489b107760f6476680f909d6232c71990f49363206404346c98f9241cc40c86c88f9301cc0af91370f9226c2608c063037e10e46d093cd28e9294ea1e8fc093a7202491348cb8826309462a4819a80a48b2404c3df02ea54023bfc11902a91dce21a9224885f10bc1c04723999e1acc3b286b10ed600e42098fc119a60db40f085b315611c4e2e9921c8ddf3c3491645c5a89214760dc91c08a2b05bc8c3442f8a3a20aa087c515021d101e30a93ca86933afc75e867e865f02b483443218c620c448d5430b8c3a2022179c68d0b1a3a5a167c3bf24e50a76185833084f315a42b684491ee108e610288ca83a718d424c41c58c6a19420b3ca8f1646049451340a58c061b7c50385bd014a346474985330712059c9da8ef5196e174c4a2416782ce020c25680cf047209da0b3c66518e2101c063c4451cc9029633885bd018e029429882650861029633380c7206a3bc433286070c0617ec30285bd0c460e241c38eaf157e029413d86ef1d9e3992052c667206a2f8c03380930cca10240fe80a504c201fc6628cb7086a03ec1408e650b8a20d46618cd506a620640e2934a818f180c36f8665140e16f40b3827928021dcc0fe8fc500fe1bbc18480c71fa9059e33885bd0a6210c40528a07276a059c2de81d3068a0a7417981ee853b281c9da85bd02ce029412681d3068a19943388531084e4ba41f6829d274a0bcc1678cb685e7199c77a905d0b1a06041df89091fa90b3e55f8c1113a63bdc70b8be305e610dc391429d8e26009473241d38ce214c421381d3089d07be69e8ad083a7199414e82ce82cf16f433885310cca03840b38031080e109a0b3c5bd0ce214c42178a071f0a305c9da8167068a1e0482e94f282cf14c49da834901c2033406f8671085e3bc43328667084e0fb41af83210efe074c7c18167157e304465b89d319aa2b441978cb882cf14c4204851d1dea) (ReplayFast.packedGroup 6 0x470490f83130ef502be914804921ea027491186c9000644dc00a9073007603c403b86b1039e147404bc0910082489421d8069011e20640c38776802b00540088819083101260018097226d00560209225013a488c21d83530022488400a8049075201a404780f90b8a14f413e93bd245901260088041244a027491183530eda00560019137009201049128765081610ba008c015015e0042062c6e3186d02be0019137002a488402483bb0082489404e922306a610ec36484e901f2102c030845d20e61e0c1f193a90ece3d24915401587760104912809d24460d4c21d8069011e000c89b86c910320f7c1ee9073245603e401d80770042078435886f10ed60ea45288835243e06f45518aa1243600540e791c1230e06643bd87471bf900469108041244a0274364801107c641cc3fb86b10ec232941fa4011a442488c91591c10042010491280f9000644dc0248353087601a404788190212066400890f50ba602bc90e922d241a0a4441a89b9243e1d8c7c98693243607a41308244815f20642e9921d245a0a44a06409d808248940478003226e1b24725922100920d3407c8435081602741dd83d907ae41cc91587f713c21ac42918579241a174c8e0921d04be04240dc877b195a117c11a921a813b031422392e706c2007c7958e4b0082124c04e84b709b9027633e9221103225640419073079620aa020c003226e478c02090f5012f067c00840418082488c8f19227000644dc70783bb07b247048398943093a4ba2020d1e3012e10240019137008248843648f591eba4704045810903720664097813b022e027404a881904fa03940e8921f18160a0c90e8261015e091209dc003012e107c0d7412f877a10dc1a5806901f201243bb93ab26e61b4c3b193a9025e0e0436882091355025e04e91e3244e000c89b80970276488c9618e0f093a0f648e0894320e504ee09d90730a32000c0d784bf080504ee21b804124420d2c0348097022e131c8f180f9000644dc02483ed0d923d647ae87f71fb21ac43b5857919a618bc8e0808b021206e40cc86d503221dec34995bf08ca0aec2869308822f478c07c8003226e1b2491481bf09d6045c098c10303bd045e0209221244e1b2438293cd0fee41cc08b8a4f2445045e38080970d9201049108705279a1fdc83993a92452478c913800319a6041442d80ef982e461a04bc04124420eec1de8e0f244501661de84370d0e11fc37287751ead0106001913700b243d4020801080b3016440c841d01620274a8d84bf012d0276222922c812f206420e80590162000c0d74041833e478a008c003226e04ec91380ef000644dc02086c9013a41cc00892252a7650e2008c09d20e600440778003226e010404b86c9022e488c4ed852f0d621acc2bc936d0262478c3648003226e0104040841500220da4693899d238102760088369000644dc3648f5d00a60f7c78591e302de461c0ca9223086e068c9128359013a06ec20d82d4813b025407784eb2452110c8e0845700ca000c89b80410d92206404e856f031e09f4625921e834710dc03280ef008202242068353013a25cc36086bd0dae4e5c34d8761025e30dc15e83f708f6120c28788ec832b00448f18f0b02de461c0dd8003226e1b247259229022e13ac912840d05a90046910801107760ef41e492230dde48aa008d22118aa1b0436b86c91e4241cc2098003226e010404b8f5d244e00442378195025e068c91183d91c1e10a40d68acc83473154360876727521af4209808900d20d2c66986d107021a4c31782090aea16bc15e8c82832b000c89b813b82124702008cc550d821b5c07780410d8a0044098411787a2383a08ac0f7062d041623f8515244d031640c80c512ba03141ab87c920e603d4001913700761b241dd83d307a201dc91586b70e0e041401088190ba648743b8922c820b13a427a8003226e1b240e79187020a478a062c0c528ee48b2062d227244213a400191370d92478c07c80c520e61fdc03086b7244a1c1c707848d02a6461c082c94d020706648e040c580060f6470780c5230e05bc60b40c5a44248942058435011e03e42748003226e1b2440c806503760b5487a80911926065c774827d01ca112491640618fee52247774003a44e000c09d8061022e0314910805d06ae39ec67a84c10b762bea062c117027620640629073020610d465c40618006206403087f90982571409d81150e2e04147074115832a018402a813b06ae0f444589339022a37220cac00310320184ae2813b018a41cc3648f5b1ebe4ed41328195243a486c91480fb0872478c0818c1124420f3c532922a8277206400180c520e613a4911811713b610dc07a813b081211740f08782832b13bc2788efa8277040c91080f500c2000c27486c91032402467a90f506b2333c91286bb081a341a08bc00300c20416246813c8207018400184e90d92045c3fb9489100d03160ba8e6080c3000c27486c9032e018487a805523c647040dc80c5244203e40ef8705279a1fdc839922702ea26c2062d1e3238206e40cb800309d21b2407c81df0e0a4f3406289d320e6276ca3a40c5903203144ae9072818b478c8e081b9000613a4364819701f2077c38293cd018a51d2074c409083a1dcc22e40c586ae018487a805501220eec1e7922b14ca045469e803480c3000c26184e9012e)) (q (ReplayFast.packedGroup 6 0x28241b98a3509e2286c7628a2b144e12042d48a328903198424044f1943a01c4517820d29361cfc2db86150cd6197c5194373895e01c41b98a2e89c72fa451a44af943a01c45178a330b52281c0ca81b315c2287a241c5730b0235cc06e42f789860afa038ca2900e228d43129063146501c60388a3685a7115406e407180e228942dd82f709822b6406e8a290cba1a2c30e8a270c2e1184169858714623cbc1d18a1d0906286c2d98d4b1836282465a8a2a890716ec17b84c115b20c4c66181c7027a221c8ad864f22890b4e17b8ad9090616ec17b8ad91a320b4a241ca2901ba16ec518876f074615f41df929088f718d4323876f0c9901c617b865d0d1628a42d88a270c2e159406e87b3180e122c4068a31229e131c268807114550bde519846f0906281c23d8a2d144e185c32f80270fca1f1417b905d095b116406e4483941212b4519865f090512b62d38a328907289c240cd37143911ee2d885b3144a281c50d446f9bbe28b222fca991c5a2e32228c84b222110662fb8418821318bc08440818072020208ac1bd022910f61718e50821f24ec087416f82de3ce221dc0671dd910be08c8150883f14446e5441d8cce050a20dc1732979106630288c0882316cc99e440b891e166a1d2c9c90bde1fc21acc64901ba11645c440dd963e2d9c06e8b3706b2102c511435990560d645b48b6516ce2c7c06e8b37057618641d28b7316da18ac2088b4d061a27f42e88e3c882318ac230868d05c60d0c1a38e79061216943d78d4909fe0404256869d0a710d6658f83591446037459b8b67081719245b2435986b230541d240dd86b20e9406e8a23182a10442058b4c88232dcc5b48b6708323894406878916da18ac1ac83a50c361a3420a8b6516c62a0420892f28833037451183a506122fdc5a6834f85c60d3a06ecb670c66051c58f82b90c3203745b98b6502521184a958d9f03161e1c37387430f2a134c352816102c65354170848901e20c642a28694882b199c356830b16d5102e5b98b1f01ba102c2d38b6e8817186455243f78cca1e0464d435996e60d645a68a8b163e2d9477f873507134a9490a4359874a2c7c1ac8b650712123c5b380cb14450e265b38b7315162c7c5b2812b0c562db499493db0f0d0d661d2838905c64eec2ff86010c3619642fe92c9163e0ae43468359151603741fa8b050b663be21fac2f10b7a3abc4964389874a2c7c15c868d15160374511911d260225bc5b48389160a2d9441685af0b622dac5b180a51dcd0e2658f861907110d665458b1f040a2d9415c8358874b2dc41d283f5040a01ac41543f5963e40645b843d38c263f1a1d2cb71163e0e945038f0315150e965b88b050af616cc2f28b708713037427140ef8b0e0a6c68c80ef266d029633680a4870318643f18acb26020da495082d086ff2fbc0e14359935a2d9a1abc63106221caa1a9c38529b90d464de840b124d0d3e3468342869718643fa432f854a2d8218bc3cb22ad0c4ea8f8caf08610c3e3dd85e929a10b5669787b70fae1ed495285af28f6453c76e8d8d0ba90b4e14d955c858704ac5c442bd936a0dcc50942a3927e2aa213ec97f1a3907162c381c484bf13044e1424598c62cba11ac12b1595082e994956f04130dd45b3420198b614d20f2c48d17a907862898538839f082c5df40d582d603520d1ce291e65065628d8a2e832313142df832e831f500c0d7418b840254aa0c4c62b099e185c6b64187879240c2026c04d036104ee30e8d9c826308fc18e8304825f131c6554117a03a045c2d385af15e5045e5778627015a0e7c08f857b2ae64072084c3a50a161522082ccbd02fd040e26092b881df16f44ac8dbd0316017ca3c40e98b4e1f62061c18909c102f66e88ae7096502be1e99338813b0a9458e4077813a02bc03b85df00910276413809d054a02bc0248b0b0c4a418c6c940af8ebe027603b8049055e0b9c7c88a5680ef01241738a4b055e15fc3af8076812f28bcabd8b8a80ef3e442d9945880930abc6e782191c520b9c9074041a2fe41bc0ae91dc802b19d446c8d908023033c148905e8007478c02490f5002a000c03186d88007004427580f90082489421e81bf011e000c89b86c900ee040c7744077813a488400a80af230e02f403b8cff245901de00a804921ea488c04b89db00ee547a04bc041244a0d4c9e693a901f2000c89b86c90186025c5f99072817b004427580f9037e000c89b86c90e0a04c2057c27d002213ac07c81bf0d922064057921d245a02f49cb870514cd02f60019137020e0274910801500221b2405e40af815e48b205ec68719fe488a057c003226e041c04e9221002213ac07c81bf0d92174c151922b03ca02f43829223272e1a1a04ec015009243d400884eb0082489436480610db1005600884eb00824894364809d24460054910806120e60f64913409d877602749108015802a489a04ec041244a0d4c00884eb01f210f4364840b00c211748398783012e4ea406140158776012487a801109d603e40df86c910320f7c0f087050f0600540ef40978022000c23f810501de489a03bc16f244d01a63b486da802b065c07490088023489c914809d0022005402489db1dea43d200ac6c9000644dc914801520e600ec07880770d6215e40209225013a488c21d8069011e012487a80af230e06ec3bb809703a2) (q (ReplayFast.packedGroup 6 0x1940c2914f10221aac08280130d1a4b342b985af0baa0a8421e834116520c249ea8b22830b041426384cf09ea2ca20bfc17f020a2c920bfc17f01ba01940828459165213d4263914f101e1e5c4f28b2282ff0414599412f8faa004c032810502fe0414592818500ca140408280130d1a4b342b9814716662c8c23081f112362ca41fc812f16410616082868d259a06142c68b2a830b041403280130faa05fe06e8b2502ae051c096c3a30aee46a4a01915a824737eca0c410580ca004c0828369030a0724263817f020a1a3496681230b1a2e6426784d1175e04b45d241238d1a4b343ea81052672048c7a08a4101b90726032817f229e203439b8013222104b625d88428247041434692cd025a1a349668123020a14c434692cd0b1a19542fe8e2113de0fd40e44123820a048c0bf836900ca004c30c818517322ebc0b38aef1aa50616697906d0f7d05fe082836900ca004c34692cd02fe16345d08bbf1a5e1ef43c79329172505fe082806500261f5499c817f030a083c11d8da71b8908ee009818508b2083e5b38071028e4664a019146830b05fc34687d5020a4ce432a85ff030a2f547108d3f09660d6a0c2c68d259a04b4082417f820a004c2cd8123027a451a091c68d259a13d40968bd4820b1a3496687d5024604142c8416784aa2efa091c68d259a163409184e90026059c2d788710671059e5df865d04aa2bbc19c412380ca004c34692cd0ae61954091858d02ce2edc0bf8bae82cf166c15c81670cba05fc54b8b8b105a2bbc11d896682ff19742d7833882cf2e845c98bbf08c214040f8820f170608ec58c41238d1a19542fe86010bfe4b3430d92c9020b004c34686550bfa04140918e0d02020bc40418f6d009e4532091c68d068d041685480dc80cb1f540828bb108b21a3496687d500260414032858d02462d9c9e493d51a49048e6f984591a8d019608280650c321f545d88bc517362ee409185af1489048e34692cd0caa187c3ea810517622f145cd84cf0ae618041968b451782357c09193f9184d048e5e28bc10b322ee2082c06500261f5434686550c3604142d285b10b66048c0b38e3b08a235aa0b3c0650faa1a3432a823b18260c740658a3e8247355411d8c08820b019400987d504a23734a8a8dac80cb01943ea8c7c80cb1f5464580130faa1a34654806516524f249ea40658d1a1f5432a85ff195201940828123074e1f54654868d259a15cc69f8ed309820c24150850a8247131c26884f70976325a082cab3143a3cd426384cf09a22ca470e8c9680cb1184009859b1652133c99493d50f0e0c243c9834f25f62872009c0130faa2cb4009811f0faa059c03284fd05850196091861900ca004c34686550c3e1f54082817f1712355426785b11ced05fe09581050246059c009811f0faa13f40bf845715a5041609181670026047c34692cd0ae61f540c283a7097634fc7698105047a0c24150801b010613ec263850b9afe255a091c1670026047c3ea84fd024605fc18ec4c1074d048e3ea8013023e059c27e812305872be40958dac82ff0b0c5764123823e059c032817f08c2048a0bfc7d500262e320b3c61900ca004c34686550bf61f5430d88510b36059c53f898d186a05fc53e8a79148a29320bfc129028e36b45c48a191995059e00987d502ce35540948a5c82cf004c3ea88510b3639b4094814588ae2e22032c0130faa363c08f87d50026322c095812915ca13f4536401380ca004c5c2412d9f8a0d1a009c68d0686019408f812d032e059c0a2831d0d1a19543008185068e04040098837060d051634693dd02fd04b60a2812d00ca2a3a096c065023e166c27e8b89099e289c2f1812c828b2e4c032c145025204ac032811f146e13f454f41459666019603281450b36047c543812700e206141d384c10a32208a0a2c14500ca04ac094859b0d1a4b342b98071074e130425d8d3f1da62a4c18482a109a22dfc4ab414580ca166c8278b2480cb0194592812902560194548811f0a1504b6541926a8247133c091406588c2047c0328b291236133c50e812387f205140bf4065823e1a3496686550c3e04ac091812d02520194285c4fd00e1019615c8a9508c2197430b84cf19d2116468283f9101a115c03287df0a0229c4442858d10d513f634686550c020d3c710834702fe04141478101039a006c6d282b1140e51f435441058d1a04141a144f1906a0d12271c781185912be825918b07aa150c8d444838afe2f0a21acb5d153607645d9434d8a4203720dcd13b02be3e6483c410d8372022c086904b235a10d4060410d8372022c032815d021a429c1a68c3288f318d45fc446f8c4e4b521bbc65f1d510dce0b3812702522a1a198ca1307760ddc1bc8825159e0494633407186e601c45178331144a16d430a8a370cba1f8c3d993330f86203423c846e8903197455244798cba28740388a2f0c6a28c4514850115fa15d48a784791fe511be240848308dd120651b8071145e0cc451285b5144e34042f5437380e2138c517433180e228bc2718373144228740388a2f0c2a186c2408a2d09821a2c51b865d095e270c50f830d0662282417c881c895f28dc32e8481145a1a2c30d8a1d00e228bc30a8a1b032a16dc57087e3143e4c04356888705a112061b984e9095e20ec51b8a2100e228bc30a85af18d90dce0388a2f095e) (ReplayFast.packedGroup 6 0x21720b2d45704f504b601a88551e0904364538d9081ef4c5415d8b4881b733ac5039420819f3ac4759867e817b18b43198dd281633d847e040a383e63382026c5b9060501160fd813c8027383c2144005800a004c171807103e201140268a87152a2a3cafb8a9e809b01140f8801305c601c40028373027a0134032c91101962e22026c07104762ca2022c01305c601c40028373027a07c4346804d00ca2a1c0a38f352216131c0a8804502a501960f8868d00260b8c002804d00e254ac3c8873f06e64442026c07106e604f454785e3221605440a98dd1008b2f7c27b801b019a130405840058d1a00140e2806500260b8c03881f1008a01345968b23028e05fc051858d0ca217f405e91b1019e462c885854325ae46a48d984490ffd033e8d89179023e30bc0af8e33095e359c0da40bd80260b8c0a881530062033407083b90a51028e06e83750aee0e8c93c91a925e20542026c01305c607c405180cf1676013403893fb0e6a1d042f08b92809b004c17181f1014603dc3468005038a05fc0328071023e04b40af80db06fa12fc05e804d185d036e0518013019e2cec33182b90d1a00140e28b8d03e20b8c03885e31a7218cc5c3846501b604348d8858d0b360d62086c18f1ba23ce42618d5b215903de03885e322f22b9c0c78dd126ee130c9058b8709922e22067c68d000a071400982e300e20614067811f021a03dc096c1b923cd043600980cf023e553c0518b87057207c417180710bc600140868309137e2e4a086c01305c63d14086842f060504368d88c2f0b1a085a07bc0cf023e004c05182b90d1a00140e28b8d03e20b8c03885e31a7218cc5c9865d01b61194aa78b86819f004c3468005038a061405182b9171a07c417180710bc634e4319812d01ba16345c986510cba17fc30080cf01ee036c2328b87097e08a405e820f060503de8c587fb2275036e2a185411d11033e8d887fb22c9028e00981f105c6032c038404580ca004c171807103e22c845ba82b90c66051c2308d9f0f2a121c2638b8319ce246c5bd400580ca004c171807103e2001459080451d0e10bc1818b390c922dd2022c01300ca00140f880db05c60cb48bc8967008a093459082b9116622dc319807116ea11840948d9f0dce1d0c3ca87d702c653541708487091203c40de8289087e4d546f285d4808b2df45908219160e08348c1400580ca004c1718071000a1fec0a881531ba23ce401886e101be03841f983ff0b8e233c858815f2232458c8aa866922c1001606d819700260b8c03881f1065a45e40868309066e464407b8165000a460c0f18e331872412c12381ab04d24634390872f14160e2c3a14005865a004c171806501b60cdc8bc919101ee0014126819726863b0c8c5904b048e0a0413880a2800b09348c88197019e028486b81e3230608dc8c582811c8a0a9c01b8005008a00e4398821b234a412c9e983951e82088c25791b083c7435c8c882051cba3784139416581b60592086c0db021a059610c91830b36115c6f6410d9e8a036c8bc819700260b8c038824d055608f4086918303c62cac128904b048e03c4137826321ae463404d81ed02c909460388edb221604a45c541e39e8a0aac06d801305c601c40f881e31c66246476d90d7234a54847ef837b081e2e1c13e8b8883c7036c00982e31e8a0aac11e824d22f246840de8197065a412c078824704de435c04d86c30e0e115c0f1424780260b8c0388c3901b63b84032868d0c36050c65a92d72a2206ac8d290d70f4e103c46191ac821b0aac00982e31bf6043211ec03726f2412c01e8039230609ac86b420f8a4a46ca086cec3283230e206dc01303e20b8c0a38070814721bc86b40658c361a34009806505c6028c4c680db043213140a181f1031e01c41078251047a091c0a39183231a2c240f6917900260b8c038824f04a6464486b83371ef61094210897720962ffc8b891a5050e03d401e810c848f4d6c1238f44847b1a3430d86ad1715083e08f8c2f1c660e7a06dc01305c613140f884610c2e1a34051861b131a2c54032818f00e2083c06d842b047a09440948b2f16562c6c3198407058235ba128c1472215036e346861b00260b8c03281f1098a063c03886ad14fe2cac6738c2f098e036a11ec11f1561083e26282e303f738cc0d840a38cde17ec66886a70ca23d04051937880cb004c171868d00c907c600982e30d1a07ec0f8820f1732019618582f300c9083e00982e300e22e140fd81f1173a2c94094868d0c361ab459e8a1727f62e5439a8ec5278a2c2c1368ba083e307ec10784c1002607c45cc82e3027a2c940388b8502523aec2e1821916160834899420f80262c941718071170a2a4409e820e83e3004c171813d15222c940388b8503e2083e11e8b9683e3004c171813d152207ec5928071170a04a42608ad903e107ee0098b2505c601c45c2868d16ee07ec5cc820f173908f6094823b83ae449a107c1290572197c2d5820f16ce163432885fd0701083e09483752a9507ee0098b77164a0b8c0388b8502521a345ce850303f62e6c31a86510ae6317a0fdc12908e107c600982e301ba16ec189903705720f2c70941c980ce376a0c2c22f03f62b1c180417f958e3772097d16904f504167198ec304f501963388a0f19a1004e0828b330d1a4b340bf858d020a04bc50e8b251656))))) (q (q (q (ReplayFast.packedGroup 6 0x25a40d2800d13ea4b6437c89b70f1604ac99489cc801b236c778800c834b064c42c4133a64224aa055c615103901a69908954801301a4055808f011a4e3c3e88751001200a410540ab805201a40c9808b01120234444894b12ca4e2c3a786fd1c6e2cba034c8db03263bc4055821b041e00244f4800d897625e495c4009811e02340f640018b4e003400480010116023c044808d082e4efc1cd903d034e069422a81d5070601a4099420f8cba08ec2d38457041e21b211dc4571331083e047808d25b21bec37f87c5041d086e055802912ca254401485ab11b63bc40478089011a4e3c22b87cf12c21df434584bb082e0afc4ad845512da258c31584f30a063a92055c65d0052023c04680ab12ca169c9c787c507362402055c8db097a064c77885bf257202ac3048469047627a44e384cf0c56086a11dc08f011a4e3c3c285a70cba175c81e93330612185c42986df135102ae31680ab098e236c25e8ef10b7e4ae40c9821b811e023411d94f5271d02ae46d84bd03263bc42df92b90962086c31680ab047722244f492d927b61bda10dc4bd03263bc446d85bf2572023c10d86810bae22244f481d90eba4b6210dc4bd0962236c77885bf257202ac4f484cf138d02ae1fd84bd011e02342d3938f20ca1e1418488530b7e02ac32e8431071e31ec99941f18b4e29820f1c6171aed064e46d802903c6064a0dcc3110116023c2538b4719bd06a609487588327064c0f880268327022c0c984c7035206e449784e1284e344a0dcc1f10326131c0d481b9043622820dcc08b011a06e447341a983e206a210dc30d0116023417d874d0e520224208420f8b46176433541a9811202344b488fb129e06a4495419383e208ec0c981f10476022c8ed935b0116474c107821b099e238211dc08b011a47140f8820f0116023427591b6841f022c047808d12c227d45a088ef13d24e2c2d694bf0b4107c65038247041e055c11d81f10012022c04492c306de573c2028403006203840aa90e321d2438402c90d4841f07c411d824706de022411e800b0806111410790fd136627e40948c86847b08f4123c1f105fd08f611d92d7080908ee25f81f1036108a6a0c81b48437256c4e6830d1279083e711808b011e27744cd89b70c2e4b3c98693330b56280a105c92f1cfe24020f8c1f1015a082c22b89508417082c22b899a8417023c046845703da2662104c36b01b907c6047808d12c227a44fa81eda71e1f144089214837318b44f941a99cfe1d340d0c729082100a601488db03c600a446d81a9113a3bc40d080050916123c34781b903e208240f641b98116022442e8829037223aa104c61b12f23444104882127022122104c08b011204a49b1820b10fa1e4437f932083e313042e141ed811602244368839131606e65ee9320835300a446d8005091e022c044890d035220fa0d0c005091e022c04481a1121a20fc0f181a99c8e21ca0d0c89d000a123c0d081a903c620820d4c005091e0684044808d0252096c0d481b883c73bc44bc88f28373001409493630916186c347820b265226ec4e28879131616ec65a41a183421be4980878b037204ac81941b9943a23e448941a18116022499081a702ff049c50e402982fe068446d80290372078c41f81e3011e09f44cf41e383c62874047827d1225078e047808b259e1e943a8879f0f164d8c346861b099a04ac73f882f104229fc22b8838837326ec0148849122e032c4d141a98f221cfc494402992f206a448b8005134612444b889bb05c61a3430d8089011a277426e8453099e43c44c7874f102639fc7128941061256141a08e0310fa04ac014913c835300144bc849105c61a3430d808b011e02240d487a50dfe1d440f18e7f03da07c44cf90e7264206e4ac2887883e30b8c346808b03e226dc9e4872483e3132423282e30d1a001424881a90f4a1d4473f81ed0dfe1e7c3cb878b0116023c04490e726420da40f888d1264e26145ec834e83e3186c4ac81f110d6105422b896a83e3561c69a888514fe26520f1c1a90f3e1e5c3c58913120a243423284c92b0e27940f1891e83db06a43cf87970f1624e449e893308c61324ac389e51292078e47a88d08353022c04792cf253a267a0d0c17f0116023c4f889d1138211940d08b2912f212a420e87a516821d4473f41a193ea2704316867d000a022c047846509a212ac252879f109e1e2c3cb8491090a25d45c483a325e641f4468836912b2278a0bfc08b0112236c30d868d000a05fc0d081a91652213c24889c112ea2e244bc841d196a12f4441899326424c4469a41a9834205fc002868d0c3606a44bc841d196a12f4410886d0922114c43541a98d1a25e420e84bd035218640f1883f136e261c171899f1cf216ac4d741e3800a022c044812b26421be43c58477265206e42488844837308244c541a9800a241c50e849108a624120d0c68d0c3606e44bc8cb503c6068444788612bee21e20d0c08b0112075c09381a10df21e2c99481a91225078e04580891652391c44141b997121a3430d8089121a25e40d48cb510e505fe346861b02fe253c32e81b9127223f40458089205625e465a8864837316cc2d888e71d8a24d20bfc68d0c3606e44bc8cb5113a022c044808d1cfe1d3c37e93211106115c17e85b302fd06e6047808d113a39fc3a687c5271e26ba0bfc86d1d8a) (ReplayFast.packedGroup 6 0x402a11ac0490bea17cc2b6835a83bb0f4c0798049077619ec30e85f50be6186c2fb88f10a7a15b4abb81dd088a112c72a84b10e1e3fe47f68dd90eda1dd43b286bb046a3d1c0128cb1016908d64f589b91cb63f741ef900283bb012430d861d11e255dc1e980f300220aa42e340f3809203cc1b483e907ca05e40cdc57b1f7503ce0cd861d17d2189c31f87eb0f1203cc26b8477191236dc08f812b2a9e2b8a0cdc61d17d22e2a0ccc67b0ce617dc1a181d103363ee2040c61b0c3a2ef2024c157077619ec3398679009215ec7dd900507b20f440bb81711e52397c7f083491dca00fc0dd8867065a07740cc8f008093012433d82351caa020211ac61d0c360ebc1dc40818092055c040801105520aec11a435f8c362a7215dc61d0c362e449f3808d00220aa468f85f50be617e42e391a30ad20a4c1838b49057647fc416811f153a186c8d1861d17224fc4aa783f111c62fd4ac542358b8e40420cdc4b3074d023630e861b0771004630e85f50be6186ca4e941105620e0400888f081030eec30e861b019a034408080ff05560e7c7148e2b1e0e39d4040940907e2103479f40819cea1024040819b1dd501260ab83bb0c3a186c33c8cdb07a6040407f8ccd011a50241af840911ae0da48068049046a093472f87e71d1d08d630d861d0092347c9f38b91049a08d4401408d8cf619e421683f10c3602321f8c61b17010f4e66d94230c3a17d42f9861b01ca00441dcc8f106b50e9e30e861b18550e7e30e9499114e0862091c1570c3a057c0ae8e9502463b221acc3591da9068e30e861b0432068a1cdce1902ba3a721cac67b0ce619e40af815d019e396476a438f8c3a141460181cf20b6329a1c1d4230c360b9c30e82191e66209c2f881cf06223eaa180c61d0c360af474a428b8bf2186c147828b05220c044848fd28703187430d88ae86b70efc80843599c72057478943519c523a8a1a7c1271d350d06315831526250cbe261832e867f0ddc597432f8cce4ae217cc78d05f2205218ec50306a10c3630c848085ef0294347837d05ee260c15a81e285ff16cc2d38be685fb0e5c1c889a127d5091e3bc824685f72f1c2d3808e834f069c1b542d59a360372167c26b06510b0e03e82ea8387161c31a81c284a74c542f7897c822b06f414181150e0e094a052c4c1014a04ea143c20507a617742f493c083932a6c8338b8e800300040e4427d800256a2139c001103d09c60008aa281830004060426d80021aba12dc0011b090876000821c84ab00047e5425380022f92128c0010eed091e00086a0847b0004720423b80024d5210dc44b044d083e1978b1884170a64146833e83e3163c090859083db2d1c25141e38b7a029424f41d58cba15920dcc8f50cea36f20d3c64f0a4106967038efe83432bac8338d9a832716c45bc41339e322e8a092cd5d14b6032c6a841218922001208ecd9f0e7a1b9c3ca878f07e104360948f86820b095c09e40c986be0d9c2b840bb877a0372005c00b009d02a60b28dba809f38cc10b86e91b2209ea005c0b31c6602ec06482ab0d96048448c9379009e4f9c0108071020a0d0c054912d2286002c2918413229a2df441a86a3207e2eba054c071025202a41948b90815316fc0548372820b1a3c366811d06522a745da812503ae447a064c0bb1b220414a028192817704cc29e8e33049a0cb48fc90f901d6068406480cd01a20aac0868347247209ec13b868f004a000c9398067050232ec15392690e5a348405d9270834338cc87c891926f2496c027914b193249b436083d927521b44932413380e238cc126832d026647e487c81a105564de400d804f229605646eb8c99233a1b0ca2d8707053e49c20d0c1331b22041438d9272826702cc47885bd0242041438d819282430aac36589192a7102ce34694db29be17f4099834706860aac1848121034234243e686cb1d2601c40b385750165068634e8e930de90486a6f813329b60484684800501ba1bd42de847a82431a3473394df00e20efc09040b3978a2e6c5d881471392133c2f780b28327174c91d4133a9be0b3a047cb31178e2a747278b90811b115c5da408b9d3e2cc2044cb8908ae3542014c0ad1fbd003600082d4801310948b440018002189c000863f0fd6235432f85a71492000600080291151000600088950112023400481a10df500260d2808b011222f4990889c800300240c9808b011e022400089dd111e26dc96787a50dfe04ca000c00d0002069c0048b8913a2022c0478089259e1e9437f9321165100060048e230116023c04681b90f9e1e8c0ea800103e20024047808d207a2752000c009034e236c3458e2303721f3c3d181d50efa1f4437f87c51de200a40f1895f00023b9c4c741e38012388c0dc87cf0f4607543c2808b011e12a42ed85a7266506e6004808f011a06e49c781d58116023c4eb84ab138d06e6047808d261a06e49c7840713ed06e698688db0d163bc40dc8ee71332078c4d741b9811e02349c741a78326023c04681a70f421f149c78888834f00240c9887d0116023c2558878801b00240c98029001a21a444781b910f9003601480090116023c044800d13ba25a40ec879b08ca2732006c0090116023c00692d90dee4c342538917134601a609591bc801b0024014808b011e0224480895f094e1e9437f80688013002449580090052)) (q (ReplayFast.packedGroup 6 0x2c42008c0010c3a19e40f98010807f1874126821900023e947a5824f1f11006602580490096018c036803f00c20062036c61d0c360eec2cb906080c3187410c853d00c2154c7f883811e9610dc194803d039e10247c088771d95018606e85f50be6159c1ee900680331874031803f04320184025806d0aa60062036d06107d2037200cc0190a7a18742fa85f30c36159c2cb83bb1fea01cc7f240638096155c2b19010807f012c01f80499cbe154c731403f809600fc7f885531fe900fe030804b0a7a000433c803f0aa6418406e83e9009209ec7a588a3007a231c0318ffc807f018429e861d0bea17cc30d85670b2e0eec0368fe5007e01ce36887750d76231a036c0010cf2012413d88a31e9a3ffc01e88c700c71ad478440618002012c7d285571f2e018479880011c6a00f47cb83c501ba03d429e806307ba3e547f786d080c700047cf40618002187430d8049016a028c10c8f95006e39f412680b0809700042e98e35079e03742b9853d1f4e158c7cb83e907d6012c07a800100923cc44f586b30d7e018473e803d1fee228c7cd40618c361adc383944d0c360bac000817702e23ab47878ed106da067c22b894c809700042e98f8e8093017c05a402f8aea120a015cf4b00023e9430e861b0cf209ec7478e291576102404f4019805e390c0258e2a8023330410c400b906a410a000c0110002187430d85970002002c01589911cbd002e01580010bea17cc00580192246397c00f92c68017012401580010c3a186ca3585931fe2397c77a8e0d0015012601580010c3a186c0248593017e397c0808ef51c1a020c00f83b500163fc2024c0190056000430e85f50be6186c2b495770092206c72f40498202020c00f89d8805700040318e0f0cf619e4024802b15f5012600c800100c6383c03980dd0c3a186c1c88049132e055c24984e910363ff40308fe080c70004820807300020374830800100a70f3c06e40498002037430d84991fb60f34802402f807e00f479b402b90c6109a00cc00120810046000861d0c36206a005c0dd0cf6187433c8e5f077a3f841c88397005e014c750400180020064049802b0122405ca5740018c3a002c0008bbb0ae60a844e5861d0c3619e45c88b31177a2e7c5e382fb08c228044858b17170202b419e400180020124008800b0c3a07c2000c0490022002c33d85f50be6000403183db0ae239543398343043617d42f985f90bee06647dc8925188a0e9a031c00100160124008867b0c3a19cc30d867900ee018c07f82ab125a394c2188abb0345018e0088001011a01dc02486730686002c29e80631f0610cc1d7892d02ae186c7298f131c723eb47d780f91fb1018e33983430bea17cc0c183d715aa086c7898e391f5e3b544c48fb880030124008867b1caa002c066800b00da06dc02483370a7a00440ab80cf00c6055c1dd83e702e200047138f171e3603d40f340019bce000476c8f6705ae3f0a000c0f9086e03540008f631fb238ba06ace3f1fb23efa000c43701f20a24000826d0d621dd436883a92a46390a031c3bb0c36394c72b8f231ede3f247f5806301ea0a2421b826d04a21dd435888be819f012419b8011001605b41f180819dbe3dbc16b8fc880db0124046800b0bea17cc2fc85f700da0f6c1f18ab50ae211142258c45074e400a036c0490022002c0ab857305421874067806d0c4e18ec3f587890102229c55d838f022e4542040c5050bea17cc2b8853d0c3a17e42fb8433088a112c62283a70e223c9472d8fed175a36a40788fd909ad01b6067806d0101033e00580cd8aa20f5c803406d80920cdc1dd861d0bea17cc2fc861b0bee15c40368e29114e10cc222844b188a0e9c7928f731cb63f340de827280db002c2b982a10b5e01b42ea408d80920044005861d0bea17cc146829103e22b5480340778cf619cc24681e509ed0126024828d0c36187433c8077089a0cf2024c0490c36002c30e858f19b617d42f9889f0b8e2b52024c2910be617d4a1180110016187430d858f0ae22b541ed82e713dd004633d804903f6186c175801100e1012609e867b0ce6186c33c804905d6033a024c61d0c360af2008ce391e2619ec339867906b2057c06781130209002e005819b00920352005c049019a508c30d8a35011a19cc00880d500160d0c0e6835881ab186c17540cd8c36012451a808d0c3a033471480f305660bac0058f13072a38e2066c0cd01aa03ce154828a81ab186c0248a35011a19ec30e80e501aa507c6fd8ec3283206c40a78301136a0e6a06ac0490cf61874339861b1e963d0c4788497075e2454abb40cd80920044046c61b0c3a0334068810101fe0234155839f01aa28d47148f071c56048c0af8e591d45035630d867b0c3a19e4194843101e6073c0ca93510fd61cdc06a93e71252411a06ac67b0ce619e472f8f29200a057c0ae834901aa3b92079c61b05d63cca046c101019a01c430d82ef1e2621d40af83591cb2225a024c3bb009203cc046810101fe0fa40ee861d0bea17cc30d867910ce0e0c19e856d11e107761b480ff0202034406681570c3a186c155839f186238a41c08e2b1cea382479d8b9111e2333c21b853d0d621dac1d483ab08ce52a2046c3d301e601240ee8381055208d404685c72aed08d607983810552012433d861b0bee08d41169577088a112c72a84b10e1e) (q (ReplayFast.packedGroup 6 0x2a4c00880708033007c9764011972a2e8c1a78b86801706440d940018016401c005861d0c36000400895770771004600883e32081000600c8011000219ec30e861b0cf20f644458e4b1c1e0374213849902f20cac0c089231f59006600590070022186c00e849702f20062005c0110002187433c8019005600dc02882191fce07d40b28dff0e92055c0bc804900160f6c1f08feb00763b7c7ed9003020e0162005c00b0022006433c80370c3a08640288fe703ea37fc0bc9004801715cc00880190cf200dc30e821900a23f9c0fa8dff02e60094015800b0bea17cc30d88f117224f9c2b683d5008a00fc9f8835f025600ea022c0010cf2187401b8011043201447f381650cf6109c02285188093004400c8679006e187410c80511fce07d46ff817300be00aa022c0370022014400c8fe703ea19e430e82191bfe05cc33d81ae807f004401b80250be617d4a04856c806f00ac00580190022000433d861d0c3619e401b817907be38cc13d84311c52240c1f84037807e002c01b888d0056006400880010c3a186c33c8f43200a0f6c1f08feb1fb638a413d827501fa38cc3a4829702ae3b7c0838059200620d404085531a5900fe00085d31f3d00de0058019006e00ee0088179009100de00880010cf6187430d86791c66011413d8350805700440008679006e0b140154037a0760042015c011003200ac0bc8f430016187430d8e288057002c00c8011000219ec30e861b0cf21ba4a8f8a0f04f626d401b8350801700ac263803b00161b1c025803f1099012e015803b023e012c02fc01100fa00640b68179000219cc30d8c81108e13c2005c04b0056006400880010ce6186c01082c30015012e01584c70c3a037402583a10b05012e01d802b098e006400880010c3a186c30886c7009605e47cf8e11200a164c77a903b0a7a154c7458f43000e3dba025c0110cf6283c426403b8032004433d861d0ce6186c33c803b01ba012c0b985850b2e0d22025c0110cf619e43748313065100ee02580190076012c015801900220004339861b01da0d1401f816d02e63202025c019002205e41f1804b007e04f2025c0010ce619e433d8ead0ba60d2201fc0110cf607ea015c019002219ec01f802b009605e40fd404b802219ec0fd8011009305cc75c402b807e004433d811f036a3bd401f867b023e06d400c8011005605e4719402b877600fc0cb801d000218740158f9f1e46400c07d81bf0872408c5c48b290252077c38087090ea611741bd89df1bde09c453b403f80320074008861b007e05e424b403f80320074000803b1f3e3c8c80180fb0872408c5c48b290ab604ac43f8af1022a29da01dceb9006f00440b9813c805700440008f9f1fb60f842e99004803b19ec33984f8803300047c78019003a174c7dd401d80220f8c7d940198c3a186c2e640118022000430e861b003214f401f801d1c6a3df47aa80f52b1e4e0c358802b07761fcc2cb8fa48057000430e8f9d00f251cc79880370076055c6fd813f1d59007601f8019002200ac025800101ea19e430e8219198207a400e824d1bf614f433d86730ba60184024832d00be01e4a39803b02ae04fc75383491d8227fc2a88eb680bf1ac435c93830e663ea4153827f1ea1012603080dd0c36174c33c80010c3a086466081e9003a09dc6028dfb0a7a017c35893831f52000c176804880c3187430d83bb0b2e37d202fc07928e600ec0ab813f112d012e01f8679000218740158219198207a413b861b003214f40088e2f0ba63ea472f8e630e3a165c2a887750776018a024c3bb1eee14f40248f630fee1ac43b586d11ece15447bc40498c3a299445183991ece3dac0568f0902821dd475386bb17e500fe01f944b03ea3f9c02f80370c3a086412680190022186c024804b1c2a390c2e98fc10826397c7318a630aa23922025c53d0ba6012c7f08f631fca27fc2a88fd6809714f40fc86b10d661dac35f86d11f823a3c74885511d0901260008e351cfa3e5452981f8807f006400880010c3a17d42f9861b005638d47988f55009615b401f8fa5049a206c3f985cb0a4601247ca404b800200ac79880111eaa07ac71a803d01ea382c30d80190a7a18742b9859700960eec1268f9d0b961ac435985af0ed64e0c38682231e7a3fa46fb82b90aa22e447cb8f810da21fbc319846106aa32ca015c61b0022006429e80010c3a19e4030802b1c5e174c7e78e5f1cc61c742cb804b0aa21dd41dd827b00c739246ec86d1119900ae00c861b0022018429e80010c3a19e407a802b0ba63ddc7bc8597009615441dd827b1ece3e74358876b1e121b447b588a31ec500ae00c861b00c200f429e861d1f9e1c549c186bf0d62231c1dd87f300da165c01581f910c63f82030c53d002238ac79689ff0ba63cec7a585511e99012e00c861d0c36165c1dd857300220004577804b1e62272c714404b8ae614f40258e2b1e5a3d344ff85511e75012e07d861d0c3638a40e787db0d8e0a0c21c81cb043a38bc01e80c0807f006400885f50be615a42b6803f0ba6186c30e881b000219ec33c8f311c522aec65d842700930f447cf403f80220064000853d0c3a397c7d28f771e960e0407a8fcf27a6073c3ed86c70872095200cc61b0c3a23c42c7835a8023000430e861b0cf2087c00c858f11e208bc01f80111e9609d47148b130a96) (ReplayFast.packedGroup 6 0x4d34219823a8073130c021813b010200e4a59951f05ee063419b8d4e81031a3c021837d098604ec2de80811a7653cc0f140818086130c09d81b104d6353a021c039008638cca5940438086020403b803906b9020650380811a1e026e332836f0e750206261808104de52ca03bc48b0009010e03b8005098600e450780dd140e010a03bc4c30072283ca5982eb09860cac0c6826f0101010e1c880168073102c0828113140e00e401480d88073044c0828a0707221a3c2058157098613a41268197065a206c2cb92031fc602e404087050e064f3435f80771fbe43ec075809b008600e490c841b213901de7f18ef500ee09bc84e92190e3e48fa089c10501ba130c09d8a072966029c77a87810726296432d41058986395207ec1270dd623e207dc5bf0982020200bc017034d033e92c92550942473200bc3bb0d16005c27c84c10cfa53e424780fb076a44044ac80cf0c9e04f4897833124b9033e345801709f219f44ac84c129f2123c09e80cf14260cc42c0928481f7123c01881510d16005ca7c813901fa03ea00bc48f077613bc00b811306d63c7c08280fa802f0eeca2d8031002d044e327848f0776044c0d38f1f027203b2089c4ef091e0eec0d38f1f020b4b5c0d740fd8c9e03b207dc13d01e2033a07ac1732a0103ce82a84a1212d03c61b9888681db324403840d58b7e0c4a067c0cf079e061a067c3172071005e78f81a68003000400b40cd800232d2061c0011c750306000854c817f00043d440b580021ab2058c00103fd028e0008a7e813f0004469409380021572048c001131902360008f8a8113000447440838002541a040c0012a0501f6000951280f300041b1407780023bea039c0010cfd01b6000860e80d7283455e8129154d018e3ad8b8a80bf00a4035805f098a281c2bd8063004e19043f5842b204a23fc1c582fe80c700040c0806b0b76370471d86050bf6180c30386231b6607f42a38d0e80c316cc47b405f8af639ac0e48b2e809712f400840298052060201dc00100123702014c029007618e440d804b0cba2012025c1cf20b500a6014850502cd00a6025857b0052281c261868f00be047c7ef82cf13060c249f684c709f1017e025857b00524ff43f58737140e00ec7d182d08053012c2bd868f0076141406e86270c761fac39b84551afa00dc66e8028809700ec282857b00960ae43138af52b19012e000857b0d1e00ec282804b00b216fc01b8e3b00224ff43f58737284a030c66440598af6254a025c57b0a0a254c3478037064a2b0201dc505165500460258b5500220164169401180be2de4000803b0022102c02c868d01ba2eb403086ad20a232546cc8db714ea18b415c93b10252051c08e911080c30184346807305b201b403140738816130c2df80ad05fa10c2036c00109860cdc9eb8d4f1de631e4637406393065274a0884e71a1d0186346830b140e353c16c83372822138a02fc05f16f200ec008800500b2125434682e3140e0b6202fc001002200ec3468a7f1ad212b402ccbad0cba00ec008805900be0bcc0028121091601840318d8b1aba16c462c8c8480c70184031891b0111018e030865d171235a42d88c5916510186539845714b5016601d80590916001402f4059800201645d6803b0022017c346812100c232145948c87143a31dc3168a3b028e118462084870d5a1e541258c6a80c300ec02f812100b22eb45ca862d0572185432e806113ce135426989f9028e54ac09484611b3e1e1c37387430d4a05840b194d505c2141c28080f1063208f2030c62d00c22e245398147031501865c395f700e1017e0258b5480b32eb4025803b1a0636dc0028121091629d46ea8d992bee3252025cb2700962eb4028c5af0619012e5d68ba50622197430c803b00220c3445585a50f3216c41028dbd0096281c5bc404b865a307c3218320809315f406e403f85720c4439c403b807606045d5403b9756141401d85b31756081c5d6403b974a2c345d58bad0022281c2de806b040a15ec01f879d007604ca01fcbab175a15ec9fe87e9254a18845978c6b08ae226c3428ac5165100ee000868f1b82318c66b402ba7fa1fa495286210d0a35146c0802586360c6412d401d965e15ec013868f18c5004601f8bad164e0c3401280110b5e16cc60e4011807600ac012801d091e1a2c00881c50c8616cc5f68c1f06422eb200ec01d0b66308a012c01d007600943458baa804b00ec0128037032500960088b55004a01242d78ba4809300ec015848f038a2c9c5d38b3f15260be45d6404586f2037201fc01116a900ee5d18a93002200ec6268b510256545467c403b95262c9c0ec803b0e6e3bfc30c83771b3500ee3ab833306222eb201bc00104bd00ae0388b95164e032c5c34011802200965d5801d964e2eb42bd86210cba18f42d381a08023001400e848f002203745d6865d004a00dc0158b870196147c53a4037800a004406e801d091e2eb4012865d1b1629a462c85a71b7100ae00080050022037400e848f175a009430c865d00562b5c52f82b9223a1cd439f87410e4e0d046a88cc7098216ec469402b803a2eb400880dd03aa1184002848f004a197409280a5019628447fd8a3c804b19745568a1d18ee321428f856103aa32542d98c6b014a2f5a00ec01d002212b200ecb2915d22e240d28db4802300142458121175a)))) (q (q (ReplayFast.packedGroup 6 0x4b4a938570824b0364026801d02c6027c04c8193022e0c0c30681a7002200cc1f684c729fa05a206cc09903261a44041812501b20c12092c04d003a058c04c8193022e032406cc26903610326184809f03260c1c30686010c16069c00883ed2812036473994eb053215c40b44099940e045c026801d013e026440b81248133027c026801d0a061854a69812729a61974232862b02ee203458087df130233da019c1930262069c008940928c6368c22180330a2e470c639404d8192013404f8a07013202dc2de818107de186432f8ee326664c043c2859d256617b411882cb040a0c14a18847c81b3170418240c9809a00b404f80990cce064c10d82bf098e1a440cd819f101606c405080e5047e05b41838305025a183430083710532069c1f680c902d253f408b404d8cce00e406c819304360afc840804d0886069c3068199032a0c0c7c2812d0676029c097404d843600e40c986ed210201342dc81b10c1a182c16482c7060a202c13281a711260bc206cc039194a00e4503809f02f2187c0b2821306d2053409982f501b20fbc184813f03da4c6a109ca07007205942de94dd0c6d05e6503803902ca05e40b48039140e027c2de8d3b29ba0d4c2c48213042a0da40db813307de087410f9294843b087469d4179807202dc30c809f140e0264063811700b30fbc0bc805929f9087e09f80d988ae036210ec58929ba144445682f502da4d0c13c4133824a04cc0758d05024d086e0c9821b00be004404a860906ca16f40968f851a5614e210dc1930365085e2308474830303ac0998181024d081e0af8105029e22aa101c199034d07fe03d847683eb07d48a541fda05a07848a241f58396450c99c80dd2289022e2ca81f503f2022c09141f9891e00120fac59501e101ae035807080e7085c61e8086802b0d1c03980ff04de00520f9d0b31a6241620f8c0dd198507be0eb87b883d3133c18883a483a712640e9865283cf04fc06c84c901b5079622b8b2883c70eec22e40dd878603720f0c3c101b9077e1e280dc83bb0f2c06e41d5878e03720e5c3c901b907261d180dc837b127423641b7893a1012008c4b3002106ce25a8010834f12dc00841a3897200420d0c3fd0021067e26c80108337136c008419988d200420cac46b0021064e25f8010832312ec008418b8cca00420c3c66503c5060e2d785ea8303185c60d41798a1218a432e8cf107de118c3e5915d29d505dea3880ea82eb160406e41739d3230fa0b8c3e51ac603720b6c2c9060d007600e8bbc811f0074047408b803a022a05ec01d017903de00e80f682d300745e14165803a2fea0b1c01d0465058600e8d4282bf007464f415d803a373a0a7c01d1211053600e8202828300748d1413f803a370a09cc01d1a3d04ce00e8d58824f00746b24125803a35d2091c01d1539047600e8bb4822f00745e54115803a2fc2089c01d1875041600e8d1681d700746c440db803a374a06cc01d1bf1033600e8b48818f00745c040c3803a2e7a05cc01d162d02de00e8b30815b00745af40a9803a2e42052ccf301c9027e00e8bc68133007406d40978b760e1c0f0405f8dc2004202cc4cb171100ae77a8e0d015100a6260809e803b00744388bc90b4e516200ec01d0af635045c7401da6a21fb4309801d16fe23da00ed3510fd6197400e906711fe566200ec01d140e4d443f586130051007600e82070b6621dc585402986ee2a6a00ec181003a00a40158b29161e2d045db82b9062a11bc3a58c65176500ae31c868f05b215ec58a82eb00b20ae40158c0d050e0ca202cc57b048a2cca015c0dd00be161410291be805300740c08be90c7200ac04b809900522cac02c80fb1c6204f417580f11d65026621586130b7a029406183290022081404c8b33150e2c8458d85b112f5026630982b905961cfc5bf866a812f025c015c01d030200e45948b41140e0ca45bd82050801007600e824d0056065c056402b803a0604015809796522a548338b888057199c07d832918a600aa00ec18117d2007405c80990052025c59540998cce3c541948c011cde081406380b7040e2c6454f80991d06387c5c940c796422e0c546865d139e2dd205cc613017100760c08613003a02e65878bb70c4e1974472401d97d2007405c8029012f2aec718809681731a3c8288058803b0074599402b96662264196824d0af600ac59740ad83020cb40568039118a2edc2bd802b176502b60c0832d153e215c2bd802b1535026e0668010810312c40084017800a037433e866f081600ec507801680f70dd406e40438072199c33686650ce20044021808108e601ec1a2834727ae3b5c20181af02e6003a03dc0430cde020413d8e33008619bc0408275288e19b4126832d196e2f8c033828103de0d149e1844f00f608ea040cdb301020aa40568e330136199405c801081030aa433280111b6602b4040809b0173003ca318e64810319c40d7817302ea3eda021c671017219b402181570ce219943338039032e0cb41a293d7268606c476b80ad04ca100c0408ad103de32dc5f18cd5198a4f0c9f48067290a545a040c0430ce219b49b883468087010c33881fa80870634021807f010219c405cc26b036102063328081018e100a040c6710cca199c05694e925ee08a2021c671049a06c419b934302d207bc1328cb727d2113c9e1814d065a) (q (ReplayFast.packedGroup 6 0xd1c1478309032e0024196949d28220ac455a80e701fe06c40d68193023e4b5c63093df09be01bc3f08c21038234a400180711a9a010421c803d148e1ac435b857908761c1c6bd829f22ea50ac8dc4001803a1a340218001002a06c2000c01d02421a34059858d000a19140218a390686008c0388073039a0002011c01d00ee064c652800502421a3405983dd07ae09341a1819727be06ac0118071003a01dc652800507ba0f8c2c6832d1a9a237427580f9053e10e45c48db10e120dec04b4061803a1a341a18347051e017c52140519e560d3201dc01d0d1a026a00cc219242647c42939258802f3bd45374009803a005c00c8c67164a00240908a1d00ee2ca448d8c7480330074004807703c9002600e800903f22ca400b8bce8013007400b80090722001400c864f001e12540458a1d16422c945918b3303fe027c3c5819102760182004c01d001204f40028495011628745928b23166600ec04f8147220e054c573809880330074004813d000a12540458019228600ee00b8c8e80330074004813d000a12540458017072214ec5969339164a07248a24009803a28740028495002e1a342618a0f00320cac2ac80d7257253e40e8803b069a33f4004403b888e3c7c7a792d71921006600e80050c8e193c24a803b00a200640778a1480a3007400284950986063c327800f141e287400b8a5525ae33d403f403b803a001424a84c3031e193c0078a0f143a005c1c8806a802f0074002868d00a2131406e80e5143a125450780170c9e003c0c7830b007601ae035807f80fe336200bc01d098a035c00b810281cb00740fc8b29095a037600e8051165e017c17980dd17b6140c5928bd308c21a3403b80a3179a2bbc63d865f0c660b0495b40dd803a01dc5948b2500a20bcc63d8b2f01ba0ddc4069471194d037600e80770d1a01440518b2f1b8e2c6a02fc01d0d1a010c048405181ca007407580dd00be2cac2dd8dbd00a20a6a02fc05f01ab035400e40eb803a03ac2568b2901ab07e426080d481d72c8c30b8b33165a2c9457f85b30cba11846a9897d01162ca2030c6171666018457f40dd81ba0396591801d0242287403b8b29164a2a1c0eb80fc81bb05d406e80451645035600e813d0b86035407540dd9646060c59940a9a05a077c8a2407f803a2c8c346804500f62cac1858b2080e70074002868d19220b6c1a3406b82ea2caa00cc0491659003e00e80050cce17ec0c594db05c601cc2458ca5001e04f400c8cd5157e2b0c03588811099006600e800f0bf6536c17186710cde04f400280730c060f7c7198533086239c400c938d268e4dfc22d819c803300740c5868d00fe0d1400c81b6801f00742fd94db05c619c40fd801d0ce201cc2fd94db05c6063c0c580050916329466a8ac901522b440ac8ac325ae003c0c58671292a06dc22083b1036101ce00e85fb29b60b8c333807301e6039406e40f3827a03aa039c01d0d1a01ca075c0f11585039600e86710bf6536c07582e3141e0392075c01d073a0b8c6578e1707da31c2072c945039632fa06ec1f11289036e06d80dd00a6072c07940dd80a6072c84d40db83e607740be40d9876e0d3206bca0f031902960529087014a014c9324009836a002446f40cf803a18d432986751c3614444ac83d10ada043c89c40c981c20322066c01d0c6a161c47a8de31b290326025801128ee1062061c22d0456037c55c40b9803a08dc37981b901ad02a605489a514f502a626880a8816f34cc79c89fa80f3007431a8079037a0302054c4cb14d5023e54b8b59175e2efc8de8b2a8067037c992401d816e02e4047801d019200cc0a0808b017202a455880c28193032408b801d011602e4054811d0312030a064c15f017203da04fceb504b9013632e861708c218ac352401d809a0074091404d816e02a405c812b04a604ac2f385e9299d007600e80b9016e033402682b9029e027c30c830d040e044a04fc619022a43bc04f404d829e02dc30c80b9009a0414063c62d187d013606680b7009a02e414e830d0f6203aa05ec12b042d02e62d3809e815b033c0ee8d28814f34a40ef9263239e128492f40a581ba077c84740a183fa450a04cc1910336004204bc75303c5025692381e12491017e2568b28809b013426285b1018d0136054819300be30a402686611001017e26280c6809b130c0f38192803b02b402685b3003a057405486170f5a045a028d337012d013600e80b880670074013402f80a22d4200ec0330072013400e8615005e017c182830304620adc04f81390a06167c3e587c51022198405e87c708ca036c90a8b5280bf281c01984c3035e047c184802f029a02f4330804d003a185404f850300be0adc35280b70e6a0b3202fc04d003a027c281802f029a02f40b08661060e08c405b859f18ba1f2c60780da805f00cc26181b1006600e401684c3014e028402f819f005e066c052402f8066130c01c802d014e017c05081d1005e080c45d405f80be00440cc812c805f00cc01c802d009a281c0b0801d033e368c1b881d1013e0504a04883d06ce039467280c9053218040758571005e0c72019ca07009a007404f80990326045c3168125061200cc0d3860d060e08c462e4033824a0c2404c819301b204c4376804d003a058c04f811707da0254a04946329d616e40b481a1088600cc02f85ff0c12) (ReplayFast.packedGroup 6 0x72089c0011891044600082de821b00046bc410b800220c2082c001127d040e60a801c81ff071c00e40fd8a6e007207dc001126d03e6000890e81ef000475540f5800220ea079c001104d03be000883281d736f400e402d800200b2073c001063d039600e80010ff903760008ba881b3000448e40d78002339206ad181003903464ac801c8197000421140bfa73a007205dce1b003902d6248801c8167122c00e40b1891e0072057c64b0039028e345801c813f18d400e409b80022d6204cc0011149025e0008b50811b00045a7408b8002311a044c0011511021e0008322810b0004628407f8002315a03dc0011a1501e60008b5c80ef161c00e40738b160072037c00116ad01ae0008b5a80cb163400e40638ca60072030c6550039017e0008b0280a3000459a404f80020b92021c0010b62169c6764005800a2a3a020c00116a500f6188803b80022c72017c0010d3e1a0a015c01d09861a2c27c8001064635e418f84c3107a05b412b4019800a2aaa00bc02b043100564d08931003a1914296808880132e4c5d08b33034a2e8454f8b3308c200245df85af061e01c4438801d177e16bca54958b008a2e0c248801506962cca00ac0010432073c10782af242100260008461153e002459980151706281c58c820f055e16cc1878071002e25f408f8242802f3e4497a8fa0802b21c400e8b330b620c3c038846129520da403d84911a1a14da004c009176e005c54f84c50029005e000801700122edc5998b6103b22e84991907e802f2e840048bb70992012c00ac45717050026438801d00122e0c00a8bbf002e301c5e282591725005e5c98015177e00245c1824916662f2428182b9174218cc0884015803a00540048b830d1607145e285b117262e84319846110e22f24284810b1665005600e800917062f242d5887117262e84245807b140900260048b32801f2b6400e40099726002400e8001166618643458b61002a2d2c14e8b19041e16cc0074015816a41445df400f80022d847938b4a80132a7c0958eff0e7a1e3c9948ba0800b2e140028b9300022d441938b88800b2e4c5918005003a00045a883110c3219743458b8b03862e34a3d832105f24a944f68b3b1aee00dc5ba4005805e000600e801700020014327800f001200ec346830b16ea00540a240098032005c00a8009151e01945c2403b802e00545c4803d003a0004171804101e2005c5c585af002a002434680a300be2cec01d8ae08083007400b8001171616bc1718071002a2e24004868d23fe2cec2f181ef151e028c01ec45716e9005600e801500ee005c1698b74802b007400280010c9e003c3468ee7003a0014000864f001e03ec00a403b80c6002200ac01d0002086403b808b002e0b8c004807116122e2c1068014805301c40658b96802f002400b802902520062014c5e90bce533c0044019803a00041718070802f007400082e30012005c0948070802f005c00e8001000a193c00785a502860024228804b16fd005e1298008802b05d400e8077000a000432791350ff603d46df40018002005c078801d0052005c000813d00320024038803d00ee0054001803b229601042a19145229a21ec0188151028e4412020ca9912222ec201dc01d002e00f403b80710052000409e8019000a0f8c1eb9145007645342e480e102a6088201ec029002e000409e80190012007c0fa902d007245140fe81c908bd00ee06f803302a6452423f9104802b006400a4039815e07748a1402980522e1200fccaf010e02148a180d1003e02ec1d99144805300645cd801700e20024086880d003a1a345d093c928f5005e00e812103f2005c011c4ad172d005e00e8121095a00740fc8009002e54545c44019803a28e4256801d003228e4000800900462a7c5c980451c59008e00e8017003216bc32e802303f22e5c5588b888047007432e8017003216bca6f85730a7628e40008009027a01c401180451aae450c2958a85152a03541c84023803a01c4000813d002e1a3473385e32209006600e853b0002002454b8bbf171619740958019175e07e45cc8071156219242d2896700522d0a00cc01d0012000429d8a97171604ac5df865d09d2059c5cc8aef1561005e04580011a46002200ac20b0459004626384cb03260042000c01d002a1a341a38061056a52cc030800105a9005600e8001000a006401c8495003a005c00c868d068e010c1a1802304c200540d5817b039a3454183889080470074000806100321a341a381ad026a008c020826300765834671403b803a1a341a3801904c600ec00b800100860d0c1478005069a02cc01e864500f218340584041a98a0062011c019298a007400c80050d1a0d0c00b81ad026a008c0ab800100c200e41a38043032e098c14a82410082191404680bf069901061268ca102ce0e443d381750935005e00e80190002001400b804e803300743468343068e0a3c9988019003a0004030804107221a341a3941106864d84002834d092a4b9c96b8fde80330074000806100820e44346834728220d0c0fc82270f4e0062020c01d0d1a0d0c1a3806100024d84020805119fa06b2028c01d03f2009c00e868d05b1010600e853b003a1a341a394110002036201ec34d00a24eb40564023803a006c3468343026e32f40bd4001803a000409094c9147201dc030868d0686))) (q (ReplayFast.packedGroup 6 0x203474987b7165634bc4d38045001e2c82002c013000204843008009000a0c2418180dc80230c4404d400b862201aa002c00b0026000405880a3000a00dc00f40058026000400584c1000a1864090861f0162028c0048aef156d002e30c80130002048404f807e800b00040518013016202fc00980b11b0500060048001000a002c30c82b900223a4c50380170622010c04b84ff0cba4ccc0268040802f18643168b7f187d00460058005049a00245dd830d00f218b415c861911ee1d146d5865d061a1ecc40680171ada0094342400b91fe002c0088c7b018e0022005c0110002002432e802f0622021480e8b2f00160c74045401196520014004862d0002047474988ff077e182480780111ad90016004862d0002001401388ff010e00bc7e88c3e800b2c5430c800100120c34013805f00f253640284001800a002454a8b89165204ac32e8eff06721cd42d285af0b4e4a9400080eb00f63b746f84005800a0064004801b0046002418685a71535008e00480190112006e09580692a2a010200cc0190012004c00d82a1013a2cbc1bb84ad08ae1f0440680b515fe51c40118b2b124231a2011c50315ba1b3c1b4823102e239a41ce81231fe62e6a00fc08724e9006e00c8009165e005e32e80e8800702bc0014015854a2bfa009c04f0005001e33b81ae8007007c0038003007202d4058816b002600a405482d5095a2ca45c480231f19004e0098003007202d400f8007019a005c00a856b28ee05541cb8208802b001c0018039013e005c03186770cda004c05a80cd003e014c3e9815501c2005200bc003000e00e405a801f00661f4c0aa80e1002e006c70792e706c202b40d14017800600e405880b5000e00cc0aa87d30026033463d8017072203240048661095a2a940374033803e06340018039002602d406680070232046c1cb80c10037000c05a834c8027001c00982990195004e0018039016a007c0038033013e004c2a78557031a006ca8780df01720d3200dc07d00da037c3bf40138066027c0018007007202d400f80630cee004c3e9815501c2029400ace0f201a036c0d94013800e000c01c8033013e018c33680b5003e006c0188119023657f4049806d0a220e5c00a808f002500ce0618006803f001c0b78002802f000c003816f0096007c0038003006602c4a018e8702a605440708031072e4b9c19a80a1002e004a029ce0f0062046408d83971e3e068c06080da8097000c0598033803e2c542d78166803f001c001801f016a0194743815302a2037c0708d61019e1724025401f800e000c0b785a5003e034400180cd00aa043c0718060803f001c00f8029876a0edc01880e102a9007e58a8029000600e40588007003e05540698f85069a0e1c16a401f800e000c01c816b0162052c003811901ae0b54029804b088a00cc053801e80a7139400480d7010e045c841924d239647bc8a080ef00e9012e043812c8073001c7438151280635840388117016d00a6003802902a200e40014029800600a401cc0b10b4e12b45d94029800e3a1c0038119024e0c0c1df812c803f012c0ca8080800f001c00180531652007c05a8028803f014c01c801f000e0172030d00d01a90176594806f11920b5402e8baf0b5e0c345db405d8a2201dc09385bb140e346402a80cd0402313c112803480a7014c2564055824e08dc066405380aa000c05a8071001207a40294055812e01542568003016a01c202ac03b008257dc0044039800600e405a805500ba010404b803b2a5a01c202ec0070072015402e8003016a01c40ed84ed0f564a9477e8008805300a45c44055800e00e402a805d80062e2459480b5005101560018039016a00242678053808201c45c281a9164900e600382d5000e007c256802396522ec4024800900de0d5c190879904722c3a00fc0070006007c0038023000a001c23084ad16520ba454a401f816a04f407880f5223d001e00180b100e2000c0588007027a00e4882801f028e0104015c3110011007e01c80030162007c05980a303a6001c09e91410056039ca944039800602c400380f08057001c110401f800602c400380f1000602c4003813d0166007c00180b1000e04f40159141016604341db80a88057000c00380b1027a02cc00b81f5003e40b401c80030162001c00b813d0166007c0544017909a0c44082812902fe025a00ad25b24a6075484240078986000c05880b3141e001a009c0952105001e00180b1031a02cc03880170026001c1498003016202cc0518185005605b40e9855713420d32003c017000602c4038818d0166001c009c1172106056c02981dd249e00549234007802e000c05880b300564b5c429801b00ba0154003834d076a112400980cd0f4e4972015c003016203b200bc003016200aa003c003016202cc96b89a125ce0d32001d26f17a202ec039855124c2000c07b8101025d000e5e880bb0aa249842a98003013e018433a80730ae6045429e9237025e3ed47d88ef5002e43dc0039216806700cc9de412f83be422a03fc00916fe05ca017c02f188601fa096c11724a1006630b8619003103be07784cb172d03be26484d1176d023e077804501f10006000808e82530004151401d865e0072093c1b9003904960008434824711e400e412186fe007204ec0010139047620f801c822f00045f541158cae) (q (ReplayFast.packedGroup 5 0x203469c833e800334e400280010006002432e8007012e0ae4316800d01e6017c03285b3105a022461f80dd20a2002a006c0090c5a0ae404b865d000a0814000800d013616bc4168c3f012e000c2b9830901ba199c03c801106f60c141188be0801b0ae404b865d0006019403b85bd00d6003418480dd030e020c03c85a7105a0224008801d00b2064a006c62d012e1a1440687371dfe0224503800b85a60232003c013000a00040048d390622001c19983890ea9001e18882b90cba055c2b988ab061a16bc003800b155e06fc188862d0d0a37ac406880f04fa3f3c39b874509a61c6488880c51831002e18883ad28f6019c0f5880d101e1cdc3a287c32222306402381070422091c385810915bd001e2d783110572555434482dd1ae22034407806703d606ec39b87c32222011c0838211048e1c2c36e9383029204247d44005801200143cc8009000a0c4432e80010ae62c8c0038b2b1b0e003a003cd3900120014188800100ee2cb4a3d833f1019001601d80970012197415c8005002a20b2002c0970c2e002431680050cce03740058078800b002432e8005049a022404c80970002000c2b98011000e026c1bd800d00d601cc16940078002000c0488065000e0b5200ac5a700f1004604480910119003e9708b2d00e60112003c00100ee019450380ff077e113c1fb40058c32017c142949a800300540088005001200041028013002e00640038c05001d001e00980090002081400280110032005400b85bd191a08540888a07000e00c428988b505a9006632e95a70b4e01e4092803e802f001430c80090002081432e8b152735005600480dd00020814002949b00121cd49528bfc802300240028011002a130430c8001040a1974188949b00864b7200ac0110982001400b80088023004400981210c02028c00280090002081400a808304ce0c1a00ac1210c3e02c400a80a329361cd49528c9d2635005609085fd0cba03640858103293603ec39e873f139e1e3c05580bd0b4a476407c401180260004102800529361cfc05181210bf60864773861900121974600866a800b34e4004862d000a002c597400f83ee001c02d80570359001e0168035026a0ab2000c00f0012001c0008d390c5a37ac2e78c3e801f044c004800700f218b4005c5a7187d001e00080210012004c1848007001e004406e800b009202d407e838d070a2154181400f801200ac00380110026027c090955d0cea01bc07284ac800f00ac00080050012004c04b865d02ea15d42d780b500d60ae4091882d01120ce408f8006800b00f40044001800a004c00081210bfa027c0048b2300762cb41908edd002a) (ReplayFast.packedGroup 0 0x24000803b242a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36371 : (runProg 6 (evenMask 217) (s36371,get4 s36371 0) p36371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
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
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h40 h44 h46 h55 h56 h64 h77 h80 h84 h90 h91 h94 h106 h107 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u104 := (R u40 Z2030 40)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s36371 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3876,(R Z6672 u55 55),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R Z4716 u117 117),(R (R Z7464 u44 44) u80 80),(R u65 Z856 65)⟩,⟨(R Z1920 u117 117),(R Z5264 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2957 121),(R (R Z5859 u117 117) u127 127),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z189,Z4094,Z6833,Z189⟩,⟨(R u7 Z1135 7),(R (R Z4900 u117 117) u127 127),Z7815,(R u7 Z1135 7)⟩,⟨Z2208,(R (R Z5380 u90 90) u106 106),Z2208,Z2208⟩,⟨Z3230,Z6068,Z3230,Z3230⟩⟩,⟨⟨(R u71 Z366 71),(R Z4263 u90 90),(R Z7038 u80 80),(R u71 Z366 71)⟩,⟨(R Z1495 u94 94),(R (R Z5059 u20 20) u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u57 Z2509 57),Z5625,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3469,(R Z6286 u77 77),Z3469,Z3469⟩⟩,⟨⟨Z596,Z4507,Z7208,Z596⟩,⟨Z1735,(R (R Z5146 u20 20) u84 84),Z1735,Z1735⟩,⟨(R u56 Z2678 56),Z5745,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3690,Z6460,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3975,Z6723,(R u65 Z24 65)⟩,⟨(R u27 Z935 27),(R (R Z4755 u20 20) u84 84),(R Z7589 u28 28),(R u27 Z935 27)⟩,⟨Z1960,(R Z5288 u117 117),Z1960,Z1960⟩,⟨(R u57 Z3019 57),Z5963,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z287,(R (R Z4135 u20 20) u84 84),(R Z6865 u44 44),Z287⟩,⟨Z1182,(R Z4921 u90 90),Z1182,Z1182⟩,⟨Z2310,(R Z5401 u90 90),Z2310,Z2310⟩,⟨Z3325,(R Z6112 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z446,(R Z4294 u90 90),(R Z7073 u80 80),Z446⟩,⟨(R Z1600 u91 91),(R (R (R Z5077 u20 20) u84 84) u90 90),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2566,(R Z5662 u127 127),Z2566,Z2566⟩,⟨Z3519,(R Z6328 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4556 u106 106) u107 107),(R Z7261 u44 44),(R Z674 u46 46)⟩,⟨Z1770,(R (R (R (R Z5164 u20 20) u84 84) u107 107) u127 127),Z1770,Z1770⟩,⟨(R Z2743 u55 55),(R (R Z5770 u106 106) u117 117),(R Z2743 u55 55),(R Z2743 u55 55)⟩,⟨Z3738,(R Z6519 u44 44),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4012 u106 106),Z6751,(R u1 Z40 1)⟩,⟨Z1054,(R Z4785 u90 90),(R Z7714 u44 44),Z1054⟩,⟨(R u71 Z2016 71),(R Z5332 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z5996,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4154 u20 20) u84 84) u107 107),Z6890,(R u7 Z314 7)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z4973,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u126 Z2388 126),(R Z5531 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3375,(R Z6166 u55 55),Z3375,Z3375⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4391,(R Z7128 u28 28),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1654 u94 94),(R (R Z5108 u20 20) u84 84),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2617,Z5693,Z2617,Z2617⟩,⟨Z3572,Z6380,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z716 7),(R Z4595 u107 107),(R (R Z7322 u28 28) u77 77),(R u7 Z716 7)⟩,⟨Z1822,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1822,Z1822⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z5798 u107 107) u117 117),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3786,Z6572,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z88,(R Z4059 u90 90),(R (R Z6783 u28 28) u80 80),Z88⟩,⟨Z1105,(R Z4862 u106 106),(R (R Z7750 u28 28) u44 44),Z1105⟩,⟨(R u57 Z2086 57),(R (R Z5359 u90 90) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6024,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4187 u20 20) u84 84) u127 127),(R Z6924 u77 77),(R u71 Z331 71)⟩,⟨(R (R u27 Z1365 27) u28 28),(R Z5022 u107 107),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z5586 u127 127),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3425,(R Z6220 u44 44),Z3425,Z3425⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4443,(R Z7159 u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z1700 65),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2657,(R Z5719 u107 107),Z2657,Z2657⟩,⟨Z3620,Z6416,Z3620,Z3620⟩⟩,⟨⟨Z781,Z4650,(R Z7409 u80 80),Z781⟩,⟨Z1860,(R (R Z5207 u90 90) u127 127),Z1860,Z1860⟩,⟨(R u57 Z2940 57),(R Z5827 u127 127),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3837,Z6622,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R (R Z6700 u44 44) u55 55),(R u1 Z12 1)⟩,⟨Z873,(R (R Z4733 u20 20) u84 84),(R (R Z7475 u44 44) u80 80),Z873⟩,⟨Z1924,(R Z5272 u106 106),Z1924,Z1924⟩,⟨(R u121 Z2961 121),Z5899,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4107 u117 117),(R Z6842 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z4908 u20 20) u84 84),(R Z7827 u44 44),(R u7 Z1146 7)⟩,⟨(R Z2213 u44 44),(R (R Z5384 u90 90) u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R Z3235 u55 55) u64 64),Z6080,(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4272 u90 90),Z7046,(R u1 Z392 1)⟩,⟨Z1553,(R (R (R Z5063 u20 20) u84 84) u106 106),Z1553,Z1553⟩,⟨(R u57 Z2518 57),Z5633,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3475,(R Z6296 u80 80),Z3475,Z3475⟩⟩,⟨⟨Z609,(R Z4516 u106 106),Z7220,Z609⟩,⟨Z1750,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1750,Z1750⟩,⟨Z2695,(R Z5752 u127 127),Z2695,Z2695⟩,⟨Z3708,Z6486,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3983,Z6735,(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R (R (R Z4759 u20 20) u84 84) u107 107),(R Z7594 u28 28),(R Z966 u84 84)⟩,⟨(R Z1972 u104 104),(R Z5294 u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z3029 57),(R Z5972 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z291,(R (R Z4139 u20 20) u84 84),Z6871,Z291⟩,⟨Z1210,(R Z4939 u90 90),Z1210,Z1210⟩,⟨(R Z2320 u46 46),(R (R Z5411 u90 90) u127 127),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3333,Z6120,Z3333,Z3333⟩⟩,⟨⟨Z456,(R Z4308 u90 90),(R Z7080 u80 80),Z456⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R (R Z5081 u20 20) u84 84) u90 90),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2585,(R Z5670 u106 106),Z2585,Z2585⟩,⟨Z3531,(R Z6342 u80 80),Z3531,Z3531⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4567 u106 106),(R Z7274 u44 44),(R (R Z678 u30 30) u46 46)⟩,⟨Z1788,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1788,Z1788⟩,⟨(R u62 Z2777 62),(R (R Z5778 u106 106) u127 127),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3756,(R Z6532 u55 55),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4019,Z6757,(R u1 Z44 1)⟩,⟨(R Z1074 u117 117),(R (R Z4798 u90 90) u127 127),(R Z7734 u28 28),(R Z1074 u117 117)⟩,⟨(R u71 Z2022 71),(R (R Z5342 u90 90) u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3114,Z6002,Z3114,Z3114⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4164 u20 20) u84 84),Z6894,(R u71 Z318 71)⟩,⟨(R u121 Z1280 121),Z4983,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2402,(R Z5545 u106 106),Z2402,Z2402⟩,⟨Z3384,Z6178,Z3384,Z3384⟩⟩,⟨⟨Z515,Z4399,(R Z7134 u28 28),Z515⟩,⟨Z1659,(R (R Z5113 u20 20) u84 84),Z1659,Z1659⟩,⟨(R Z2634 u55 55),(R Z5703 u117 117),(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3591,Z6392,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z723 7),(R Z4614 u107 107),(R Z7346 u77 77),(R u7 Z723 7)⟩,⟨(R u40 Z1830 40),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z5805 u107 107),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3803,(R Z6586 u44 44),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4071,(R (R Z6789 u44 44) u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1112,(R Z4868 u107 107),(R Z7757 u28 28),Z1112⟩,⟨(R u121 Z2126 121),(R (R Z5364 u90 90) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3181 62),Z6030,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4216 u106 106),(R Z6929 u77 77),(R u7 Z335 7)⟩,⟨(R (R Z1443 u90 90) u91 91),Z5029,(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2454,Z5601,Z2454,Z2454⟩,⟨Z3437,(R (R Z6236 u77 77) u80 80),Z3437,Z3437⟩⟩,⟨⟨Z575,(R Z4467 u127 127),(R (R Z7173 u77 77) u80 80),Z575⟩,⟨Z1712,(R (R Z5131 u20 20) u84 84),Z1712,Z1712⟩,⟨Z2661,Z5725,Z2661,Z2661⟩,⟨Z3641,Z6424,Z3641,Z3641⟩⟩,⟨⟨Z811,(R Z4659 u117 117),(R Z7427 u80 80),Z811⟩,⟨(R Z1867 u104 104),(R Z5234 u127 127),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u57 Z2944 57),(R Z5837 u127 127),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3858,Z6632,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3884,(R Z6710 u55 55),(R u1 Z16 1)⟩,⟨(R Z887 u20 20),Z4743,(R Z7518 u44 44),(R Z887 u20 20)⟩,⟨(R u40 Z1936 40),(R Z5277 u107 107),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2965,(R Z5939 u44 44),Z2965,Z2965⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4121 u20 20) u84 84),(R (R Z6847 u28 28) u55 55),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z4912 u20 20) u84 84) u107 107),(R Z7832 u55 55),(R u71 Z1165 71)⟩,⟨Z2288,(R (R (R Z5389 u90 90) u107 107) u127 127),Z2288,Z2288⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6098 u55 55),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4278 u90 90) u107 107),(R Z7055 u77 77),(R u1 Z405 1)⟩,⟨(R u27 Z1560 27),(R (R Z5067 u20 20) u84 84),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2535 121),(R Z5642 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3495,(R Z6308 u80 80),Z3495,Z3495⟩⟩,⟨⟨Z621,Z4524,(R Z7244 u44 44),Z621⟩,⟨(R Z1759 u106 106),(R (R (R Z5155 u20 20) u84 84) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R (R Z5757 u106 106) u107 107) u117 117),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3715,(R Z6495 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3996,Z6740,(R u65 Z32 65)⟩,⟨Z1023,(R (R Z4763 u20 20) u84 84),(R Z7659 u55 55),Z1023⟩,⟨(R Z1976 u104 104),Z5301,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 (R u27 Z3033 27) 57),Z5980,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨Z295,(R (R Z4144 u20 20) u84 84),(R (R Z6880 u44 44) u55 55),Z295⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4946 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2342,Z5509,Z2342,Z2342⟩,⟨Z3351,(R Z6130 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z462,Z4372,Z7089,Z462⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5086 u20 20) u84 84) u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2602,(R (R Z5679 u107 107) u127 127),Z2602,Z2602⟩,⟨Z3547,Z6358,Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z702 u77 77) u80 80) u94 94),(R (R Z4576 u106 106) u117 117),(R Z7288 u44 44),(R (R (R Z702 u77 77) u80 80) u94 94)⟩,⟨(R Z1813 u107 107),(R (R Z5173 u20 20) u84 84),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R (R Z5785 u106 106) u117 117) u127 127),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3762,(R (R Z6553 u28 28) u44 44),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4024,(R Z6766 u77 77),(R u65 Z64 65)⟩,⟨Z1079,(R Z4828 u106 106),(R (R Z7740 u28 28) u55 55),Z1079⟩,⟨(R u56 (R u40 Z2038 40) 56),(R Z5346 u90 90),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨Z3118,Z6006,Z3118,Z3118⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4171 u20 20) u84 84),Z6899,(R u71 Z322 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5004,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2413,(R Z5552 u107 107),Z2413,Z2413⟩,⟨Z3390,Z6190,Z3390,Z3390⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z4427,Z7145,(R (R Z543 u91 91) u107 107)⟩,⟨(R u1 Z1669 1),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2645,(R Z5709 u106 106),Z2645,Z2645⟩,⟨Z3596,Z6402,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z751 71),Z4623,(R (R Z7359 u28 28) u77 77),(R u71 Z751 71)⟩,⟨Z1846,(R Z5197 u90 90),Z1846,Z1846⟩,⟨(R u56 (R u40 Z2894 40) 56),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩,⟨Z3809,Z6593,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4082 u106 106),Z6804,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1121,(R (R Z4875 u107 107) u127 127),(R Z7766 u28 28),Z1121⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z5369 u90 90) u117 117),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 Z3198 126),(R Z6040 u77 77),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4232,(R Z6939 u80 80),(R u7 Z339 7)⟩,⟨Z1447,(R Z5041 u127 127),Z1447,Z1447⟩,⟨Z2486,(R Z5610 u106 106),Z2486,Z2486⟩,⟨Z3445,(R Z6248 u77 77),Z3445,Z3445⟩⟩,⟨⟨Z582,Z4483,(R (R Z7184 u44 44) u77 77),Z582⟩,⟨Z1718,(R (R Z5136 u20 20) u84 84),Z1718,Z1718⟩,⟨Z2665,(R Z5731 u127 127),Z2665,Z2665⟩,⟨Z3647,(R Z6436 u44 44),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z827 1),Z4667,(R (R Z7445 u28 28) u80 80),(R u1 Z827 1)⟩,⟨Z1885,Z5245,Z1885,Z1885⟩,⟨(R u57 Z2948 57),(R Z5843 u117 117),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3862,Z6646,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3903 u20 20) u84 84),(R Z6715 u77 77),(R u65 Z20 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4750 u127 127),Z7544,(R (R Z912 u84 84) u90 90)⟩,⟨Z1955,(R (R Z5284 u107 107) u127 127),Z1955,Z1955⟩,⟨(R u62 (R u57 Z2972 57) 62),Z5958,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z267,(R (R (R Z4125 u20 20) u84 84) u90 90),(R Z6859 u44 44),Z267⟩,⟨(R u71 Z1172 71),(R (R Z4916 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2292 u106 106) u107 107),(R (R Z5393 u90 90) u117 117),(R (R Z2292 u106 106) u107 107),(R (R Z2292 u106 106) u107 107)⟩,⟨Z3320,(R Z6107 u77 77),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z427 65),(R Z4284 u90 90),(R (R Z7064 u44 44) u77 77),(R u65 Z427 65)⟩,⟨(R u27 Z1571 27),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2548 121),Z5655,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3503,(R Z6321 u80 80),Z3503,Z3503⟩⟩,⟨⟨Z653,(R Z4539 u117 117),(R (R Z7253 u28 28) u44 44),Z653⟩,⟨(R Z1763 u106 106),(R (R (R Z5159 u20 20) u84 84) u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2729,(R Z5762 u106 106),Z2729,Z2729⟩,⟨Z3722,Z6508,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4007,Z6746,(R u1 Z36 1)⟩,⟨Z1044,(R Z4768 u90 90),(R Z7695 u28 28),Z1044⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R Z5309 u117 117) u127 127),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z3071,(R Z5990 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4148 u20 20) u84 84),(R Z6886 u80 80),(R u7 Z304 7)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z4966,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2347 u77 77),Z5514,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3357,(R Z6154 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R Z487 u90 90),(R Z4383 u106 106),Z7100,(R Z487 u90 90)⟩,⟨Z1639,(R (R Z5104 u20 20) u84 84),Z1639,Z1639⟩,⟨Z2611,(R Z5686 u127 127),Z2611,Z2611⟩,⟨Z3566,Z6372,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z707 7),(R Z4590 u107 107),(R (R (R Z7297 u28 28) u77 77) u80 80),(R u7 Z707 7)⟩,⟨(R Z1817 u107 107),(R (R Z5178 u20 20) u84 84),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2792 62),(R (R Z5792 u107 107) u117 117),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3778,(R Z6558 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4051 u20 20) u84 84),(R Z6777 u77 77),(R u65 Z68 65)⟩,⟨(R Z1100 u30 30),(R Z4849 u106 106),(R Z7745 u28 28),(R Z1100 u30 30)⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z5352 u90 90),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3123,(R Z6016 u44 44),Z3123,Z3123⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4182 u20 20) u84 84),(R Z6919 u77 77),(R u71 Z327 71)⟩,⟨(R u27 Z1360 27),(R Z5015 u106 106),(R u27 Z1360 27),(R u27 Z1360 27)⟩,⟨Z2429,(R Z5565 u127 127),Z2429,Z2429⟩,⟨Z3417,Z6206,Z3417,Z3417⟩⟩,⟨⟨Z547,(R Z4434 u107 107),Z7152,Z547⟩,⟨(R u65 Z1692 65),(R (R Z5121 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2651,(R Z5715 u106 106),Z2651,Z2651⟩,⟨Z3616,(R Z6409 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z774,(R Z4636 u117 117),(R Z7377 u77 77),Z774⟩,⟨Z1853,(R Z5201 u90 90),Z1853,Z1853⟩,⟨(R u57 Z2935 57),Z5821,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3829,Z6604,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4087 u107 107),(R Z6814 u44 44),(R Z164 u20 20)⟩,⟨(R Z1127 u94 94),Z4884,(R Z7799 u44 44),(R Z1127 u94 94)⟩,⟨Z2200,(R (R Z5375 u90 90) u106 106),Z2200,Z2200⟩,⟨(R u126 Z3204 126),Z6052,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4248,(R Z6999 u28 28),(R u40 (R u7 Z343 7) 40)⟩,⟨(R Z1470 u30 30),(R Z5050 u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z5617 u107 107),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3454,(R Z6266 u77 77),Z3454,Z3454⟩⟩,⟨⟨Z592,Z4491,(R (R Z7198 u44 44) u80 80),Z592⟩,⟨Z1726,(R (R Z5140 u20 20) u84 84),Z1726,Z1726⟩,⟨Z2669,(R Z5739 u117 117),Z2669,Z2669⟩,⟨Z3663,(R Z6446 u55 55),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z849 65),(R Z4689 u127 127),(R (R Z7451 u28 28) u80 80),(R u65 Z849 65)⟩,⟨Z1899,Z5256,Z1899,Z1899⟩,⟨(R u121 Z2953 121),(R Z5852 u127 127),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3868,Z6662,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3877,(R Z6690 u44 44),(R u1 Z5 1)⟩,⟨Z859,(R (R Z4719 u117 117) u127 127),(R Z7466 u80 80),Z859⟩,⟨(R Z1921 u117 117),Z5266,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2958 121),(R Z5862 u127 127),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z190 u84 84),Z4095,(R Z6839 u28 28),(R Z190 u84 84)⟩,⟨(R u7 Z1137 7),(R Z4903 u127 127),(R Z7816 u55 55),(R u7 Z1137 7)⟩,⟨Z2209,(R (R (R Z5381 u90 90) u106 106) u127 127),Z2209,Z2209⟩,⟨(R (R Z3232 u55 55) u64 64),Z6072,(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4264 u90 90),Z7041,(R (R Z386 u80 80) u104 104)⟩,⟨(R (R Z1496 u77 77) u94 94),(R (R Z5060 u20 20) u84 84),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨(R u57 Z2512 57),Z5626,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3470,(R Z6288 u77 77),Z3470,Z3470⟩⟩,⟨⟨(R Z597 u80 80),(R Z4510 u127 127),(R Z7211 u44 44),(R Z597 u80 80)⟩,⟨Z1736,(R (R (R Z5147 u20 20) u84 84) u127 127),Z1736,Z1736⟩,⟨Z2680,(R Z5746 u127 127),Z2680,Z2680⟩,⟨Z3691,Z6468,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3976,Z6724,(R u65 Z25 65)⟩,⟨(R Z940 u20 20),(R (R Z4756 u20 20) u84 84),(R Z7590 u28 28),(R Z940 u20 20)⟩,⟨Z1968,Z5290,Z1968,Z1968⟩,⟨(R u57 Z3020 57),Z5964,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z288,(R (R Z4136 u20 20) u84 84),Z6866,Z288⟩,⟨(R u56 Z1191 56),(R Z4927 u106 106),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2316 u46 46),(R (R Z5402 u90 90) u127 127),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3326,Z6114,Z3326,Z3326⟩⟩,⟨⟨Z450,(R (R Z4298 u90 90) u117 117),(R Z7075 u80 80),Z450⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2576,(R Z5666 u106 106),Z2576,Z2576⟩,⟨Z3524,(R (R Z6334 u44 44) u80 80),Z3524,Z3524⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4559 u106 106),Z7265,(R (R Z675 u30 30) u46 46)⟩,⟨Z1773,(R (R Z5165 u20 20) u84 84),Z1773,Z1773⟩,⟨Z2744,(R Z5772 u106 106),Z2744,Z2744⟩,⟨Z3739,Z6524,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4014 u107 107),Z6753,(R u1 Z41 1)⟩,⟨Z1060,(R Z4793 u90 90),(R (R Z7729 u44 44) u55 55),Z1060⟩,⟨(R u71 Z2018 71),(R (R Z5339 u90 90) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3102,Z5998,Z3102,Z3102⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4160 u20 20) u84 84),(R Z6891 u28 28),(R u7 Z315 7)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z4975 u117 117),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u126 Z2390 126),Z5534,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3376,(R Z6168 u55 55),Z3376,Z3376⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4392,(R Z7129 u28 28),(R (R Z492 u90 90) u106 106)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5109 u20 20) u84 84),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2623,Z5696,Z2623,Z2623⟩,⟨Z3574,(R Z6386 u44 44),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z719 7),(R Z4596 u107 107),(R Z7325 u77 77),(R u7 Z719 7)⟩,⟨(R u40 Z1824 40),(R (R Z5185 u20 20) u84 84),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z5800 u107 107),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3787,Z6574,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4060 u90 90),(R Z6785 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1106,(R Z4863 u106 106),(R Z7751 u28 28),Z1106⟩,⟨(R u57 Z2089 57),(R Z5361 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6026 u55 55),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4188 u20 20) u84 84) u127 127),(R Z6925 u77 77),(R u71 Z332 71)⟩,⟨Z1439,(R Z5023 u107 107),Z1439,Z1439⟩,⟨(R Z2451 u127 127),Z5587,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3427,Z6224,Z3427,Z3427⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4447,(R Z7167 u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u65 Z1701 65),(R (R Z5127 u20 20) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,(R (R Z5721 u107 107) u117 117),Z2658,Z2658⟩,⟨Z3632,Z6418,Z3632,Z3632⟩⟩,⟨⟨Z782,Z4651,(R (R Z7413 u28 28) u80 80),Z782⟩,⟨Z1864,Z5222,Z1864,Z1864⟩,⟨(R u57 Z2941 57),(R Z5828 u117 117),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3839,Z6624,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,Z6702,(R u1 Z13 1)⟩,⟨Z881,Z4734,(R (R Z7483 u44 44) u80 80),Z881⟩,⟨(R u40 Z1925 40),(R (R Z5273 u106 106) u117 117),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z2962 121),Z5911,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4114,(R (R Z6844 u28 28) u44 44),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z4909 u20 20) u84 84),(R Z7828 u44 44),(R u71 Z1158 71)⟩,⟨Z2285,(R (R Z5385 u90 90) u107 107),Z2285,Z2285⟩,⟨(R u126 Z3302 126),(R Z6086 u44 44),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4274 u90 90) u106 106),(R Z7049 u44 44),(R u1 Z396 1)⟩,⟨(R u27 Z1554 27),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2521 57),(R Z5634 u117 117),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3488,(R Z6300 u80 80),Z3488,Z3488⟩⟩,⟨⟨Z615,(R Z4519 u107 107),(R Z7223 u44 44),Z615⟩,⟨Z1751,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1751,Z1751⟩,⟨Z2700,(R (R Z5753 u106 106) u107 107),Z2700,Z2700⟩,⟨Z3710,Z6488,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3986 u90 90),Z6737,(R u65 Z29 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z4760 u20 20) u84 84),(R Z7595 u28 28),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1973 u104 104),Z5296,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z3030 57),Z5974,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z292,(R (R Z4140 u20 20) u84 84),Z6872,Z292⟩,⟨Z1222,(R (R Z4942 u90 90) u106 106),Z1222,Z1222⟩,⟨Z2321,(R (R Z5413 u90 90) u117 117),Z2321,Z2321⟩,⟨Z3335,Z6124,Z3335,Z3335⟩⟩,⟨⟨Z459,(R (R Z4311 u90 90) u127 127),(R (R Z7081 u55 55) u80 80),Z459⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R (R Z5082 u20 20) u84 84) u90 90),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2586,(R Z5672 u107 107),Z2586,Z2586⟩,⟨Z3534,(R (R Z6348 u55 55) u80 80),Z3534,Z3534⟩⟩,⟨⟨Z696,(R Z4570 u106 106),Z7276,Z696⟩,⟨Z1790,(R (R Z5170 u20 20) u84 84),Z1790,Z1790⟩,⟨(R u62 Z2780 62),(R (R Z5779 u106 106) u117 117),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3758,(R Z6534 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4020,(R Z6760 u44 44),(R u1 Z45 1)⟩,⟨(R Z1075 u117 117),(R Z4816 u106 106),(R (R Z7737 u28 28) u44 44),(R Z1075 u117 117)⟩,⟨(R u71 Z2023 71),(R (R Z5343 u90 90) u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3115,Z6003,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4166 u20 20) u84 84),Z6895,(R u71 Z319 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4990 u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2404,(R Z5546 u106 106),Z2404,Z2404⟩,⟨Z3385,Z6180,Z3385,Z3385⟩⟩,⟨⟨Z520,(R Z4407 u117 117),(R Z7135 u28 28),Z520⟩,⟨(R u1 Z1663 1),(R (R (R Z5114 u20 20) u84 84) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2635 u55 55),(R (R Z5704 u117 117) u127 127),(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3593,Z6394,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4618 u107 107) u127 127),(R (R Z7353 u28 28) u77 77),(R u7 Z725 7)⟩,⟨(R u40 Z1831 40),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z5806 u107 107) u127 127),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3805,(R Z6588 u44 44),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4075,(R Z6791 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,(R Z4869 u107 107),(R (R Z7763 u28 28) u44 44),Z1114⟩,⟨(R u121 Z2128 121),(R Z5365 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6031,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4219 u107 107),(R Z6934 u80 80),(R u7 Z336 7)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5032 u117 117),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u40 Z2463 40),Z5602,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3439,(R Z6238 u77 77),Z3439,Z3439⟩⟩,⟨⟨Z576,Z4471,(R Z7175 u77 77),Z576⟩,⟨Z1713,(R (R Z5132 u20 20) u84 84),Z1713,Z1713⟩,⟨Z2662,Z5727,Z2662,Z2662⟩,⟨Z3642,Z6426,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z814 1),(R Z4660 u117 117),(R Z7437 u80 80),(R u1 Z814 1)⟩,⟨(R Z1869 u104 104),(R Z5238 u107 107),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u57 Z2945 57),(R Z5839 u117 117),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3859,(R Z6638 u44 44),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3885,(R Z6712 u55 55),(R u1 Z17 1)⟩,⟨Z897,Z4745,(R Z7523 u28 28),Z897⟩,⟨(R u40 Z1937 40),(R Z5280 u107 107),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z5950 u55 55),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4122 u20 20) u84 84),(R Z6852 u44 44),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z4913 u20 20) u84 84),(R (R Z7839 u44 44) u55 55),(R u71 Z1167 71)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z5390 u90 90),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3317,(R Z6100 u55 55),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4279 u90 90) u107 107),(R Z7056 u77 77),(R u65 Z415 65)⟩,⟨(R u27 Z1564 27),(R (R Z5068 u20 20) u84 84),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2541 121),(R Z5648 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3498,(R (R Z6310 u28 28) u80 80),Z3498,Z3498⟩⟩,⟨⟨Z623,Z4527,(R Z7248 u28 28),Z623⟩,⟨(R Z1760 u106 106),(R (R (R (R Z5156 u20 20) u84 84) u106 106) u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2716 u84 84),(R (R Z5759 u106 106) u107 107),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3716,Z6500,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4000,Z6741,(R u65 Z33 65)⟩,⟨Z1032,(R (R (R Z4764 u20 20) u84 84) u117 117),(R (R Z7684 u44 44) u55 55),Z1032⟩,⟨Z1977,(R Z5302 u127 127),Z1977,Z1977⟩,⟨(R u57 (R u27 Z3034 27) 57),Z5984,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨Z296,(R (R Z4145 u20 20) u84 84),Z6881,Z296⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4947 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2344 u77 77),(R Z5511 u106 106),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3352,(R Z6132 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z464,Z4375,(R Z7091 u44 44),Z464⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2607,Z5680,Z2607,Z2607⟩,⟨Z3550,(R Z6362 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R (R Z703 u77 77) u94 94),(R Z4582 u106 106),(R (R Z7289 u44 44) u55 55),(R (R Z703 u77 77) u94 94)⟩,⟨Z1814,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1814,Z1814⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z5788 u106 106) u127 127),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3763,(R (R Z6554 u28 28) u44 44),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4030,(R (R Z6769 u28 28) u77 77),(R u65 Z65 65)⟩,⟨Z1082,Z4838,(R Z7741 u28 28),Z1082⟩,⟨(R u40 Z2041 40),(R (R Z5348 u90 90) u117 117),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3119,Z6007,Z3119,Z3119⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4172 u20 20) u84 84),(R Z6900 u55 55),(R u71 Z324 71)⟩,⟨(R u27 Z1353 27),Z5007,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2418,(R (R Z5558 u107 107) u127 127),Z2418,Z2418⟩,⟨Z3412,Z6192,Z3412,Z3412⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4430 u106 106),Z7146,(R (R Z544 u91 91) u107 107)⟩,⟨(R u1 Z1672 1),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2646,(R Z5710 u106 106),Z2646,Z2646⟩,⟨Z3613,Z6404,Z3613,Z3613⟩⟩,⟨⟨(R (R Z754 u77 77) u80 80),Z4624,(R (R Z7369 u55 55) u77 77),(R (R Z754 u77 77) u80 80)⟩,⟨Z1847,(R (R Z5198 u90 90) u106 106),Z1847,Z1847⟩,⟨(R u56 (R u40 Z2897 40) 56),(R (R Z5816 u107 107) u127 127),(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩,⟨Z3823,(R Z6598 u55 55),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z141,(R Z4083 u106 106),(R Z6808 u28 28),Z141⟩,⟨(R Z1123 u94 94),Z4876,(R (R Z7768 u28 28) u55 55),(R Z1123 u94 94)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5371 u90 90),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u126 Z3200 126),(R Z6044 u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4237 u117 117),(R (R Z6942 u44 44) u80 80),(R u7 Z340 7)⟩,⟨Z1461,(R Z5043 u117 117),Z1461,Z1461⟩,⟨(R Z2501 u104 104),(R (R Z5613 u106 106) u117 117),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3446,(R Z6252 u77 77),Z3446,Z3446⟩⟩,⟨⟨Z586,Z4486,(R Z7189 u80 80),Z586⟩,⟨Z1720,(R (R (R Z5137 u20 20) u84 84) u127 127),Z1720,Z1720⟩,⟨Z2666,(R Z5734 u117 117),Z2666,Z2666⟩,⟨Z3649,Z6438,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z840 65),(R Z4670 u127 127),(R (R Z7446 u28 28) u80 80),(R u65 Z840 65)⟩,⟨Z1888,(R Z5246 u127 127),Z1888,Z1888⟩,⟨(R u121 Z2949 121),(R Z5846 u127 127),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3863,Z6648,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3939 u107 107),(R Z6716 u80 80),(R u65 Z21 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4751 u20 20) u84 84),(R Z7568 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨Z1956,Z5285,Z1956,Z1956⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5960,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z268,(R (R (R Z4126 u20 20) u84 84) u90 90),Z6860,Z268⟩,⟨(R u71 Z1174 71),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2293 u107 107),(R Z5395 u90 90),(R Z2293 u107 107),(R Z2293 u107 107)⟩,⟨Z3321,(R Z6108 u77 77),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z428 65),(R Z4286 u90 90),(R (R Z7067 u55 55) u77 77),(R u65 Z428 65)⟩,⟨(R u27 Z1572 27),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2556 u117 117),Z5658,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3505,(R Z6322 u80 80),Z3505,Z3505⟩⟩,⟨⟨Z654,(R Z4551 u127 127),(R Z7254 u28 28),Z654⟩,⟨(R Z1764 u106 106),(R (R (R Z5160 u20 20) u84 84) u107 107),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2738,(R (R Z5764 u106 106) u117 117),Z2738,Z2738⟩,⟨Z3733,Z6510,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4008,(R Z6747 u55 55),(R u1 Z37 1)⟩,⟨Z1047,(R Z4774 u106 106),(R (R Z7696 u28 28) u55 55),Z1047⟩,⟨(R u7 Z1990 7),(R Z5312 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z5991 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4150 u20 20) u84 84) u106 106),Z6887,(R u7 Z306 7)⟩,⟨(R u57 Z1242 57),Z4968,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2377 126),Z5515,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3359,(R Z6156 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R Z488 u106 106),(R Z4384 u106 106),(R Z7103 u44 44),(R Z488 u106 106)⟩,⟨Z1641,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1641,Z1641⟩,⟨Z2612,(R Z5689 u117 117),Z2612,Z2612⟩,⟨Z3568,Z6374,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z710 7),(R Z4591 u107 107),(R (R Z7298 u77 77) u80 80),(R u7 Z710 7)⟩,⟨Z1818,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1818,Z1818⟩,⟨(R u126 Z2815 126),(R Z5794 u107 107),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3780,(R Z6562 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4052 u20 20) u84 84),(R Z6779 u80 80),(R u65 Z69 65)⟩,⟨(R Z1101 u30 30),Z4851,(R Z7746 u28 28),(R Z1101 u30 30)⟩,⟨(R u56 (R u40 Z2049 40) 56),(R (R Z5353 u90 90) u106 106),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨Z3124,Z6018,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4183 u20 20) u84 84),(R Z6920 u77 77),(R u71 Z328 71)⟩,⟨(R u27 Z1361 27),(R Z5016 u106 106),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2431,(R Z5571 u127 127),Z2431,Z2431⟩,⟨Z3420,Z6208,Z3420,Z3420⟩⟩,⟨⟨Z548,(R Z4435 u107 107),(R Z7154 u44 44),Z548⟩,⟨(R u65 Z1694 65),(R (R Z5122 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2652,(R (R Z5716 u106 106) u127 127),Z2652,Z2652⟩,⟨Z3617,(R Z6410 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z777,(R Z4646 u127 127),(R (R Z7396 u55 55) u77 77),Z777⟩,⟨Z1854,(R Z5202 u90 90),Z1854,Z1854⟩,⟨(R u57 Z2936 57),(R Z5822 u127 127),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3830,(R Z6614 u44 44),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4088 u107 107),Z6815,(R Z166 u20 20)⟩,⟨(R Z1128 u94 94),(R Z4888 u127 127),Z7801,(R Z1128 u94 94)⟩,⟨Z2204,(R (R Z5376 u90 90) u106 106),Z2204,Z2204⟩,⟨(R u126 Z3205 126),Z6056,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4251 u127 127),Z7014,(R u40 (R u7 Z344 7) 40)⟩,⟨(R Z1471 u30 30),(R Z5052 u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2505 u80 80) u104 104),(R (R Z5621 u107 107) u117 117),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3455,(R Z6268 u77 77),Z3455,Z3455⟩⟩,⟨⟨(R Z593 u80 80),Z4494,(R Z7199 u80 80),(R Z593 u80 80)⟩,⟨Z1729,(R (R Z5141 u20 20) u84 84),Z1729,Z1729⟩,⟨(R u56 Z2671 56),Z5741,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3670,(R Z6448 u55 55),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z851 65),Z4701,(R (R (R Z7452 u28 28) u55 55) u80 80),(R u65 Z851 65)⟩,⟨Z1902,(R Z5258 u106 106),Z1902,Z1902⟩,⟨(R u121 Z2954 121),Z5855,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3873,Z6664,Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3878,(R Z6694 u44 44),(R u1 Z6 1)⟩,⟨Z864,(R Z4730 u127 127),(R (R Z7470 u44 44) u80 80),Z864⟩,⟨(R Z1922 u117 117),(R Z5267 u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2959 121),(R (R Z5865 u117 117) u127 127),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z191 u84 84),Z4099,(R Z6840 u28 28),(R Z191 u84 84)⟩,⟨(R u7 Z1141 7),(R (R Z4904 u20 20) u84 84),(R Z7817 u55 55),(R u7 Z1141 7)⟩,⟨(R Z2210 u44 44),(R (R Z5382 u90 90) u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z3233 u55 55) u64 64),Z6074,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨Z387,(R Z4267 u90 90),(R Z7043 u28 28),Z387⟩,⟨(R (R Z1497 u77 77) u94 94),(R (R Z5061 u20 20) u84 84),(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,⟨(R u57 Z2515 57),Z5630,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3471,(R (R Z6292 u55 55) u77 77),Z3471,Z3471⟩⟩,⟨⟨(R Z598 u80 80),(R Z4511 u127 127),Z7213,(R Z598 u80 80)⟩,⟨Z1741,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1741,Z1741⟩,⟨(R u56 Z2683 56),(R Z5748 u117 117),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3696,Z6472,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3978 u20 20) u84 84),Z6731,(R u65 Z26 65)⟩,⟨Z956,(R (R Z4757 u20 20) u84 84),(R Z7591 u28 28),Z956⟩,⟨Z1969,(R Z5291 u127 127),Z1969,Z1969⟩,⟨(R u57 Z3021 57),(R Z5968 u77 77),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z289,(R (R Z4137 u20 20) u84 84),Z6867,Z289⟩,⟨(R u56 Z1197 56),(R Z4933 u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2318 u46 46),(R (R Z5404 u90 90) u117 117),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3327,Z6116,Z3327,Z3327⟩⟩,⟨⟨Z452,(R (R Z4300 u90 90) u117 117),(R Z7076 u80 80),Z452⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2581,(R Z5667 u106 106),Z2581,Z2581⟩,⟨Z3528,(R Z6338 u80 80),Z3528,Z3528⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4562 u106 106),(R Z7268 u44 44),(R (R Z676 u30 30) u46 46)⟩,⟨Z1779,(R (R Z5166 u20 20) u84 84),Z1779,Z1779⟩,⟨Z2772,(R (R Z5775 u106 106) u117 117),Z2772,Z2772⟩,⟨Z3741,Z6526,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4015 u107 107),(R Z6754 u28 28),(R u1 Z42 1)⟩,⟨(R Z1072 u117 117),(R Z4794 u90 90),(R Z7731 u55 55),(R Z1072 u117 117)⟩,⟨(R u71 Z2019 71),(R Z5340 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3105,Z6000,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4161 u20 20) u84 84),Z6892,(R u7 Z316 7)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z4978 u127 127),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u126 Z2394 126),(R Z5541 u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3380,(R Z6172 u77 77),Z3380,Z3380⟩⟩,⟨⟨Z493,Z4393,(R Z7130 u28 28),Z493⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5110 u20 20) u84 84),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2629,Z5700,Z2629,Z2629⟩,⟨Z3575,(R Z6387 u44 44),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z720 7),(R Z4599 u107 107),(R Z7340 u77 77),(R u7 Z720 7)⟩,⟨(R u40 Z1825 40),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z5801 u107 107) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z3789,Z6576,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4067,(R Z6786 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,(R Z4866 u106 106),(R Z7752 u28 28),Z1108⟩,⟨(R u57 Z2095 57),(R (R Z5362 u90 90) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6028 u55 55),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4192 u90 90),(R Z6926 u77 77),(R u71 Z333 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5024 u107 107),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z5594 u117 117),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3430,Z6226,Z3430,Z3430⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4455 u117 117),(R Z7168 u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u65 Z1703 65),(R (R (R Z5128 u20 20) u84 84) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,(R Z5723 u107 107),Z2659,Z2659⟩,⟨Z3633,Z6420,Z3633,Z3633⟩⟩,⟨⟨Z783,Z4654,(R Z7416 u80 80),Z783⟩,⟨(R Z1865 u104 104),Z5227,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u57 Z2942 57),(R Z5833 u117 117),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3840,(R Z6626 u55 55),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3882,(R Z6708 u55 55),(R u1 Z14 1)⟩,⟨Z882,Z4737,(R Z7491 u28 28),Z882⟩,⟨(R u40 Z1928 40),(R Z5275 u106 106),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 Z2963 121),Z5918,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4116,(R Z6845 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z4910 u20 20) u84 84),(R (R Z7829 u44 44) u55 55),(R u71 Z1161 71)⟩,⟨Z2286,(R (R (R Z5386 u90 90) u107 107) u117 117),Z2286,Z2286⟩,⟨(R u126 Z3303 126),Z6092,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4275 u90 90) u106 106),Z7051,(R u1 Z398 1)⟩,⟨Z1557,(R (R Z5065 u20 20) u84 84),Z1557,Z1557⟩,⟨(R u57 Z2522 57),(R Z5637 u127 127),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3489,(R Z6304 u80 80),Z3489,Z3489⟩⟩,⟨⟨Z618,(R Z4520 u107 107),(R Z7234 u44 44),Z618⟩,⟨Z1754,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1754,Z1754⟩,⟨Z2706,(R (R Z5754 u106 106) u107 107),Z2706,Z2706⟩,⟨Z3712,(R Z6492 u55 55),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3988 u90 90),(R Z6738 u28 28),(R u65 Z30 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4761 u20 20) u84 84),(R (R Z7596 u28 28) u55 55),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1974 u104 104),(R Z5297 u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 (R u27 Z3031 27) 57),Z5976,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨Z293,(R (R Z4142 u20 20) u84 84),(R Z6878 u44 44),Z293⟩,⟨(R Z1229 u84 84),(R Z4944 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2323,(R (R (R Z5414 u90 90) u117 117) u127 127),Z2323,Z2323⟩,⟨Z3337,Z6126,Z3337,Z3337⟩⟩,⟨⟨Z460,(R (R Z4312 u90 90) u127 127),(R Z7085 u28 28),Z460⟩,⟨Z1606,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1606,Z1606⟩,⟨Z2589,(R Z5673 u107 107),Z2589,Z2589⟩,⟨Z3545,Z6350,Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z699 u77 77) u80 80) u94 94),(R (R Z4574 u106 106) u117 117),(R Z7279 u44 44),(R (R (R Z699 u77 77) u80 80) u94 94)⟩,⟨Z1791,(R (R (R Z5171 u20 20) u84 84) u127 127),Z1791,Z1791⟩,⟨(R u62 Z2781 62),(R (R Z5782 u106 106) u127 127),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3759,(R Z6538 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4022,Z6762,(R u65 Z62 65)⟩,⟨Z1076,Z4821,(R Z7738 u28 28),Z1076⟩,⟨(R Z2024 u104 104),(R Z5344 u90 90),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3116,Z6004,Z3116,Z3116⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4168 u20 20) u84 84),(R Z6897 u44 44),(R u71 Z320 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z4991,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2405,(R (R Z5550 u106 106) u127 127),Z2405,Z2405⟩,⟨Z3386,Z6184,Z3386,Z3386⟩⟩,⟨⟨(R Z540 u91 91),(R Z4408 u117 117),(R (R Z7136 u28 28) u55 55),(R Z540 u91 91)⟩,⟨(R u1 Z1666 1),(R (R Z5115 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2642,(R Z5707 u127 127),Z2642,Z2642⟩,⟨Z3594,(R Z6398 u55 55),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4619 u107 107) u127 127),(R (R Z7354 u28 28) u77 77),(R u71 Z748 71)⟩,⟨Z1834,(R Z5194 u90 90),Z1834,Z1834⟩,⟨(R u56 (R u40 Z2890 40) 56),(R (R Z5810 u107 107) u127 127),(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩,⟨Z3806,Z6590,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4079,(R (R Z6792 u55 55) u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1115,(R Z4871 u107 107),(R (R Z7764 u28 28) u44 44),Z1115⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5366 u90 90),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3195 126),Z6032,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4224,(R (R Z6936 u28 28) u80 80),(R u7 Z337 7)⟩,⟨(R (R Z1445 u84 84) u91 91),Z5037,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5604 u117 117),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3441,(R Z6240 u77 77),Z3441,Z3441⟩⟩,⟨⟨Z580,(R Z4475 u106 106),(R (R Z7178 u28 28) u77 77),Z580⟩,⟨Z1714,(R (R Z5133 u20 20) u84 84),Z1714,Z1714⟩,⟨Z2663,(R Z5728 u117 117),Z2663,Z2663⟩,⟨Z3644,Z6428,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z817 1),Z4665,(R (R Z7443 u55 55) u80 80),(R u1 Z817 1)⟩,⟨Z1871,Z5239,Z1871,Z1871⟩,⟨(R u57 Z2946 57),Z5841,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3860,Z6642,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,Z6713,(R u1 Z18 1)⟩,⟨Z909,Z4746,(R Z7524 u28 28),Z909⟩,⟨(R u40 Z1940 40),(R (R Z5281 u107 107) u117 117),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z5954,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4123 u20 20) u84 84),Z6856,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z4914 u20 20) u84 84),Z7840,(R u71 Z1169 71)⟩,⟨(R (R Z2290 u106 106) u107 107),(R Z5391 u90 90),(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,⟨Z3318,Z6102,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4280 u90 90) u107 107),(R (R Z7058 u28 28) u77 77),(R u65 Z421 65)⟩,⟨(R u27 Z1566 27),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2542 121),(R (R Z5649 u117 117) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3500,(R Z6316 u80 80),Z3500,Z3500⟩⟩,⟨⟨Z625,Z4531,(R Z7249 u28 28),Z625⟩,⟨Z1761,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1761,Z1761⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R (R Z5760 u106 106) u107 107) u127 127),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3718,Z6502,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4002,Z6742,(R u65 Z34 65)⟩,⟨Z1034,(R (R Z4766 u20 20) u84 84),(R Z7686 u55 55),Z1034⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5303 u117 117),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u121 Z3046 121),Z5986,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z297,(R (R Z4146 u20 20) u84 84),Z6884,Z297⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4950 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2345 u77 77),(R Z5512 u107 107),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3353,Z6140,Z3353,Z3353⟩⟩,⟨⟨Z467,Z4379,Z7093,Z467⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5102 u20 20) u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2608,(R Z5683 u117 117),Z2608,Z2608⟩,⟨Z3563,Z6368,Z3563,Z3563⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4584 u106 106),(R (R Z7294 u77 77) u80 80),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1815 u107 107),(R (R Z5176 u20 20) u84 84),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 Z2789 62),(R Z5789 u107 107),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3775,(R (R Z6555 u28 28) u44 44),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4042,(R Z6771 u77 77),(R u65 Z66 65)⟩,⟨Z1088,(R Z4839 u106 106),(R Z7742 u28 28),Z1088⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5350 u90 90),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3120,Z6008,Z3120,Z3120⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4175 u20 20) u84 84) u117 117),(R Z6901 u77 77),(R u71 Z325 71)⟩,⟨(R u27 Z1355 27),(R Z5008 u117 117),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2420,Z5559,Z2420,Z2420⟩,⟨Z3413,(R Z6194 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4431 u106 106),(R Z7148 u44 44),(R (R Z545 u91 91) u107 107)⟩,⟨(R u1 Z1675 1),(R (R Z5119 u20 20) u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2647,(R Z5712 u106 106),Z2647,Z2647⟩,⟨Z3614,Z6406,Z3614,Z3614⟩⟩,⟨⟨Z770,Z4627,(R Z7370 u77 77),Z770⟩,⟨Z1848,(R (R Z5199 u90 90) u107 107),Z1848,Z1848⟩,⟨(R (R u56 (R Z2900 u55 55) 56) u64 64),Z5817,(R (R u56 (R Z2900 u55 55) 56) u64 64),(R (R u56 (R Z2900 u55 55) 56) u64 64)⟩,⟨Z3826,(R Z6600 u55 55),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4084 u106 106),Z6810,(R Z162 u20 20)⟩,⟨(R Z1124 u94 94),Z4877,(R Z7792 u44 44),(R Z1124 u94 94)⟩,⟨(R Z2161 u46 46),(R (R Z5372 u90 90) u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3201 126),Z6046,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4239 u117 117),(R Z6961 u28 28),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1464,(R Z5046 u127 127),Z1464,Z1464⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z5615 u106 106),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3449,(R Z6260 u77 77),Z3449,Z3449⟩⟩,⟨⟨Z587,Z4487,(R (R Z7192 u28 28) u80 80),Z587⟩,⟨Z1723,(R (R (R Z5138 u20 20) u84 84) u106 106),Z1723,Z1723⟩,⟨(R u56 Z2667 56),Z5736,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3651,Z6440,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z843 65),(R Z4671 u127 127),(R (R (R Z7449 u28 28) u44 44) u80 80),(R u65 Z843 65)⟩,⟨Z1893,Z5247,Z1893,Z1893⟩,⟨(R u121 Z2951 121),(R Z5848 u117 117),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3864,(R Z6650 u55 55),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3967,Z6718,(R u65 Z22 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4752 u20 20) u84 84) u90 90),(R Z7578 u28 28),(R (R Z916 u84 84) u90 90)⟩,⟨Z1957,Z5286,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2996 121) 126),Z5961,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z269,(R (R (R Z4127 u20 20) u84 84) u90 90),Z6861,Z269⟩,⟨(R u71 Z1175 71),(R (R Z4919 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2295,(R (R Z5396 u90 90) u127 127),Z2295,Z2295⟩,⟨Z3322,(R Z6110 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R Z436 u77 77),(R Z4288 u90 90),(R Z7070 u80 80),(R Z436 u77 77)⟩,⟨Z1581,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1581,Z1581⟩,⟨Z2560,(R Z5659 u117 117),Z2560,Z2560⟩,⟨Z3506,(R Z6323 u80 80),Z3506,Z3506⟩⟩,⟨⟨Z657,(R (R Z4554 u106 106) u107 107),(R Z7255 u28 28),Z657⟩,⟨Z1765,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),Z1765,Z1765⟩,⟨(R Z2740 u55 55),(R Z5766 u106 106),(R Z2740 u55 55),(R Z2740 u55 55)⟩,⟨Z3735,Z6512,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4010 u106 106),(R Z6749 u80 80),(R u1 Z38 1)⟩,⟨Z1049,Z4776,Z7702,Z1049⟩,⟨(R u7 Z1992 7),(R Z5327 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z5992 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4151 u20 20) u84 84) u106 106),Z6888,(R u7 Z309 7)⟩,⟨(R u57 Z1244 57),(R Z4969 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2382 126),Z5519,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3372,Z6162,Z3372,Z3372⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4387 u107 107),Z7115,(R (R Z489 u90 90) u106 106)⟩,⟨Z1650,(R (R (R Z5106 u20 20) u84 84) u107 107),Z1650,Z1650⟩,⟨Z2613,Z5691,Z2613,Z2613⟩,⟨Z3569,Z6376,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z713 7),(R Z4592 u107 107),(R (R Z7300 u77 77) u80 80),(R u7 Z713 7)⟩,⟨(R u40 Z1819 40),(R (R Z5181 u20 20) u84 84),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u126 Z2816 126),(R (R Z5795 u107 107) u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3782,(R (R Z6568 u28 28) u55 55),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4055,(R Z6780 u80 80),(R u65 Z70 65)⟩,⟨(R Z1102 u30 30),Z4854,(R (R Z7747 u28 28) u55 55),(R Z1102 u30 30)⟩,⟨(R u40 Z2052 40),(R Z5355 u90 90),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6020,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4184 u20 20) u84 84),(R (R Z6922 u28 28) u77 77),(R u71 Z329 71)⟩,⟨(R (R u27 Z1363 27) u28 28),(R Z5019 u106 106),(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5576 u127 127),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3422,Z6212,Z3422,Z3422⟩⟩,⟨⟨Z551,(R Z4436 u107 107),Z7155,Z551⟩,⟨(R u65 Z1695 65),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2655,(R Z5717 u107 107),Z2655,Z2655⟩,⟨Z3618,(R Z6411 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z779,(R Z4647 u127 127),(R (R Z7401 u28 28) u80 80),Z779⟩,⟨Z1858,(R (R Z5204 u90 90) u117 117),Z1858,Z1858⟩,⟨(R u57 Z2938 57),(R Z5824 u117 117),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3833,Z6618,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z185,Z4091,Z6831,Z185⟩,⟨Z1129,(R Z4897 u127 127),Z7806,Z1129⟩,⟨Z2206,(R (R Z5377 u90 90) u106 106),Z2206,Z2206⟩,⟨(R u126 Z3207 126),Z6058,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4259 u90 90),(R Z7035 u55 55),(R u71 Z361 71)⟩,⟨(R Z1472 u30 30),(R (R Z5053 u117 117) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2506 u80 80) u104 104),(R Z5623 u107 107),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3456,(R Z6272 u77 77),Z3456,Z3456⟩⟩,⟨⟨(R Z594 u80 80),Z4496,(R Z7200 u80 80),(R Z594 u80 80)⟩,⟨Z1732,(R (R Z5142 u20 20) u84 84),Z1732,Z1732⟩,⟨(R u56 Z2672 56),(R Z5742 u127 127),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3677,Z6450,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z853 65),(R Z4708 u127 127),(R (R Z7457 u44 44) u80 80),(R u65 Z853 65)⟩,⟨Z1908,Z5261,Z1908,Z1908⟩,⟨(R u121 Z2955 121),(R Z5856 u127 127),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3874,Z6666,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3879,(R (R Z6698 u44 44) u55 55),(R u1 Z7 1)⟩,⟨Z869,(R Z4732 u127 127),(R Z7472 u80 80),Z869⟩,⟨(R Z1923 u117 117),(R Z5270 u106 106),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2960 121),(R (R Z5871 u117 117) u127 127),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z192 u84 84),Z4100,(R Z6841 u28 28),(R Z192 u84 84)⟩,⟨(R u7 Z1143 7),(R (R (R Z4905 u20 20) u84 84) u90 90),(R Z7822 u55 55),(R u7 Z1143 7)⟩,⟨(R Z2212 u44 44),(R (R Z5383 u90 90) u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3234 u64 64),Z6076,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4271 u90 90),Z7045,(R u1 Z389 1)⟩,⟨(R (R Z1498 u77 77) u94 94),(R (R Z5062 u20 20) u84 84),(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨(R u57 Z2516 57),(R Z5631 u127 127),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3472,(R Z6294 u80 80),Z3472,Z3472⟩⟩,⟨⟨Z606,(R Z4515 u106 106),(R Z7217 u28 28),Z606⟩,⟨Z1744,(R (R (R Z5149 u20 20) u84 84) u106 106),Z1744,Z1744⟩,⟨Z2694,(R (R Z5749 u117 117) u127 127),Z2694,Z2694⟩,⟨Z3707,Z6484,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3980 u20 20) u84 84),Z6734,(R u65 Z27 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z4758 u20 20) u84 84) u106 106),(R (R Z7593 u28 28) u44 44),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1971 u104 104),Z5293,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 (R u27 Z3022 27) 57),(R Z5970 u80 80),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨Z290,(R (R Z4138 u20 20) u84 84),(R Z6870 u44 44),Z290⟩,⟨(R Z1203 u20 20),(R Z4938 u90 90),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2319 u46 46),(R (R Z5407 u90 90) u127 127),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3328,Z6118,Z3328,Z3328⟩⟩,⟨⟨Z453,(R Z4306 u90 90),(R (R Z7078 u44 44) u80 80),Z453⟩,⟨(R Z1603 u127 127),(R (R (R Z5080 u20 20) u84 84) u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2582,(R (R Z5668 u106 106) u117 117),Z2582,Z2582⟩,⟨Z3530,(R Z6340 u80 80),Z3530,Z3530⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4564 u106 106),Z7270,(R (R Z677 u30 30) u46 46)⟩,⟨Z1787,(R (R Z5167 u20 20) u84 84),Z1787,Z1787⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z5777 u106 106),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3754,(R Z6530 u55 55),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4016 u107 107),Z6756,(R u1 Z43 1)⟩,⟨(R Z1073 u117 117),(R Z4797 u90 90),(R Z7733 u28 28),(R Z1073 u117 117)⟩,⟨(R u71 Z2021 71),(R Z5341 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3107,Z6001,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4162 u20 20) u84 84),Z6893,(R u7 Z317 7)⟩,⟨(R u121 Z1279 121),(R Z4981 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2401,(R Z5543 u106 106),Z2401,Z2401⟩,⟨Z3382,(R Z6176 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u27 Z503 27),Z4396,(R (R Z7133 u28 28) u44 44),(R u27 Z503 27)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R (R Z5111 u20 20) u84 84) u117 117),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2633,(R Z5701 u127 127),Z2633,Z2633⟩,⟨Z3589,Z6390,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4607 u107 107) u117 117),(R (R Z7342 u55 55) u77 77),(R u7 Z722 7)⟩,⟨Z1828,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1828,Z1828⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z5803 u107 107) u117 117),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z3801,Z6580,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4068,(R Z6787 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1109,(R (R Z4867 u106 106) u127 127),(R (R Z7753 u28 28) u55 55),Z1109⟩,⟨(R u57 Z2097 57),(R (R Z5363 u90 90) u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6029,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z334,Z4199,(R (R Z6928 u44 44) u77 77),Z334⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5025 u107 107) u117 117),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5597 u127 127),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3433,(R Z6232 u55 55),Z3433,Z3433⟩⟩,⟨⟨Z574,Z4462,(R Z7171 u55 55),Z574⟩,⟨(R u65 Z1704 65),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2660,(R (R Z5724 u107 107) u127 127),Z2660,Z2660⟩,⟨Z3635,Z6422,Z3635,Z3635⟩⟩,⟨⟨Z784,(R Z4658 u117 117),(R (R Z7419 u44 44) u80 80),Z784⟩,⟨(R Z1866 u104 104),(R Z5231 u117 117),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z2943 57),(R (R Z5834 u117 117) u127 127),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3854,(R Z6628 u55 55),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R Z6709 u55 55),(R u1 Z15 1)⟩,⟨(R Z885 u20 20),Z4738,(R Z7512 u28 28),(R Z885 u20 20)⟩,⟨Z1931,(R (R Z5276 u106 106) u127 127),Z1931,Z1931⟩,⟨(R u121 Z2964 121),Z5926,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4119 u127 127),(R Z6846 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z4911 u20 20) u84 84) u106 106),Z7830,(R u71 Z1163 71)⟩,⟨Z2287,(R (R Z5388 u90 90) u107 107),Z2287,Z2287⟩,⟨(R u126 Z3306 126),Z6094,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4276 u90 90) u106 106),(R (R Z7053 u77 77) u80 80),(R u1 Z404 1)⟩,⟨(R u27 Z1558 27),(R (R Z5066 u20 20) u84 84),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2525 57),(R Z5639 u117 117),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3491,(R Z6306 u80 80),Z3491,Z3491⟩⟩,⟨⟨Z620,Z4523,Z7241,Z620⟩,⟨Z1757,(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),Z1757,Z1757⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z5756 u106 106) u107 107),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3713,(R Z6494 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3995,Z6739,(R u65 Z31 65)⟩,⟨(R Z969 u91 91),(R (R Z4762 u20 20) u84 84),(R Z7631 u55 55),(R Z969 u91 91)⟩,⟨Z1975,(R Z5299 u117 117),Z1975,Z1975⟩,⟨(R u57 Z3032 57),Z5978,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z294,(R (R Z4143 u20 20) u84 84),(R Z6879 u44 44),Z294⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4945 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2332,(R (R Z5417 u90 90) u127 127),Z2332,Z2332⟩,⟨Z3341,Z6128,Z3341,Z3341⟩⟩,⟨⟨Z461,Z4371,Z7088,Z461⟩,⟨Z1614,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),Z1614,Z1614⟩,⟨Z2598,(R Z5678 u107 107),Z2598,Z2598⟩,⟨Z3546,Z6356,Z3546,Z3546⟩⟩,⟨⟨(R (R (R Z701 u77 77) u80 80) u94 94),(R (R Z4575 u106 106) u117 117),(R Z7287 u44 44),(R (R (R Z701 u77 77) u80 80) u94 94)⟩,⟨Z1797,(R (R Z5172 u20 20) u84 84),Z1797,Z1797⟩,⟨(R u62 (R u56 Z2783 56) 62),(R (R Z5784 u106 106) u117 117),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3760,(R Z6542 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4023,(R (R Z6764 u77 77) u80 80),(R u65 Z63 65)⟩,⟨Z1077,(R Z4825 u127 127),(R Z7739 u28 28),Z1077⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z5345 u90 90),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨Z3117,Z6005,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4170 u20 20) u84 84),Z6898,(R u71 Z321 71)⟩,⟨(R Z1312 u28 28),(R Z5002 u106 106),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2407,(R Z5551 u107 107),Z2407,Z2407⟩,⟨Z3388,Z6188,Z3388,Z3388⟩⟩,⟨⟨(R Z541 u107 107),(R Z4419 u127 127),Z7138,(R Z541 u107 107)⟩,⟨(R u1 Z1668 1),(R (R Z5116 u20 20) u84 84),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2643,(R (R Z5708 u106 106) u107 107),Z2643,Z2643⟩,⟨Z3595,(R Z6400 u55 55),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z749 71),Z4622,(R (R Z7355 u28 28) u77 77),(R u71 Z749 71)⟩,⟨(R u40 Z1837 40),(R Z5196 u90 90),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u56 Z2891 56),(R (R Z5812 u107 107) u117 117),(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨Z3808,Z6592,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4080,(R Z6796 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1118,(R (R Z4872 u107 107) u117 117),(R (R (R Z7765 u28 28) u44 44) u55 55),Z1118⟩,⟨Z2145,(R Z5367 u90 90),Z2145,Z2145⟩,⟨(R u126 Z3197 126),Z6036,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4227,(R Z6937 u80 80),(R u40 (R u7 Z338 7) 40)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5038 u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2481,(R Z5607 u127 127),Z2481,Z2481⟩,⟨Z3443,(R Z6244 u77 77),Z3443,Z3443⟩⟩,⟨⟨Z581,(R Z4478 u107 107),(R Z7181 u77 77),Z581⟩,⟨Z1717,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1717,Z1717⟩,⟨Z2664,Z5730,Z2664,Z2664⟩,⟨Z3645,(R Z6434 u44 44),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z823 1),Z4666,(R (R Z7444 u28 28) u80 80),(R u1 Z823 1)⟩,⟨Z1879,(R Z5243 u117 117),Z1879,Z1879⟩,⟨(R u57 Z2947 57),(R Z5842 u127 127),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3861,Z6644,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3895,Z6714,(R u65 Z19 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4749,(R (R Z7527 u28 28) u44 44),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1949 u46 46),(R Z5283 u107 107),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z5956,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z247,(R (R Z4124 u20 20) u84 84),Z6857,Z247⟩,⟨(R u71 Z1171 71),(R (R Z4915 u20 20) u84 84),(R (R Z7851 u44 44) u55 55),(R u71 Z1171 71)⟩,⟨(R (R Z2291 u106 106) u107 107),(R Z5392 u90 90),(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3319,Z6104,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z422 65),(R Z4283 u90 90),(R Z7059 u77 77),(R u65 Z422 65)⟩,⟨Z1568,(R (R Z5071 u20 20) u84 84),Z1568,Z1568⟩,⟨(R u121 Z2547 121),(R Z5652 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3501,(R Z6318 u80 80),Z3501,Z3501⟩⟩,⟨⟨Z652,(R Z4537 u117 117),(R Z7250 u28 28),Z652⟩,⟨(R Z1762 u106 106),(R (R (R Z5158 u20 20) u84 84) u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z5761 u106 106),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3719,Z6506,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z35,Z4006,(R Z6744 u44 44),Z35⟩,⟨Z1038,(R (R (R Z4767 u20 20) u84 84) u127 127),(R (R Z7693 u28 28) u44 44),Z1038⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5308 u117 117),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z5988,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z298,(R (R Z4147 u20 20) u84 84),(R Z6885 u77 77),Z298⟩,⟨Z1235,(R (R Z4951 u90 90) u127 127),Z1235,Z1235⟩,⟨(R Z2346 u77 77),Z5513,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3355,Z6142,Z3355,Z3355⟩⟩,⟨⟨Z477,Z4380,(R Z7097 u28 28),Z477⟩,⟨Z1637,(R (R Z5103 u20 20) u84 84),Z1637,Z1637⟩,⟨Z2610,Z5685,Z2610,Z2610⟩,⟨Z3564,Z6370,Z3564,Z3564⟩⟩,⟨⟨Z705,(R (R Z4587 u106 106) u127 127),(R (R Z7295 u77 77) u80 80),Z705⟩,⟨(R Z1816 u107 107),(R (R (R Z5177 u20 20) u84 84) u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 Z2790 62),(R Z5790 u107 107),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3776,(R (R Z6556 u28 28) u44 44),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4049 u20 20) u84 84),(R Z6772 u77 77),(R u65 Z67 65)⟩,⟨(R Z1098 u30 30),Z4843,(R (R Z7744 u28 28) u44 44),(R Z1098 u30 30)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R (R Z5351 u90 90) u127 127),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3121,(R Z6014 u44 44),Z3121,Z3121⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z6913 u44 44),(R u71 Z326 71)⟩,⟨(R u27 Z1358 27),(R Z5013 u106 106),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2423,(R Z5562 u117 117),Z2423,Z2423⟩,⟨Z3415,Z6200,Z3415,Z3415⟩⟩,⟨⟨Z546,(R Z4432 u106 106),Z7150,Z546⟩,⟨(R u65 Z1689 65),(R (R Z5120 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,(R (R Z5713 u106 106) u117 117),Z2649,Z2649⟩,⟨Z3615,Z6408,Z3615,Z3615⟩⟩,⟨⟨Z771,(R Z4635 u117 117),(R Z7375 u77 77),Z771⟩,⟨Z1852,(R Z5200 u90 90),Z1852,Z1852⟩,⟨(R u57 Z2933 57),(R Z5819 u117 117),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3827,Z6602,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z163,(R Z4086 u107 107),Z6811,Z163⟩,⟨(R Z1126 u94 94),(R Z4882 u127 127),(R (R Z7793 u44 44) u55 55),(R Z1126 u94 94)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z5374 u90 90) u106 106),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 Z3202 126),Z6048,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4240 u117 117),(R (R Z6997 u28 28) u44 44),(R u7 Z342 7)⟩,⟨(R Z1469 u30 30),(R Z5047 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2503 u80 80),(R (R Z5616 u106 106) u127 127),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3451,(R Z6264 u77 77),Z3451,Z3451⟩⟩,⟨⟨Z588,Z4490,(R Z7195 u80 80),Z588⟩,⟨Z1724,(R (R (R Z5139 u20 20) u84 84) u107 107),Z1724,Z1724⟩,⟨Z2668,(R Z5737 u127 127),Z2668,Z2668⟩,⟨Z3661,Z6442,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z845 65),(R Z4679 u117 117),(R (R Z7450 u28 28) u80 80),(R u65 Z845 65)⟩,⟨Z1894,(R Z5254 u117 117),Z1894,Z1894⟩,⟨(R u121 Z2952 121),(R (R Z5849 u117 117) u127 127),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3866,(R Z6652 u55 55),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3974,Z6720,(R u65 Z23 65)⟩,⟨Z917,(R (R Z4754 u20 20) u84 84),(R Z7588 u28 28),Z917⟩,⟨Z1959,Z5287,Z1959,Z1959⟩,⟨Z3018,Z5962,Z3018,Z3018⟩⟩,⟨⟨Z270,(R (R (R Z4128 u20 20) u84 84) u90 90),Z6863,Z270⟩,⟨Z1177,(R (R (R Z4920 u20 20) u84 84) u127 127),Z1177,Z1177⟩,⟨Z2306,(R (R Z5399 u90 90) u117 117),Z2306,Z2306⟩,⟨Z3323,(R Z6111 u80 80),Z3323,Z3323⟩⟩,⟨⟨Z440,(R Z4291 u90 90),(R (R Z7072 u28 28) u80 80),Z440⟩,⟨Z1582,(R (R (R Z5076 u20 20) u84 84) u90 90),Z1582,Z1582⟩,⟨Z2563,Z5661,Z2563,Z2563⟩,⟨Z3517,(R Z6324 u80 80),Z3517,Z3517⟩⟩,⟨⟨Z663,(R (R Z4555 u106 106) u107 107),(R (R Z7256 u28 28) u55 55),Z663⟩,⟨Z1767,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1767,Z1767⟩,⟨(R Z2741 u55 55),(R (R Z5767 u106 106) u127 127),(R Z2741 u55 55),(R Z2741 u55 55)⟩,⟨Z3737,(R Z6518 u44 44),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4011 u106 106),Z6750,(R u1 Z39 1)⟩,⟨Z1051,Z4779,Z7710,Z1051⟩,⟨(R u7 Z1995 7),(R (R Z5330 u90 90) u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z5994,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4152 u20 20) u84 84) u106 106),Z6889,(R u7 Z312 7)⟩,⟨(R u57 Z1245 57),Z4971,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2384 126),(R Z5520 u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3373,Z6164,Z3373,Z3373⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4388 u107 107),Z7121,(R (R Z490 u90 90) u106 106)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5107 u20 20) u84 84),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2616,(R Z5692 u127 127),Z2616,Z2616⟩,⟨Z3570,Z6378,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z714 7),(R Z4594 u107 107),(R (R (R Z7303 u44 44) u77 77) u80 80),(R u7 Z714 7)⟩,⟨Z1821,(R (R (R Z5182 u20 20) u84 84) u127 127),Z1821,Z1821⟩,⟨(R u126 Z2818 126),(R Z5796 u107 107),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3783,Z6570,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4056,(R Z6782 u80 80),(R u65 Z71 65)⟩,⟨Z1103,(R Z4860 u106 106),(R Z7748 u28 28),Z1103⟩,⟨Z2083,(R Z5356 u90 90),Z2083,Z2083⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6022,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4186 u20 20) u84 84) u127 127),(R Z6923 u77 77),(R u71 Z330 71)⟩,⟨(R (R u27 Z1364 27) u28 28),(R (R Z5020 u106 106) u127 127),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨(R Z2449 u107 107),(R (R Z5583 u117 117) u127 127),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3424,(R Z6218 u44 44),Z3424,Z3424⟩⟩,⟨⟨Z557,Z4439,Z7156,Z557⟩,⟨(R u65 Z1698 65),(R (R Z5125 u20 20) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2656,(R Z5718 u107 107),Z2656,Z2656⟩,⟨Z3619,(R Z6412 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z780,Z4649,(R Z7404 u80 80),Z780⟩,⟨Z1859,(R Z5206 u90 90),Z1859,Z1859⟩,⟨(R u57 Z2939 57),Z5826,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3835,Z6620,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4093,Z6832,(R Z188 u84 84)⟩,⟨(R u7 Z1132 7),(R Z4899 u117 117),(R Z7813 u44 44),(R u7 Z1132 7)⟩,⟨Z2207,(R (R (R Z5378 u90 90) u106 106) u117 117),Z2207,Z2207⟩,⟨(R u126 (R Z3210 u94 94) 126),Z6060,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4260 u90 90),(R Z7037 u77 77),(R u71 Z363 71)⟩,⟨Z1484,(R (R (R Z5057 u20 20) u84 84) u90 90),Z1484,Z1484⟩,⟨Z2507,(R (R Z5624 u107 107) u127 127),Z2507,Z2507⟩,⟨Z3458,(R Z6284 u77 77),Z3458,Z3458⟩⟩,⟨⟨(R Z595 u80 80),Z4505,(R Z7205 u28 28),(R Z595 u80 80)⟩,⟨Z1734,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1734,Z1734⟩,⟨(R u56 Z2677 56),(R Z5743 u117 117),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3689,Z6452,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z854 65),(R Z4714 u117 117),(R Z7461 u80 80),(R u65 Z854 65)⟩,⟨Z1919,Z5262,Z1919,Z1919⟩,⟨(R u121 Z2956 121),(R Z5858 u117 117),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3875,(R Z6670 u55 55),Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36371 ok36371)
