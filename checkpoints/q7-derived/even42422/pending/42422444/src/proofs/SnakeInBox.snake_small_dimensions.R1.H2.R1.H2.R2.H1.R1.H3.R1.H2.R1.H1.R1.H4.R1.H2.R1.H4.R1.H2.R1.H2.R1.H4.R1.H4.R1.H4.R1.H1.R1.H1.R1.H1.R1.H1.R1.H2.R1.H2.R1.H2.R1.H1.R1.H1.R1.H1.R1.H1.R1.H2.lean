import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s27557 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85767544537116) (lf 155653) (lf 155653)) (node (lf 102815948431523) (lf 918844280784126024) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040845519) (lf 1130514568553513002) (lf 16040845519) (lf 16040845519)) (node (lf 2105595) (lf 999881586956828694) (lf 2105595) (lf 2105595))) (node (node (lf 112710479093893) (lf 8412535047308448284716) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802102669463) (lf 1117018059967332436) (lf 135802102669463) (lf 135802102669463)) (node (lf 15034163400) (lf 81366008102920) (lf 15034163400) (lf 15034163400)) (node (lf 3473717) (lf 127558247759904) (lf 3473717) (lf 3473717))) (node (node (lf 100065692762246) (lf 981894675969933364) (lf 100065692762246) (lf 100065692762246)) (node (lf 13624713411) (lf 1130485979237498892) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 130854232637448) (lf 15504007363) (lf 15504007363)) (node (lf 3539313) (lf 936857586492899398) (lf 3539313) (lf 3539313))) (node (node (lf 12819095707) (lf 9150566945342316298294) (lf 12819095707) (lf 12819095707)) (node (lf 972891882211819716) (lf 1130493676758532122) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7449927759) (lf 7969885229540465754124) (lf 7449927759) (lf 7449927759)) (lf 109960223162440))) (node (node (node (lf 1335435) (lf 102265050841116) (lf 1335435) (lf 1335435)) (node (lf 103915728511141) (lf 1008916274808094792) (lf 103915728511141) (lf 103915728511141)) (node (lf 1008921229322191048) (lf 134704134488144) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3227907) (lf 972874286602321942) (lf 3227907) (lf 3227907))) (node (node (lf 1695889) (lf 8265060173910305767468) (lf 1695889) (lf 1695889)) (node (lf 1414162721943142426) (lf 8486511200076538052698) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1126020317460381850) (lf 765694402843820040) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3547567) (lf 891809494383247398) (lf 3547567) (lf 3547567))) (node (node (lf 32437539397651) (lf 688180) (lf 32437539397651) (lf 32437539397651)) (node (lf 125907571876035) (lf 1130485979774369812) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074085041039229124) (lf 999917870841004040) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 85770967089180) (lf 1044943977952362558) (lf 85770967089180) (lf 85770967089180))) (node (node (lf 3422871587) (lf 8265042167208377647162) (lf 3422871587) (lf 3422871587)) (node (lf 120410416455883) (lf 137999849668640) (lf 120410416455883) (lf 120410416455883)) (node (lf 679987) (lf 6125012668180596998164) (lf 679987) (lf 679987)) (lf 9060401236))) (node (node (node (lf 11074183301) (lf 85767679016988) (lf 11074183301) (lf 11074183301)) (node (lf 4228243495) (lf 13690912844) (lf 4228243495) (lf 4228243495)) (node (lf 5704818709) (lf 1130511271360757822) (lf 5704818709) (lf 5704818709)) (node (lf 3260687) (lf 1044957169407737878) (lf 3260687) (lf 3260687))) (node (node (lf 14027202705) (lf 8265123224305089069100) (lf 14027202705) (lf 14027202705)) (node (lf 35738356244535) (lf 136354743648356) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913148743045081579550) (lf 11811422216) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178833) (lf 1071984265803972646) (lf 3178833) (lf 3178833))) (node (node (lf 8043618172539944263818) (lf 15435874356) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 98531217821735768226848774) (lf 1130512368053829652) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805324288167) (lf 7674512144379207122956) (lf 135805324288167) (lf 135805324288167)) (lf 981879282806915083)) (node (node (lf 6778429477) (lf 8486484160886587736122) (lf 6778429477) (lf 6778429477)) (node (lf 114912724082829) (lf 1130494776941264932) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 7305658332095684329492) (lf 1728691) (lf 1728691)) (lf 1106006))) (node (node (node (lf 352267) (lf 126454307012636) (lf 352267) (lf 352267)) (node (lf 12550824099) (lf 119852807929940) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769431) (lf 1130525565817438282) (lf 66526963769431) (lf 66526963769431)) (node (lf 3408169) (lf 127554354970656) (lf 3408169) (lf 3408169))) (node (node (lf 5704491029) (lf 100061195714612) (lf 5704491029) (lf 5704491029)) (node (lf 21475368992) (lf 16845766664) (lf 21475368992) (lf 21475368992)) (node (lf 6510223393) (lf 127554489204744) (lf 6510223393) (lf 6510223393)) (node (lf 3506533) (lf 130854233178222) (lf 3506533) (lf 3506533))) (node (node (lf 103364630364308) (lf 112162400469046) (lf 103364630364308) (lf 103364630364308)) (node (lf 48933703852101) (lf 138000521674774) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108541542600) (lf 828753600296828940) (lf 128108541542600) (lf 128108541542600)) (lf 100064886947894)) (node (node (lf 126455045701766) (lf 1026926274868314176) (lf 126455045701766) (lf 126455045701766)) (node (lf 7449747535) (lf 1130507971215212582) (lf 7449747535) (lf 7449747535)) (node (lf 25233924214) (lf 8191237155624174780436) (lf 25233924214) (lf 25233924214)) (lf 136348770959466)))) (node (node (node (node (lf 548899) (lf 1116978477548339228) (lf 548899) (lf 548899)) (node (lf 102266058326154) (lf 112163608428616) (lf 102266058326154) (lf 102266058326154)) (node (lf 5436448841) (lf 138004279935018) (lf 5436448841) (lf 5436448841)) (node (lf 2105581) (lf 828752501456273430) (lf 2105581) (lf 2105581))) (node (node (lf 7526974222789667537028) (lf 8264979109117012951084) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9076653869361651925158) (lf 868436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354476007624) (lf 101165002031112) (lf 136354476007624) (lf 136354476007624)) (node (lf 3359035) (lf 972874287541846052) (lf 3359035) (lf 3359035))) (node (node (lf 1543675913) (lf 112155823800372) (lf 1543675913) (lf 1543675913)) (node (lf 14161600707) (lf 1130494775330652172) (lf 14161600707) (lf 14161600707)) (node (lf 55531981545509) (lf 127556100014088) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375481) (lf 1071965575314260038) (lf 3375481) (lf 3375481))) (node (node (lf 14966841503) (lf 9150593966940080570422) (lf 14966841503) (lf 14966841503)) (node (lf 1044953874766045380) (lf 138001058578458) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16040902862) (lf 5682272796012252938260) (lf 16040902862) (lf 16040902862)) (lf 1026930672914726923))) (node (node (node (lf 1597603) (lf 8486367050803601473564) (lf 1597603) (lf 1597603)) (node (lf 130304007577741) (lf 126457259802696) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229187940496) (lf 16443572400) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3350935) (lf 936849887629803542) (lf 3350935) (lf 3350935))) (node (node (lf 1695879) (lf 981879282807242796) (lf 1695879) (lf 1695879)) (node (lf 9224227824150620029098) (lf 1035947768177016922) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 745501) (lf 891795194289242120) (lf 745501) (lf 745501)) (node (lf 3211591) (lf 855785095410728998) (lf 3211591) (lf 3211591))) (node (node (lf 85231410240267290920763402) (lf 126450683002932) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907840311429) (lf 1103472078591655956) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074085041038983332) (lf 5534689831825006821388) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 85770967351324) (lf 7969930296323065118788) (lf 85770967351324) (lf 85770967351324))) (node (node (lf 12013838499) (lf 8412634134196832010298) (lf 12013838499) (lf 12013838499)) (node (lf 927853687049044106) (lf 16443179040) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007267) (lf 891794094777696276) (lf 2007267) (lf 2007267)) (lf 125353386082388))) (node (node (node (lf 73735) (lf 1035913683047972892) (lf 73735) (lf 73735)) (node (lf 105564995944592) (lf 9150566957436944203852) (lf 105564995944592) (lf 105564995944592)) (node (lf 48934106488855) (lf 1130525565012131902) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326231) (lf 7231889373497756303386) (lf 3326231) (lf 3326231))) (node (node (lf 1812127763) (lf 119858310889516) (lf 1812127763) (lf 1812127763)) (node (lf 11732417495893667069982) (lf 137998104625160) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123160269373598) (lf 122052099178504) (lf 123160269373598) (lf 123160269373598)) (node (lf 3490133) (lf 882806693443436586) (lf 3490133) (lf 3490133))) (node (node (lf 18143888236565) (lf 837769593363054646) (lf 18143888236565) (lf 18143888236565)) (node (lf 927851487757353094) (lf 1130525562193559572) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407143297191) (lf 8781316788803793485836) (lf 131407143297191) (lf 131407143297191)) (lf 11543863340)) (node (node (lf 94569074278532) (lf 123157785346106) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912724033677) (lf 1130507971080994852) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147495) (lf 1044926382947483668) (lf 8121147495) (lf 8121147495)) (lf 14630838362))) (node (node (node (lf 1400971) (lf 837764092583641132) (lf 1400971) (lf 1400971)) (node (lf 169328347856916) (lf 7114244180) (lf 169328347856916) (lf 169328347856916)) (node (lf 8120901719) (lf 1130534362313244752) (lf 8120901719) (lf 8120901719)) (node (lf 3195179) (lf 909820588183601184) (lf 3195179) (lf 3195179))) (node (node (lf 85771907383428) (lf 12214255668) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115557171377) (lf 138001863180296) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153045214564909264) (lf 108863462883336) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3457383) (lf 130857454403694) (lf 3457383) (lf 3457383))) (node (node (lf 1302559) (lf 1026920777310175286) (lf 1302559) (lf 1302559)) (node (lf 12101460473106039078920) (lf 1103489670912180246) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 61030076604459) (lf 7305676342096147333132) (lf 61030076604459) (lf 61030076604459)) (lf 918836587893719098)) (node (node (lf 2617548809) (lf 1035933474257289280) (lf 2617548809) (lf 2617548809)) (node (lf 6375989319) (lf 1130517866820010022) (lf 6375989319) (lf 6375989319)) (node (lf 136905775456441) (lf 1044943975133790228) (lf 136905775456441) (lf 136905775456441)) (lf 16644104312)))) (node (node (node (node (lf 1204357) (lf 819740899725983772) (lf 1204357) (lf 1204357)) (node (lf 164929764409356) (lf 1117002666804412488) (lf 164929764409356) (lf 164929764409356)) (node (lf 101553310987325458780586000) (lf 134702926528574) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1941693) (lf 792724803948953622) (lf 1941693) (lf 1941693))) (node (node (lf 385041) (lf 8412580083304722071596) (lf 385041) (lf 385041)) (node (lf 136902151184567) (lf 14630469718) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909840411) (lf 909808493555515400) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244351) (lf 882806693040783396) (lf 3244351) (lf 3244351))) (node (node (lf 5972877321) (lf 13690830900) (lf 5972877321) (lf 5972877321)) (node (lf 1613893) (lf 1130507969470382092) (lf 1613893) (lf 1613893)) (node (lf 1603336999258325028) (lf 127556502716424) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473785) (lf 999917876880851032) (lf 3473785) (lf 3473785))) (node (node (lf 53328528777233) (lf 12214681654) (lf 53328528777233) (lf 53328528777233)) (node (lf 58829040083011) (lf 1130514567479771162) (lf 58829040083011) (lf 58829040083011)) (node (lf 16040902862) (lf 6272568606372032331796) (lf 16040902862) (lf 16040902862)) (lf 112155823800331))) (node (node (node (lf 2483101701) (lf 8043681221830785957916) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 1008918473160163404) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107619411) (lf 138001461477438) (lf 6107619411) (lf 6107619411)) (node (lf 3178765) (lf 7674728322658879438870) (lf 3178765) (lf 3178765))) (node (node (lf 1140957193) (lf 94565114216492) (lf 1140957193) (lf 1140957193)) (node (lf 9224227823600260169882) (lf 136354072559706) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 696397) (lf 999881586956746760) (lf 696397) (lf 696397)) (node (lf 3408201) (lf 936849888703545382) (lf 3408201) (lf 3408201))) (node (node (lf 87421711769747) (lf 119853881704500) (lf 87421711769747) (lf 87421711769747)) (node (lf 1026930679425286276) (lf 1130496974890811412) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13208400242012121219110) (lf 6124985642184786214924) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 1026906486007955484) (lf 8191291226307494019142) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 15235080355) (lf 1008908577555513402) (lf 15235080355) (lf 15235080355)) (node (lf 1679437) (lf 138001997414432) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 828752501322055700) (lf 2023651) (lf 2023651)) (lf 1106004))) (node (node (node (lf 1237127) (lf 981870486714236956) (lf 1237127) (lf 1237127)) (node (lf 1466419) (lf 9150593979034708475980) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 1130525565414785092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244315) (lf 8781415875692177211418) (lf 3244315) (lf 3244315))) (node (node (lf 12013707411) (lf 9150611975841031946284) (lf 12013707411) (lf 12013707411)) (node (lf 106115691372703) (lf 137998775795720) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843297) (lf 101166075904008) (lf 1843297) (lf 1843297)) (node (lf 3277151) (lf 104465954111550) (lf 3277151) (lf 3277151))) (node (node (lf 18143888187405) (lf 864791191127326774) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035941177349128326) (lf 1130488178931875862) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076843046387410583718) (lf 8781325796003048243212) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 9328820276)) (node (node (lf 1026915284114751620) (lf 12483117114) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 936861435992506508) (lf 1130525563267301412) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7986798647) (lf 882806691967041556) (lf 7986798647) (lf 7986798647)) (lf 1035951068658057312))) (node (node (node (lf 80999653353768227677749252) (lf 94563771777068) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638307581975) (lf 1026940568519524436) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865737) (lf 138004683096174) (lf 66526426865737) (lf 66526426865737)) (node (lf 3375405) (lf 107764488110112) (lf 3375405) (lf 3375405))) (node (node (lf 10470203524) (lf 12482723892) (lf 10470203524) (lf 10470203524)) (node (lf 1153027620231151792) (lf 134704670638088) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140752589619408) (lf 104465953177608) (lf 140752589619408) (lf 140752589619408)) (node (lf 3539307) (lf 891820490707484740) (lf 3539307) (lf 3539307))) (node (node (lf 6375612447) (lf 981884780365398070) (lf 6375612447) (lf 6375612447)) (node (lf 119311039013063) (lf 1130517865746268182) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906676941) (lf 101166882062348) (lf 15906676941) (lf 15906676941)) (lf 1026922976333217803)) (node (node (lf 19864518664) (lf 123158187999296) (lf 19864518664) (lf 19864518664)) (node (lf 14027448519) (lf 138004279902246) (lf 14027448519) (lf 14027448519)) (node (lf 136904835801273) (lf 1044957169273520148) (lf 136904835801273) (lf 136904835801273)) (lf 774704903452196892)))) (node (node (node (node (lf 1204359) (lf 100066027552796) (lf 1204359) (lf 1204359)) (node (lf 97318390292621) (lf 1117002666804428872) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556937) (lf 134703463399494) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248821441) (lf 8191102048734865047574) (lf 17248821441) (lf 17248821441))) (node (node (lf 81605370723245044590002182) (lf 109962706092076) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16644571321) (lf 15301640278) (lf 16644571321) (lf 16644571321)) (node (lf 120410684874907) (lf 127553281097736) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408193) (lf 8191327236412815376420) (lf 3408193) (lf 3408193))) (node (node (lf 5972959241) (lf 125351037141044) (lf 5972959241) (lf 5972959241)) (node (lf 55531042054213) (lf 1130517865075179532) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307766132933) (lf 127556636950536) (lf 130307766132933) (lf 130307766132933)) (node (lf 3219847) (lf 7305793463174249873470) (lf 3219847) (lf 3219847))) (node (node (lf 1335331) (lf 8486367067296275890234) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 138004279803930) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 7674521155976508391444) (lf 974947) (lf 974947)) (lf 1026932871938015243))) (node (node (node (lf 4630618117) (lf 8265060165114212745244) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 1117004865827668044) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119860928987282) (lf 138003608961118) (lf 119860928987282) (lf 119860928987282)) (node (lf 3326221) (lf 8191291199919214952470) (lf 3326221) (lf 3326221))) (node (node (lf 5435957257) (lf 1026915279752052780) (lf 5435957257) (lf 5435957257)) (node (lf 12953559213) (lf 136354475212896) (lf 12953559213) (lf 12953559213)) (node (lf 53332690034775) (lf 765696601867108360) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195211) (lf 7305793449980110340134) (lf 3195211) (lf 3195211))) (node (node (lf 120407060603027) (lf 15033172020) (lf 120407060603027) (lf 120407060603027)) (node (lf 56630687899719) (lf 138001058529300) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726957799) (lf 7010429357724455305228) (lf 135805726957799) (lf 135805726957799)) (node (lf 819749693805658123) (lf 8781623065464292442182) (lf 819749693805658123) (lf 819749693805658123))) (node (node (lf 1351717) (lf 12482936890) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 138003205521440) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056403) (lf 8191093040436098662420) (lf 2056403) (lf 2056403)) (lf 123151745466379))) (node (node (node (lf 139273) (lf 9150566931048665137180) (lf 139273) (lf 139273)) (node (lf 3959873587) (lf 126457528238156) (lf 3959873587) (lf 3959873587)) (node (lf 48934106603593) (lf 1130522267014070342) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211559) (lf 127555698114586) (lf 3211559) (lf 3211559))) (node (node (lf 14161207443) (lf 11543593004) (lf 14161207443) (lf 14161207443)) (node (lf 105565935550622) (lf 137999715434504) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332690018337) (lf 882796790993436680) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375461) (lf 114361558761552) (lf 3375461) (lf 3375461))) (node (node (lf 86322065875085) (lf 918834385179476022) (lf 86322065875085) (lf 86322065875085)) (node (lf 40136939708425) (lf 1130493676490096662) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608659657) (lf 792718206208000012) (lf 128108608659657) (lf 128108608659657)) (lf 1105972)) (node (node (lf 6912663591) (lf 918839882737614912) (lf 6912663591) (lf 6912663591)) (node (lf 1695823) (lf 134701986922534) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 127555698065428) (lf 16577781943) (lf 16577781943)) (lf 15301927012))) (node (node (node (lf 95118293082253) (lf 7084369473998944649260) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015777091751) (lf 123152416637012) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120967257) (lf 101164465094664) (lf 8120967257) (lf 8120967257)) (node (lf 3522861) (lf 122058139484192) (lf 3522861) (lf 3522861))) (node (node (lf 84023517546408279781031942) (lf 1035933474257109044) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4765294659) (lf 16846225416) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 114361557975048) (lf 7181492323) (lf 7181492323)) (node (lf 3408241) (lf 999906881764573252) (lf 3408241) (lf 3408241))) (node (node (lf 4228112407) (lf 100062672371766) (lf 4228112407) (lf 4228112407)) (node (lf 128107132035269) (lf 134705744887830) (lf 128107132035269) (lf 128107132035269)) (node (lf 1957999) (lf 882806691430170636) (lf 1957999) (lf 1957999)) (lf 900825487650652224)) (node (node (lf 90067113590792198824411146) (lf 126456722931776) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 138001058709546) (lf 14966972619) (lf 14966972619)) (node (lf 9187586568371679461560) (lf 96767089836054) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 94568469331996))))) (node (node (node (node (node (lf 548869) (lf 85767678754844) (lf 548869) (lf 548869)) (node (lf 94569476931722) (lf 8265060189303468556360) (lf 94569476931722) (lf 94569476931722)) (node (lf 8781650092566125297862) (lf 1130517867088445482) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056429) (lf 127553415413782) (lf 2056429) (lf 2056429))) (node (node (lf 112711552835717) (lf 819749697295401004) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015642841255) (lf 15301640276) (lf 105015642841255) (lf 105015642841255)) (node (lf 16644833497) (lf 738671705165299720) (lf 16644833497) (lf 16644833497)) (node (lf 3506485) (lf 828753601907441700) (lf 3506485) (lf 3506485))) (node (node (lf 100066162565254) (lf 1008916274136809524) (lf 100066162565254) (lf 100066162565254)) (node (lf 14161584323) (lf 1130488178260787212) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 882809985133166600) (lf 15504007331) (lf 15504007331)) (node (lf 3359091) (lf 972886383511928902) (lf 3359091) (lf 3359091))) (node (node (lf 14966579355) (lf 119858981978166) (lf 14966579355) (lf 14966579355)) (node (lf 1044949476249747652) (lf 1130494776270176282) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449927727) (lf 8191246158425383026700) (lf 7449927727) (lf 7449927727)) (lf 109956800512011))) (node (node (node (lf 1597579) (lf 7527136358968959959068) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 9150593976835685220424) (lf 97318390243469) (lf 97318390243469)) (node (lf 8265082710607389065360) (lf 138002669371472) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3252619) (lf 999895884366594070) (lf 3252619) (lf 3252619))) (node (node (lf 1302667) (lf 9150503889449974857772) (lf 1302667) (lf 1302667)) (node (lf 105016045559979) (lf 9150593986731289870426) (lf 105016045559979) (lf 105016045559979)) (node (lf 794715) (lf 96767089754120) (lf 794715) (lf 794715)) (node (lf 3178821) (lf 972874287676063782) (lf 3178821) (lf 3178821))) (node (node (lf 50029725442067) (lf 119852807929908) (lf 50029725442067) (lf 50029725442067)) (node (lf 125907840311491) (lf 1130488178797658132) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229092) (lf 127557845057544) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 85771235524636) (lf 7674737355146901635140) (lf 85771235524636) (lf 85771235524636))) (node (node (lf 6644097059) (lf 109963645616186) (lf 6644097059) (lf 6644097059)) (node (lf 120410282221763) (lf 138000118136864) (lf 120410282221763) (lf 120410282221763)) (node (lf 1666396739890462770) (lf 738671705165398036) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 5772050443))) (node (node (node (lf 13221666949) (lf 981870486714220572) (lf 13221666949) (lf 13221666949)) (node (lf 7449468967) (lf 8265123241897275113548) (lf 7449468967) (lf 7449468967)) (node (lf 12544182333624451366932) (lf 1130512370872401982) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3293455) (lf 738675003700281370) (lf 3293455) (lf 3293455))) (node (node (lf 114361021636748) (lf 8486484153190006341676) (lf 114361021636748) (lf 114361021636748)) (node (lf 34638576148527) (lf 15435907174) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025195727) (lf 12348293128) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211601) (lf 101166882308138) (lf 3211601) (lf 3211601))) (node (node (lf 8043618171440365453450) (lf 868404) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821735768159698950) (lf 1130514567077117972) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608413863) (lf 7969660049559096819724) (lf 128108608413863) (lf 128108608413863)) (lf 1026915279751708683)) (node (node (lf 55528894341157) (lf 981886980462428218) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713566560397) (lf 1130496975964553252) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224480056518695862450) (lf 7674593213570546450452) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 704523))) (node (node (node (lf 614411) (lf 10469851164) (lf 614411) (lf 614411)) (node (lf 12550824083) (lf 123151745466452) (lf 12550824083) (lf 12550824083)) (node (lf 6510288983) (lf 138004280197194) (lf 6510288983) (lf 6510288983)) (node (lf 3424553) (lf 96768163627040) (lf 3424553) (lf 3424553))) (node (node (lf 5704687637) (lf 100061329932340) (lf 5704687637) (lf 5704687637)) (node (lf 106115691389105) (lf 16443179016) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025179345) (lf 101166478606344) (lf 123710025179345) (lf 123710025179345)) (node (lf 3539301) (lf 972886382975057990) (lf 3539301) (lf 3539301))) (node (node (lf 103364630364300) (lf 100061330178102) (lf 103364630364300) (lf 103364630364300)) (node (lf 44535120437257) (lf 134702523662358) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129425608) (lf 8191102043237306908684) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 100064618528822)) (node (node (lf 1035927981061849222) (lf 1035933474257272896) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302214727) (lf 1130511269750145062) (lf 5302214727) (lf 5302214727)) (node (lf 206716307161176) (lf 7674737328758622568468) (lf 206716307161176) (lf 206716307161176)) (lf 1106026)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10469408796) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 109956934828104) (lf 1417261) (lf 1417261)) (node (lf 6510223437) (lf 1130534359763107882) (lf 6510223437) (lf 6510223437)) (node (lf 2105533) (lf 7674584207470803320854) (lf 2105533) (lf 2105533))) (node (node (lf 7527046280383705464964) (lf 8412553061706957799468) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076653869361651925142) (lf 16643981396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 855765297221763080) (lf 1794139) (lf 1794139)) (node (lf 3391803) (lf 127555161325604) (lf 3391803) (lf 3391803))) (node (node (lf 5972877333) (lf 112155958018100) (lf 5972877333) (lf 5972877333)) (node (lf 15235342531) (lf 1130496974353940492) (lf 15235342531) (lf 15235342531)) (node (lf 195719848542276) (lf 891820483057057800) (lf 195719848542276) (lf 195719848542276)) (node (lf 3408249) (lf 127556906319946) (lf 3408249) (lf 3408249))) (node (node (lf 999903581552459926) (lf 123157516910646) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663051) (lf 1130507970409906202) (lf 1663051) (lf 1663051)) (node (lf 1958118) (lf 675621310113693716) (lf 1958118) (lf 1958118)) (lf 1035937874518523976))) (node (node (node (lf 7158066364012550996100) (lf 105563585773596) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460010125) (lf 13422641224) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 16846225584) (lf 1728595) (lf 1728595)) (node (lf 3449251) (lf 972878684648833046) (lf 3449251) (lf 3449251))) (node (node (lf 1695903) (lf 1008900880974118956) (lf 1695903) (lf 1695903)) (node (lf 9224227824150620029082) (lf 126458467762266) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794709) (lf 909809593067159560) (lf 794709) (lf 794709)) (node (lf 3227975) (lf 882806693175001126) (lf 3227975) (lf 3227975))) (node (node (lf 85232590831888008332066826) (lf 136347495612468) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1026932878649893058) (lf 1130493676355878932) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892455) (lf 5682263784414951669772) (lf 1892455) (lf 1892455)) (node (lf 85771235786780) (lf 1044949475913236548) (lf 85771235786780) (lf 85771235786780))) (node (node (lf 15235063971) (lf 918836585679126586) (lf 15235063971) (lf 15235063971)) (node (lf 981897982156300426) (lf 16845832224) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007251) (lf 972858889278324756) (lf 2007251) (lf 2007251)) (lf 125351037141003))) (node (node (node (lf 188423) (lf 85769021194268) (lf 188423) (lf 188423)) (node (lf 12886352044) (lf 119860458373196) (lf 12886352044) (lf 12886352044)) (node (lf 47834326425623) (lf 138004280098878) (lf 47834326425623) (lf 47834326425623)) (node (lf 3424537) (lf 7305676349792728727578) (lf 3424537) (lf 3424537))) (node (node (lf 3422773267) (lf 8412724198492798189612) (lf 3422773267) (lf 3422773267)) (node (lf 11732412989545260630046) (lf 134700106678280) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1008928926708908190) (lf 15569518600) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3539285) (lf 891813892698193962) (lf 3539285) (lf 3539285))) (node (node (lf 18143888236557) (lf 102266795671606) (lf 18143888236557) (lf 18143888236557)) (node (lf 8486430125394151096454) (lf 134705744871444) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394310) (lf 6124994649384040972300) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 109960223064116)) (node (node (lf 125355869642914) (lf 125356808634426) (lf 125355869642914) (lf 125355869642914)) (node (lf 130306155323533) (lf 1130512369127571492) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147479) (lf 101166882127892) (lf 8121147479) (lf 8121147479)) (lf 14630469643))) (node (node (node (lf 1663115) (lf 864785690750517292) (lf 1663115) (lf 1663115)) (node (lf 1387137825643986964) (lf 136347495612500) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287332425) (lf 134705745428568) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244331) (lf 12349472800) (lf 3244331) (lf 3244331))) (node (node (lf 10470203538) (lf 102260219002932) (lf 10470203538) (lf 10470203538)) (node (lf 141300197695665) (lf 138001997414408) (lf 141300197695665) (lf 141300197695665)) (node (lf 123709958062288) (lf 118759067680776) (lf 123709958062288) (lf 123709958062288)) (node (lf 3359083) (lf 882809992917844030) (lf 3359083) (lf 3359083))) (node (node (lf 2214846491) (lf 100062672355382) (lf 2214846491) (lf 2214846491)) (node (lf 114912455614661) (lf 1130511268676403222) (lf 114912455614661) (lf 114912455614661)) (node (lf 1630363545429098570) (lf 7453250294686092181516) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 102260219002891)) (node (node (lf 19864535076) (lf 12885606464) (lf 19864535076) (lf 19864535076)) (node (lf 7449731143) (lf 1130522264866586662) (lf 7449731143) (lf 7449731143)) (node (lf 136905775325369) (lf 7969930269934786052116) (lf 136905775325369) (lf 136905775325369)) (lf 16643981323)))) (node (node (node (node (lf 1335429) (lf 819740899860201500) (lf 1335429) (lf 1335429)) (node (lf 1351104630041640972) (lf 13422461000) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912858317001) (lf 138001461411902) (lf 114912858317001) (lf 114912858317001)) (node (lf 1153058959936815292) (lf 828753600967917590) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 647185) (lf 105564659515436) (lf 647185) (lf 647185)) (node (lf 12886417590) (lf 1117015860944044118) (lf 12886417590) (lf 12886417590)) (node (lf 12765570287405265141786) (lf 936830091722391560) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277119) (lf 891813892295540772) (lf 3277119) (lf 3277119))) (node (node (lf 2214764553) (lf 5772050484) (lf 2214764553) (lf 2214764553)) (node (lf 55531042021443) (lf 1130511268005314572) (lf 55531042021443) (lf 55531042021443)) (node (lf 195719848296484) (lf 936857579513495560) (lf 195719848296484) (lf 195719848296484)) (node (lf 3506553) (lf 127557845844056) (lf 3506553) (lf 3506553))) (node (node (lf 53330676293661) (lf 7379562422871689527354) (lf 53330676293661) (lf 53330676293661)) (node (lf 58829979623499) (lf 1130517866014703642) (lf 58829979623499) (lf 58829979623499)) (node (lf 3014766) (lf 792716007721582612) (lf 3014766) (lf 3014766)) (lf 112159246434380))) (node (node (node (lf 4630585349) (lf 109961632350236) (lf 4630585349) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 1026932871938080844) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839151123) (lf 138001998348358) (lf 5839151123) (lf 5839151123)) (node (lf 3195149) (lf 7969876227838769135638) (lf 3195149) (lf 3195149))) (node (node (lf 2214731789) (lf 1116987273641623596) (lf 2214731789) (lf 2214731789)) (node (lf 12953559227) (lf 125359358771296) (lf 12953559227) (lf 12953559227)) (node (lf 696349) (lf 127553415331848) (lf 696349) (lf 696349)) (node (lf 3424585) (lf 972878685722574886) (lf 3424585) (lf 3424585))) (node (node (lf 102815008792731) (lf 1117012562409111604) (lf 102815008792731) (lf 102815008792731)) (node (lf 1026932878448541828) (lf 134701986775060) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407277777123) (lf 6272559594774731063308) (lf 131407277777123) (lf 131407277777123)) (node (lf 1116978478555529244) (lf 1044949476047454278) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 12013887651) (lf 1026922976333430842) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921925) (lf 138002265882656) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023635) (lf 7305649324896429572116) (lf 2023635) (lf 2023635)) (lf 688139))) (node (node (node (lf 1368199) (lf 1026906483659030556) (lf 1368199) (lf 1368199)) (node (lf 3691421747) (lf 123158993305676) (lf 3691421747) (lf 3691421747)) (node (lf 103367511405016791359471638) (lf 1130534361507938372) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3277083) (lf 101166882177050) (lf 3277083) (lf 3277083))) (node (node (lf 14161191059) (lf 125355869110316) (lf 14161191059) (lf 14161191059)) (node (lf 105015911309471) (lf 137999044263944) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510338129) (lf 972867685371379720) (lf 6510338129) (lf 6510338129)) (node (lf 3318163) (lf 107764488994884) (lf 3318163) (lf 3318163))) (node (node (lf 2214830101) (lf 900819986669961270) (lf 2214830101) (lf 2214830101)) (node (lf 1646665) (lf 134700240994326) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 6051225687487578062860) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 9060401204)) (node (node (lf 125355869642884) (lf 136351925076026) (lf 125355869642884) (lf 125355869642884)) (node (lf 1062963875027697804) (lf 134705745002532) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7986667575) (lf 891813891221798932) (lf 7986667575) (lf 7986667575)) (lf 15033491552))) (node (node (node (lf 81000833945388945089052676) (lf 1008900880973856812) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11437512784544503578646) (lf 1117012562409111636) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973385289) (lf 666609712007053320) (lf 5973385289) (lf 5973385289)) (node (lf 3391789) (lf 108863999754272) (lf 3391789) (lf 3391789))) (node (node (lf 1237015) (lf 918839882200645684) (lf 1237015) (lf 1237015)) (node (lf 1153027620231119024) (lf 138003205521416) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1859683) (lf 107764488110088) (lf 1859683) (lf 1859683)) (node (lf 3211631) (lf 909834889216999492) (lf 3211631) (lf 3211631))) (node (node (lf 2080595991) (lf 1008906378532274230) (lf 2080595991) (lf 2080595991)) (node (lf 128107132035271) (lf 1103500666028621846) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676909) (lf 909823891147931660) (lf 15906676909) (lf 15906676909)) (lf 1035930177937129530)) (node (node (lf 1400875) (lf 8486529200181396406336) (lf 1400875) (lf 1400875)) (node (lf 14966989007) (lf 1130534359494672422) (lf 14966989007) (lf 14966989007)) (node (lf 9445854497302812360920) (lf 6272586621870053474326) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 8043555121041219354652)))) (node (node (node (node (lf 1335431) (lf 7527109337371195686940) (lf 1335431) (lf 1335431)) (node (lf 130304007577771) (lf 13422477384) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724066449) (lf 138001998282822) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303889002688) (lf 101166882144278) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1187979) (lf 918828887621337132) (lf 1187979) (lf 1187979)) (node (lf 1531963) (lf 15435874390) (lf 1531963) (lf 1531963)) (node (lf 1126021967331868874) (lf 82465519747080) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3440961) (lf 1071984265669754916) (lf 3440961) (lf 3440961))) (node (node (lf 1261056275651919880) (lf 126450682986548) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 55531042086981) (lf 1130525561656688652) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132901) (lf 972891874627551240) (lf 130307766132901) (lf 130307766132901)) (node (lf 3416479) (lf 7969876249829001691198) (lf 3416479) (lf 3416479))) (node (node (lf 2617548835) (lf 864793390150582330) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385855918090) (lf 1130534358689366042) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974899) (lf 7969669061156398088212) (lf 974899) (lf 974899)) (lf 112157300195339))) (node (node (node (lf 10000375941) (lf 8412634117704157593628) (lf 10000375941) (lf 10000375941)) (node (lf 3154468903) (lf 13690896460) (lf 3154468903) (lf 3154468903)) (node (lf 5704933445) (lf 16443572408) (lf 5704933445) (lf 5704933445)) (node (lf 3162383) (lf 1044949472826228758) (lf 3162383) (lf 3162383))) (node (node (lf 5436088337) (lf 1035922479141011500) (lf 5436088337) (lf 5436088337)) (node (lf 12953559197) (lf 1035953265735155812) (lf 12953559197) (lf 12953559197)) (node (lf 52232909938767) (lf 101165404733448) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244363) (lf 7969876236634862157862) (lf 3244363) (lf 3244363))) (node (node (lf 120409073885339) (lf 1035953265466703924) (lf 120409073885339) (lf 120409073885339)) (node (lf 56630687883331) (lf 1130507970007253012) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777095) (lf 7231790286609372577804) (lf 131407277777095) (lf 131407277777095)) (node (lf 837764092583575563) (lf 8191327260602071187536) (lf 837764092583575563) (lf 837764092583575563))) (node (node (lf 6778298403) (lf 981886979388653626) (lf 6778298403) (lf 6778298403)) (node (lf 44535388872717) (lf 138003608223776) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056371) (lf 1044925283435839508) (lf 2056371) (lf 2056371)) (lf 125353386082390))) (node (node (node (lf 598025) (lf 119857237147676) (lf 598025) (lf 598025)) (node (lf 12550856883) (lf 1117004865827848268) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882133) (lf 1130525565549002822) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227943) (lf 96768029392928) (lf 3227943) (lf 3227943))) (node (node (lf 14161240211) (lf 136350985551916) (lf 14161240211) (lf 14161240211)) (node (lf 105015844192414) (lf 137999849668616) (lf 105015844192414) (lf 105015844192414)) (node (lf 53332689952801) (lf 891803990382395400) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391845) (lf 118759605272664) (lf 3391845) (lf 3391845))) (node (node (lf 103914386186389) (lf 918834385313693750) (lf 103914386186389) (lf 103914386186389)) (node (lf 48933703852103) (lf 1130494776001740822) (lf 48933703852103) (lf 48933703852103)) (node (lf 136904835915977) (lf 738667307118886924) (lf 136904835915977) (lf 136904835915977)) (lf 425995)) (node (node (lf 88859811120685952352403462) (lf 8486421113790339317824) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465227) (lf 138000521805862) (lf 5436465227) (lf 5436465227)) (node (lf 136356019617974) (lf 7305793440084505690132) (lf 136356019617974) (lf 136356019617974)) (lf 15301640203))) (node (node (node (lf 112710479126669) (lf 819749695819005996) (lf 112710479126669) (lf 112710479126669)) (node (lf 105015777091735) (lf 1117015860944044116) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120901705) (lf 127552744161288) (lf 8120901705) (lf 8120901705)) (node (lf 3375413) (lf 127556502716448) (lf 3375413) (lf 3375413))) (node (node (lf 100615985488019) (lf 1116998268757737524) (lf 100615985488019) (lf 100615985488019)) (node (lf 5033730115) (lf 138004682096648) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 118759604551688) (lf 15504023779) (lf 15504023779)) (node (lf 3441009) (lf 127556503666756) (lf 3441009) (lf 3441009))) (node (node (lf 6375596055) (lf 12214517814) (lf 6375596055) (lf 6375596055)) (node (lf 128107668906181) (lf 138004279771158) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449960551) (lf 891813890684928012) (lf 7449960551) (lf 7449960551)) (lf 105562176667712)) (node (node (lf 90068884478223274941366282) (lf 1116998268758081600) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 1130507971483648042) (lf 16040714443) (lf 16040714443)) (node (lf 9445854496202495295672) (lf 101165136347158) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 819740897712701468))))) (node (node (node (node (node (lf 286739) (lf 1026906483658752028) (lf 286739) (lf 286739)) (node (lf 102266125508746) (lf 918844282260521032) (lf 102266125508746) (lf 102266125508746)) (node (lf 1712209) (lf 1130522265135022122) (lf 1712209) (lf 1712209)) (node (lf 2056381) (lf 6125057705276382412822) (lf 2056381) (lf 2056381))) (node (node (lf 112711552966797) (lf 100067101294636) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015642841239) (lf 15435874388) (lf 105015642841239) (lf 105015642841239)) (node (lf 16644776136) (lf 747678904554258440) (lf 16644776136) (lf 16644776136)) (node (lf 3522869) (lf 101166882258980) (lf 3522869) (lf 3522869))) (node (node (lf 819742003734659206) (lf 1026930672914726964) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15235326147) (lf 137998104789004) (lf 15235326147) (lf 15235326147)) (node (lf 1035953273856082082) (lf 891817184522125320) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391859) (lf 999907981276201030) (lf 3391859) (lf 3391859))) (node (node (lf 12819095703) (lf 8412724203990356328502) (lf 12819095703) (lf 12819095703)) (node (lf 1044953874296258756) (lf 1130496975293464602) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 61030076833871) (lf 8781541968785162420236) (lf 61030076833871) (lf 61030076833871)) (lf 109960223178824))) (node (node (node (lf 1335443) (lf 864776895999770652) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 9150611991234194735176) (lf 130304007577765) (lf 130304007577765)) (node (lf 941365585509941392) (lf 134704671359064) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3293443) (lf 882806692101259286) (lf 3293443) (lf 3293443))) (node (node (lf 1695883) (lf 112161729380396) (lf 1695883) (lf 1695883)) (node (lf 105015911276699) (lf 123159932829786) (lf 105015911276699) (lf 105015911276699)) (node (lf 745557) (lf 101165136265224) (lf 745557) (lf 745557)) (node (lf 3227973) (lf 127555161341990) (lf 3227973) (lf 3227973))) (node (node (lf 50031738724379) (lf 123151745466420) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840344261) (lf 134700106776596) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003056068993060733092) (lf 1071975465952673800) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 819740903416971292) (lf 7969885260326791331908) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 11208532131) (lf 918836584202731578) (lf 11208532131) (lf 11208532131)) (node (lf 120410416439491) (lf 16443113504) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023669) (lf 747678904554356756) (lf 2023669) (lf 2023669)) (lf 9328836692))) (node (node (node (lf 13221798021) (lf 1008892084881096732) (lf 13221798021) (lf 13221798021)) (node (lf 7449600047) (lf 8412697194487219961932) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 1130514569895690302) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326223) (lf 747682203089240090) (lf 3326223) (lf 3326223))) (node (node (lf 1204243) (lf 981879283881033772) (lf 1204243) (lf 1204243)) (node (lf 96111964126363120197550110) (lf 136354877866086) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025195679) (lf 108856349032456) (lf 123710025195679) (lf 123710025195679)) (node (lf 3342673) (lf 972874287944499242) (lf 3342673) (lf 3342673))) (node (node (lf 8043618172539877081226) (lf 16643981364) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 127007083520195) (lf 1130517865612050452) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143526599) (lf 8191020978444014092300) (lf 131407143526599) (lf 131407143526599)) (lf 1116987274916986924)) (node (node (lf 125905692565667) (lf 119859250413626) (lf 125905692565667) (lf 125905692565667)) (node (lf 130305886871693) (lf 134701986906148) (lf 130305886871693) (lf 130305886871693)) (node (lf 2040053) (lf 7969741118750436147220) (lf 2040053) (lf 2040053)) (lf 1026940568519524363))) (node (node (node (lf 1155211) (lf 136349911810076) (lf 1155211) (lf 1155211)) (node (lf 837769598262853778) (lf 125351037157460) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426882121) (lf 1130534361910591562) (lf 66526426882121) (lf 66526426882121)) (node (lf 3457321) (lf 101166210138144) (lf 3457321) (lf 3457321))) (node (node (lf 46732801187861) (lf 981884780365135924) (lf 46732801187861) (lf 46732801187861)) (node (lf 141300197744825) (lf 16845832200) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345490641) (lf 909820588183601160) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359079) (lf 127557845778520) (lf 3359079) (lf 3359079))) (node (node (lf 846763051944411276) (lf 981884780365381686) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 48933166948361) (lf 138001058545686) (lf 48933166948361) (lf 48933166948361)) (node (lf 136355080093896) (lf 1044926382410612748) (lf 136355080093896) (lf 136355080093896)) (lf 1008906381149601846)) (node (node (lf 126456052375686) (lf 1116998268757901376) (lf 126456052375686) (lf 126456052375686)) (node (lf 6375989323) (lf 1130512369261789222) (lf 6375989323) (lf 6375989323)) (node (lf 25233924184) (lf 7969885233938512265236) (lf 25233924184) (lf 25233924184)) (lf 868363)))) (node (node (node (node (lf 1106053) (lf 7084369465202851627036) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 1008916274136907848) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223433) (lf 16443179184) (lf 6510223433) (lf 6510223433)) (node (lf 2007277) (lf 7969732112650693017622) (lf 2007277) (lf 2007277))) (node (node (lf 7527046286980976582794) (lf 102266124582956) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 9076626847213796245654) (lf 119853881704534) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376087579) (lf 882786895388639240) (lf 6376087579) (lf 6376087579)) (node (lf 3440955) (lf 1071953479344177188) (lf 3440955) (lf 3440955))) (node (node (lf 2214780937) (lf 1008918473160097844) (lf 2214780937) (lf 2214780937)) (node (lf 14161633475) (lf 134701986709516) (lf 14161633475) (lf 14161633475)) (node (lf 195719848542244) (lf 936856480001851400) (lf 195719848542244) (lf 195719848542244)) (node (lf 3424633) (lf 999913478834339920) (lf 3424633) (lf 3424633))) (node (node (lf 4362346525) (lf 125356540198966) (lf 4362346525) (lf 4362346525)) (node (lf 50033081294923) (lf 1130511268944838682) (lf 50033081294923) (lf 50033081294923)) (node (lf 1958094) (lf 6051207677487115059220) (lf 1958094) (lf 1958094)) (lf 13422362631))) (node (node (node (lf 1089541) (lf 7527172387765978988572) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 136352864600136) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 134706147754094) (lf 5839167571) (lf 5839167571)) (node (lf 3482023) (lf 999900282413105174) (lf 3482023) (lf 3482023))) (node (node (lf 927828394321723526) (lf 1026915279752036396) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 9224227824150619963546) (lf 1117012562409242714) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794701) (lf 936831191234035720) (lf 794701) (lf 794701)) (node (lf 3293511) (lf 891813892429758502) (lf 3293511) (lf 3293511))) (node (node (lf 85232590957989897477251082) (lf 704564) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 918844288368394372) (lf 1103473178103300116) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 61029808136231) (lf 666609712812425228) (lf 61029808136231) (lf 61029808136231)) (node (lf 85771235803164) (lf 1044953873959813188) (lf 85771235803164) (lf 85771235803164))) (node (node (lf 11476983971) (lf 112162668904506) (lf 11476983971) (lf 11476983971)) (node (lf 981896882577490058) (lf 138001460477984) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007219) (lf 127553281196052) (lf 2007219) (lf 2007219)) (lf 126452897726548))) (node (node (node (lf 319495) (lf 1116978477548601372) (lf 319495) (lf 319495)) (node (lf 11879678096) (lf 8412724216084984234060) (lf 11879678096) (lf 11879678096)) (node (lf 52232641372183) (lf 1130534361105285182) (lf 52232641372183) (lf 52232641372183)) (node (lf 3490073) (lf 7674611231267590848538) (lf 3490073) (lf 3490073))) (node (node (lf 10134659219) (lf 1008900881645305900) (lf 10134659219) (lf 10134659219)) (node (lf 106115691405495) (lf 137998641561608) (lf 106115691405495) (lf 106115691405495)) (node (lf 123160269275294) (lf 747687700647411720) (lf 123160269275294) (lf 123160269275294)) (node (lf 3359063) (lf 127555698245674) (lf 3359063) (lf 3359063))) (node (node (lf 2214830107) (lf 7379562420672666271798) (lf 2214830107) (lf 2214830107)) (node (lf 1035937878814244998) (lf 138004279754772) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870068535266394278) (lf 6272568601973985820684) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 9060384820)) (node (node (lf 1026915284114751620) (lf 1035930175990972474) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886822541) (lf 1130514568150859812) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147447) (lf 936845489449074708) (lf 8121147447) (lf 8121147447)) (lf 14630871130))) (node (node (node (lf 1155085) (lf 900814488306352172) (lf 1155085) (lf 1155085)) (node (lf 169328347742228) (lf 704596) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526963769429) (lf 1130534362850115672) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260715) (lf 118759067680800) (lf 3260715) (lf 3260715))) (node (node (lf 10000416900) (lf 1008908577555300404) (lf 10000416900) (lf 10000416900)) (node (lf 869299194305118384) (lf 138002265882632) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140752589668568) (lf 15570698248) (lf 140752589668568) (lf 140752589668568)) (node (lf 3391851) (lf 891817192172601406) (lf 3391851) (lf 3391851))) (node (node (lf 2214846487) (lf 1116992771199762486) (lf 2214846487) (lf 2214846487)) (node (lf 119310502125765) (lf 1130512368188047382) (lf 119310502125765) (lf 119310502125765)) (node (lf 1630363545429098538) (lf 7674611223571009454092) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 102263910203450)) (node (node (lf 162730271342600) (lf 119859653066816) (lf 162730271342600) (lf 162730271342600)) (node (lf 7449862223) (lf 1130525563401519142) (lf 7449862223) (lf 7449862223)) (node (lf 141303956185305) (lf 1044949472692011028) (lf 141303956185305) (lf 141303956185305)) (lf 774704901304713244)))) (node (node (node (node (lf 1597573) (lf 8043600157037493141532) (lf 1597573) (lf 1597573)) (node (lf 164929764360204) (lf 1008916274136924232) (lf 164929764360204) (lf 164929764360204)) (node (lf 123709085573325) (lf 134703329181764) (lf 123709085573325) (lf 123709085573325)) (node (lf 17249018081) (lf 7674593214670058078230) (lf 17249018081) (lf 17249018081))) (node (node (lf 385035) (lf 900814489246040108) (lf 385035) (lf 385035)) (node (lf 16644513974) (lf 15033172054) (lf 16644513974) (lf 16644513974)) (node (lf 122610245066907) (lf 972858889278226440) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309887) (lf 972878685588357156) (lf 3309887) (lf 3309887))) (node (node (lf 5972959253) (lf 119852807913524) (lf 5972959253) (lf 5972959253)) (node (lf 46734412161093) (lf 1130512367516958732) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474425541) (lf 972886377069330440) (lf 128108474425541) (lf 128108474425541)) (node (lf 3539321) (lf 1071975470918910040) (lf 3539321) (lf 3539321))) (node (node (lf 6510092321) (lf 7527136375461634375738) (lf 6510092321) (lf 6510092321)) (node (lf 58829979607107) (lf 1130522264061280282) (lf 58829979607107) (lf 58829979607107)) (node (lf 24696963152) (lf 828744804740546580) (lf 24696963152) (lf 24696963152)) (lf 112155958018059))) (node (node (node (lf 1409392645) (lf 918820091528314908) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 1035940071327039564) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569923) (lf 138002266783818) (lf 14698569923) (lf 14698569923)) (node (lf 3244301) (lf 1044942875756363798) (lf 3244301) (lf 3244301))) (node (node (lf 5435957261) (lf 11543412780) (lf 5435957261) (lf 5435957261)) (node (lf 12685107373) (lf 126458870415456) (lf 12685107373) (lf 12685107373)) (node (lf 630813) (lf 1071939182068416520) (lf 630813) (lf 630813)) (node (lf 3457353) (lf 999900283486847014) (lf 3457353) (lf 3457353))) (node (node (lf 120407194837147) (lf 14630469684) (lf 120407194837147) (lf 120407194837147)) (node (lf 1026932878649892996) (lf 138000521658388) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108608643271) (lf 792714907673067532) (lf 128108608643271) (lf 128108608643271)) (node (lf 10469212171) (lf 8191327255104513048646) (lf 10469212171) (lf 10469212171))) (node (node (lf 15235113123) (lf 1035930175722389562) (lf 15235113123) (lf 15235113123)) (node (lf 5436448843) (lf 138002668584992) (lf 5436448843) (lf 5436448843)) (node (lf 2023603) (lf 7674584206371291693076) (lf 2023603) (lf 2023603)) (lf 119855827861590))) (node (node (node (lf 1630343) (lf 1035913683047989276) (lf 1630343) (lf 1630343)) (node (lf 3959857203) (lf 9150611993433217990732) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 1130514570432561222) (lf 1777753) (lf 1777753)) (node (lf 3178785) (lf 882806692369694746) (lf 3178785) (lf 3178785))) (node (node (lf 10403111059) (lf 126455380754476) (lf 10403111059) (lf 10403111059)) (node (lf 105565935583414) (lf 16844587016) (lf 105565935583414) (lf 105565935583414)) (node (lf 6510338081) (lf 127554354970632) (lf 6510338081) (lf 6510338081)) (node (lf 3342687) (lf 108864000622662) (lf 3342687) (lf 3342687))) (node (node (lf 2214830093) (lf 8043681236124437119030) (lf 2214830093) (lf 2214830093)) (node (lf 44535120453701) (lf 137998775877654) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870067985174806694) (lf 6125012663782550487052) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 123154362794036)) (node (node (lf 1368103) (lf 7527172407557188288576) (lf 1368103) (lf 1368103)) (node (lf 1062962225558880396) (lf 1130534359360454692) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16712130791) (lf 936849887495585812) (lf 16712130791) (lf 16712130791)) (lf 15033171979))) (node (node (node (lf 81000834017446539126980612) (lf 1116987273641361452) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015777091763) (lf 14630469716) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120901717) (lf 693631310173929480) (lf 8120901717) (lf 8120901717)) (node (lf 3440941) (lf 114361557975072) (lf 3440941) (lf 3440941))) (node (node (lf 5838659603) (lf 105558753935412) (lf 5838659603) (lf 5838659603)) (node (lf 1153027620096901296) (lf 138003608223752) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6913040483) (lf 108863999754248) (lf 6913040483) (lf 6913040483)) (node (lf 3285391) (lf 936856486981271620) (lf 3285391) (lf 3285391))) (node (node (lf 4228112411) (lf 1026920777310191670) (lf 4228112411) (lf 4228112411)) (node (lf 128107668906183) (lf 1130522263792844822) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906480301) (lf 972874285931233292) (lf 15906480301) (lf 15906480301)) (lf 102263910383674)) (node (node (lf 58827831877675) (lf 125357211287616) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040730831) (lf 134701986955306) (lf 16040730831) (lf 16040730831)) (node (lf 9445854497302812360888) (lf 738672804677025814) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 8412490002516081475612)))) (node (node (node (node (lf 1597575) (lf 837755298235498524) (lf 1597575) (lf 1597575)) (node (lf 95119232770189) (lf 981894677043822664) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556881) (lf 134703731834954) (lf 123709085556881) (lf 123709085556881)) (node (lf 3187075) (lf 891809493309505558) (lf 3187075) (lf 3187075))) (node (node (lf 1187975) (lf 918828887755554860) (lf 1187975) (lf 1187975)) (node (lf 34638576050203) (lf 868438) (lf 34638576050203) (lf 34638576050203)) (node (lf 1126021967331868826) (lf 738672804676943880) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3473729) (lf 828755801064947750) (lf 3473729) (lf 3473729))) (node (node (lf 1261056276323008520) (lf 7114227764) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 55531042021381) (lf 1130534357749841932) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108474179749) (lf 999913472794427400) (lf 128108474179749) (lf 128108474179749)) (node (lf 3383707) (lf 1044942878440718398) (lf 3383707) (lf 3383707))) (node (node (lf 2885984291) (lf 7527172404258653405242) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385788735498) (lf 134701180551200) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811091) (lf 1044917586854330388) (lf 811091) (lf 811091)) (lf 13690830855))) (node (node (node (lf 11074117765) (lf 918820093004709916) (lf 11074117765) (lf 11074117765)) (node (lf 4228243499) (lf 1008918473160179788) (lf 4228243499) (lf 4228243499)) (node (lf 5973385285) (lf 16846225592) (lf 5973385285) (lf 5973385285)) (node (lf 3211535) (lf 8191327228716233981974) (lf 3211535) (lf 3211535))) (node (node (lf 11879456909) (lf 94565114232876) (lf 11879456909) (lf 11879456909)) (node (lf 12684992669) (lf 126459138850916) (lf 12684992669) (lf 12684992669)) (node (lf 12913153249393756454942) (lf 90162369658888) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260747) (lf 7969885243834116915238) (lf 3260747) (lf 3260747))) (node (node (lf 6862900449933387776138) (lf 1117018059967332404) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 98530627489893313900199942) (lf 1103489670777962516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777063) (lf 7305577262904345001996) (lf 131407277777063) (lf 131407277777063)) (node (lf 94563637493771) (lf 1044953874765119568) (lf 94563637493771) (lf 94563637493771))) (node (node (lf 3557138469) (lf 12482953274) (lf 3557138469) (lf 3557138469)) (node (lf 114912724082885) (lf 16443572256) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859795) (lf 792724803814735892) (lf 1859795) (lf 1859795)) (lf 126452897726550))) (node (node (node (lf 106507) (lf 123155772080156) (lf 106507) (lf 106507)) (node (lf 12282388643) (lf 13691076684) (lf 12282388643) (lf 12282388643)) (node (lf 5973401685) (lf 1130534361642156102) (lf 5973401685) (lf 5973401685)) (node (lf 3260711) (lf 101166075904032) (lf 3260711) (lf 3260711))) (node (node (lf 1220629) (lf 864791188308672564) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 138000118136840) (lf 1581121) (lf 1581121)) (node (lf 6510288977) (lf 972868784883023880) (lf 6510288977) (lf 6510288977)) (node (lf 3424613) (lf 122058140155998) (lf 3424613) (lf 3424613))) (node (node (lf 103914386137229) (lf 8265060179407863906358) (lf 103914386137229) (lf 103914386137229)) (node (lf 44535120453641) (lf 1130496975025029142) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835899593) (lf 747674506507845644) (lf 136904835899593) (lf 136904835899593)) (lf 900819990092513334)) (node (node (lf 127005875298467) (lf 112163071557696) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465223) (lf 134702523793446) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 7674728321559367811092) (lf 2039929) (lf 2039929)) (lf 15436144742))) (node (node (node (lf 112711552868493) (lf 819749695953223724) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802505339063) (lf 15033172052) (lf 135802505339063) (lf 135802505339063)) (node (lf 136904298930377) (lf 675621309442588680) (lf 136904298930377) (lf 136904298930377)) (node (lf 3391797) (lf 127556636950560) (lf 3391797) (lf 3391797))) (node (node (lf 819742003734659206) (lf 12885426228) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 5033746499) (lf 1103463281961631756) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 122058139484168) (lf 15369789635) (lf 15369789635)) (node (lf 3457393) (lf 1071964475802632260) (lf 3457393) (lf 3457393))) (node (node (lf 6375858207) (lf 8486484158687564480566) (lf 6375858207) (lf 6375858207)) (node (lf 128107668971721) (lf 1130534358420930582) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449960527) (lf 127555697999884) (lf 7449960527) (lf 7449960527)) (lf 12885426187)) (node (node (lf 90068884532267570048622602) (lf 12885770304) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972615) (lf 1130511270018580522) (lf 14966972615) (lf 14966972615)) (node (lf 2056411) (lf 891795194289324054) (lf 2056411) (lf 2056411)) (lf 864776894657495068))))) (node (node (node (node (node (lf 548883) (lf 1035913683047710748) (lf 548883) (lf 548883)) (node (lf 837764100167843978) (lf 9150503904843137646664) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 53331750395977) (lf 1130525563669954602) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105589) (lf 792723704437309462) (lf 2105589) (lf 2105589))) (node (node (lf 6346382602072256233604) (lf 837764094328520748) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015642742935) (lf 136347495776340) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354476007624) (lf 96766955520008) (lf 136354476007624) (lf 136354476007624)) (node (lf 3359031) (lf 891809494249029668) (lf 3359031) (lf 3359031))) (node (node (lf 2214780949) (lf 13422362676) (lf 2214780949) (lf 2214780949)) (node (lf 13624729795) (lf 1130493675819008012) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 972881979022753800) (lf 1876069) (lf 1876069)) (node (lf 3252619) (lf 127556637884486) (lf 3252619) (lf 3252619))) (node (node (lf 14966579351) (lf 1008906379203444790) (lf 14966579351) (lf 14966579351)) (node (lf 1044953874766045382) (lf 138000521707546) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 13503516619794991923246) (lf 8781650055176219508748) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1008916276754251848))) (node (node (node (lf 1597587) (lf 8043645193033766928412) (lf 1597587) (lf 1597587)) (node (lf 103915728511117) (lf 125357748158536) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229322158224) (lf 138003608895582) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3318163) (lf 891813891356016662) (lf 3318163) (lf 3318163))) (node (node (lf 1302663) (lf 94563772039212) (lf 1302663) (lf 1302663)) (node (lf 105015911211163) (lf 125358956118106) (lf 105015911211163) (lf 105015911211163)) (node (lf 745549) (lf 882787994900283400) (lf 745549) (lf 745549)) (node (lf 3162439) (lf 1071953479478394918) (lf 3162439) (lf 3162439))) (node (node (lf 50031738740763) (lf 125351037157428) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907571875973) (lf 137998641659924) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074083391570215076) (lf 130857453862920) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 837755301926486044) (lf 1044943978355015748) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 11476967587) (lf 8265060181606887161914) (lf 11476967587) (lf 11476967587)) (node (lf 8043708269824413548682) (lf 16845766688) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056437) (lf 101165002129428) (lf 2056437) (lf 2056437)) (lf 119852807913483))) (node (node (node (lf 1105927) (lf 1026906483659014172) (lf 1105927) (lf 1105927)) (node (lf 106114751766673) (lf 981896876067078220) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232775720983) (lf 1130517868430622782) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227927) (lf 828753601236353050) (lf 3227927) (lf 3227927))) (node (node (lf 1812111379) (lf 9150566939844758159404) (lf 1812111379) (lf 1812111379)) (node (lf 11732417495893935505438) (lf 16643981418) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123160269373646) (lf 118753161641992) (lf 123160269373646) (lf 123160269373646)) (node (lf 3473749) (lf 127555161374762) (lf 3473749) (lf 3473749))) (node (node (lf 1286173) (lf 8043618185729653817398) (lf 1286173) (lf 1286173)) (node (lf 127007486189767) (lf 1103500665894404116) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805726941383) (lf 1044916486805815308) (lf 135805726941383) (lf 135805726941383)) (lf 11543085067)) (node (node (lf 125905692565637) (lf 9150593969139103825978) (lf 125905692565637) (lf 125905692565637)) (node (lf 130306155323589) (lf 138000521789476) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007269) (lf 8191102047635353419796) (lf 2007269) (lf 2007269)) (lf 119856096428122))) (node (node (node (lf 1269899) (lf 819749693805723692) (lf 1269899) (lf 1269899)) (node (lf 169328347856932) (lf 126450683002964) (lf 169328347856932) (lf 169328347856932)) (node (lf 5973401673) (lf 1130525566220091472) (lf 5973401673) (lf 5973401673)) (node (lf 3522857) (lf 972868784883023904) (lf 3522857) (lf 3522857))) (node (node (lf 85771907383428) (lf 1026920777309929524) (lf 85771907383428) (lf 85771907383428)) (node (lf 141300197744817) (lf 138001460477960) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345441489) (lf 12349472776) (lf 141302345441489) (lf 141302345441489)) (node (lf 3424615) (lf 1071975470382039128) (lf 3424615) (lf 3424615))) (node (node (lf 103364630315148) (lf 1008906378532257846) (lf 103364630315148) (lf 103364630315148)) (node (lf 48933703852041) (lf 1130507970141470742) (lf 48933703852041) (lf 48933703852041)) (node (lf 136355080077512) (lf 7231889365801174908940) (lf 136355080077512) (lf 136355080077512)) (lf 918836583665713163)) (node (node (lf 1035927981061849222) (lf 12885590080) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731147) (lf 1130514568285077542) (lf 7449731147) (lf 7449731147)) (node (lf 136905775456473) (lf 8191246162823429537812) (lf 136905775456473) (lf 136905775456473)) (lf 1138794)))) (node (node (node (node (lf 1138821) (lf 7527091322972686172188) (lf 1138821) (lf 1138821)) (node (lf 164929764409380) (lf 109958277005384) (lf 164929764409380) (lf 164929764409380)) (node (lf 5436416017) (lf 16845832368) (lf 5436416017) (lf 5436416017)) (node (lf 2007229) (lf 1044925283570057238) (lf 2007229) (lf 2007229))) (node (node (lf 7527046286980775231620) (lf 864785692092792876) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076653868811560468630) (lf 1117012562409111638) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6107521051) (lf 891794094777597960) (lf 6107521051) (lf 6107521051)) (node (lf 3211583) (lf 855785095276511268) (lf 3211583) (lf 3211583))) (node (node (lf 5972959255) (lf 1117004865827602484) (lf 5972959255) (lf 5972959255)) (node (lf 15235375299) (lf 138000521592844) (lf 15235375299) (lf 15235375299)) (node (lf 1603336999258325028) (lf 972885277557686280) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3449251) (lf 127557308973136) (lf 3449251) (lf 3449251))) (node (node (lf 6509830173) (lf 126456051843126) (lf 6509830173) (lf 6509830173)) (node (lf 50032947060803) (lf 1130512368456482842) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040902862) (lf 6124994653782087483412) (lf 16040902862) (lf 16040902862)) (lf 13422362635))) (node (node (node (lf 872488965) (lf 900805693018800156) (lf 872488965) (lf 872488965)) (node (lf 6936768500368374268044) (lf 981896874993287244) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107603027) (lf 138004682637422) (lf 6107603027) (lf 6107603027)) (node (lf 3514795) (lf 127555698081814) (lf 3514795) (lf 3514795))) (node (node (lf 1187857) (lf 1035922479140995116) (lf 1187857) (lf 1187857)) (node (lf 9224218816401005428890) (lf 14630600794) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 794653) (lf 972859988789870600) (lf 794653) (lf 794653)) (node (lf 3342663) (lf 909828290939273254) (lf 3342663) (lf 3342663))) (node (node (lf 85232590957989897410068490) (lf 1008926169741606964) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8412634141899923931268) (lf 1130494775867523092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13208400242012121219142) (lf 6051198665889813790732) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 981870490002604060) (lf 7969930297422576746566) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 12013854883) (lf 102260353433658) (lf 12013854883) (lf 12013854883)) (node (lf 981897982089117834) (lf 138001863180320) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056439) (lf 792723704303091732) (lf 2056439) (lf 2056439)) (lf 7114227723))) (node (node (node (lf 581639) (lf 10469670940) (lf 581639) (lf 581639)) (node (lf 12886352016) (lf 1008918473831350348) (lf 12886352016) (lf 12886352016)) (node (lf 65426780905495) (lf 1130512371275055172) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195163) (lf 7969759136447480545306) (lf 3195163) (lf 3195163))) (node (node (lf 10403094675) (lf 123156845821996) (lf 10403094675) (lf 10403094675)) (node (lf 106115691405471) (lf 134700240912392) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610177917086) (lf 96768029392904) (lf 122610177917086) (lf 122610177917086)) (node (lf 3359067) (lf 7969903260431649685546) (lf 3359067) (lf 3359067))) (node (node (lf 15944730714125) (lf 864791189650931766) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035941177416278150) (lf 1130534358286712852) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8781695141208057757862) (lf 7305586270103599759372) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 5637570571)) (node (node (lf 125355399856260) (lf 126456320278586) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062963875027697860) (lf 1130517866685792292) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7986798679) (lf 972874286468104212) (lf 7986798679) (lf 7986798679)) (lf 1026943869403299936))) (node (node (node (lf 42334217805837) (lf 94563637559340) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 1008926169741606996) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 1130534363252768862) (lf 6510288981) (lf 6510288981)) (node (lf 3309867) (lf 15570698272) (lf 3309867) (lf 3309867))) (node (node (lf 85771907383428) (lf 1116994970222805044) (lf 85771907383428) (lf 85771907383428)) (node (lf 1153027620231151800) (lf 138002668584968) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668560) (lf 130853695766536) (lf 140752589668560) (lf 140752589668560)) (node (lf 3441003) (lf 127556101013566) (lf 3441003) (lf 3441003))) (node (node (lf 4228128799) (lf 12214501430) (lf 4228128799) (lf 4228128799)) (node (lf 128106595147973) (lf 1130514567211335702) (lf 128106595147973) (lf 128106595147973)) (node (lf 1630361895557480490) (lf 8191120057635816423436) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 981886982408585274)) (node (node (lf 19864535048) (lf 9150593972437638709312) (lf 19864535048) (lf 19864535048)) (node (lf 14027448523) (lf 134705745018918) (lf 14027448523) (lf 14027448523)) (node (lf 141303956185273) (lf 1044953870738587668) (lf 141303956185273) (lf 141303956185273)) (lf 7527046286976412385308)))) (node (node (node (node (lf 1138823) (lf 819740901202378780) (lf 1138823) (lf 1138823)) (node (lf 97318390292645) (lf 109958277021768) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573321) (lf 138001864065092) (lf 123709085573321) (lf 123709085573321)) (node (lf 17249018049) (lf 7969741119849947774998) (lf 17249018049) (lf 17249018049))) (node (node (lf 385031) (lf 900814490588217388) (lf 385031) (lf 385031)) (node (lf 136352328261814) (lf 1035953265466703958) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245001371) (lf 999880487445102600) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 127555698196516) (lf 3350935) (lf 3350935))) (node (node (lf 5972860937) (lf 123151745450036) (lf 5972860937) (lf 5972860937)) (node (lf 55530505183301) (lf 1130514566540247052) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474425509) (lf 999907975236206600) (lf 128108474425509) (lf 128108474425509)) (node (lf 3187075) (lf 130857454469230) (lf 3187075) (lf 3187075))) (node (node (lf 87046201075363972919820304) (lf 864793388674187322) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 99739700883462732043010058) (lf 1130525562596212762) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3014736) (lf 7305586274501646270484) (lf 3014736) (lf 3014736)) (lf 981896874993221643))) (node (node (node (lf 2483134469) (lf 8043699236229295472668) (lf 2483134469) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 112157300260940) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569875) (lf 138002669437008) (lf 14698569875) (lf 14698569875)) (node (lf 3293453) (lf 7969930271034297679894) (lf 3293453) (lf 3293453))) (node (node (lf 2214731785) (lf 1008900880974135340) (lf 2214731785) (lf 2214731785)) (node (lf 12685107357) (lf 15033253984) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 84664543035400) (lf 1826911) (lf 1826911)) (node (lf 3162443) (lf 127555698212902) (lf 3162443) (lf 3162443))) (node (node (lf 102814874558611) (lf 1117015860944044084) (lf 102814874558611) (lf 102814874558611)) (node (lf 1630279) (lf 134702523645972) (lf 1630279) (lf 1630279)) (node (lf 128108608643239) (lf 828743704692031500) (lf 128108608643239) (lf 128108608643239)) (node (lf 94561490010123) (lf 1044953874094030918) (lf 94561490010123) (lf 94561490010123))) (node (node (lf 8338730055520019054755) (lf 1116994970223018042) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921869) (lf 134704670638112) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056419) (lf 7969732111551181389844) (lf 2056419) (lf 2056419)) (lf 123154362794070))) (node (node (node (lf 4899020805) (lf 10469687324) (lf 4899020805) (lf 4899020805)) (node (lf 3557187603) (lf 125358016593996) (lf 3557187603) (lf 3557187603)) (node (lf 53332287348821) (lf 1130517868967493702) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277089) (lf 891813891624452122) (lf 3277089) (lf 3277089))) (node (node (lf 12013723795) (lf 1116987273641803820) (lf 12013723795) (lf 12013723795)) (node (lf 105565935583390) (lf 134701180551176) (lf 105565935583390) (lf 105565935583390)) (node (lf 53332690018385) (lf 101166210138120) (lf 53332690018385) (lf 53332690018385)) (node (lf 3514795) (lf 111063023878218) (lf 3514795) (lf 3514795))) (node (node (lf 1946329101) (lf 109963377180726) (lf 1946329101) (lf 1946329101)) (node (lf 48933166964805) (lf 1103472078725873686) (lf 48933166964805) (lf 48933166964805)) (node (lf 136904835916005) (lf 6272586616372495335436) (lf 136904835916005) (lf 136904835916005)) (lf 425991)) (node (node (lf 3691372583) (lf 109964048269376) (lf 3691372583) (lf 3691372583)) (node (lf 1062963875027648652) (lf 1130496976098770982) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16712130743) (lf 972878684514615316) (lf 16712130743) (lf 16712130743)) (lf 1117018060974129252))) (node (node (node (lf 86321394720901) (lf 11543150636) (lf 86321394720901) (lf 86321394720901)) (node (lf 101717107957927) (lf 1026943867054456916) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288969) (lf 76967961526280) (lf 6510288969) (lf 6510288969)) (node (lf 3457325) (lf 118759604551712) (lf 3457325) (lf 3457325))) (node (node (lf 5838921751) (lf 1026926274868150324) (lf 5838921751) (lf 5838921751)) (node (lf 1597507) (lf 16443572232) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 111063023042568) (lf 7181475939) (lf 7181475939)) (node (lf 3375473) (lf 972885284000301124) (lf 3375473) (lf 3375473))) (node (node (lf 6375596059) (lf 1035927976699150390) (lf 6375596059) (lf 6375596059)) (node (lf 119311039013061) (lf 1130525562327777302) (lf 119311039013061) (lf 119311039013061)) (node (lf 130307430383788) (lf 127555161128972) (lf 130307430383788) (lf 130307430383788)) (lf 12482723851)) (node (node (lf 58827831894059) (lf 1035933474525855808) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893198023) (lf 138000521838634) (lf 13893198023) (lf 13893198023)) (node (lf 9445854497302812229816) (lf 747680004065984534) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 9150359765465805717532)))) (node (node (node (node (lf 1204363) (lf 837755298369716252) (lf 1204363) (lf 1204363)) (node (lf 130303739125901) (lf 119860189937736) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085524113) (lf 138002266718282) (lf 123709085524113) (lf 123709085524113)) (node (lf 3195139) (lf 936845489583292438) (lf 3195139) (lf 3195139))) (node (node (lf 1302673) (lf 8043699245025388494892) (lf 1302673) (lf 1302673)) (node (lf 1414164371814629402) (lf 8412724223781565628506) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1126021967331803290) (lf 747680004065902600) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3522881) (lf 101166882275366) (lf 3522881) (lf 3522881))) (node (node (lf 1269787) (lf 136347495596084) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 1103464382010146836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307497435301) (lf 127557308121096) (lf 130307497435301) (lf 130307497435301)) (node (lf 774704900767711243) (lf 7969885257028256448574) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 2886000675) (lf 900822185693216826) (lf 2886000675) (lf 2886000675)) (node (lf 113813212455107) (lf 137999715434528) (lf 113813212455107) (lf 113813212455107)) (node (lf 811059) (lf 6051225691885624573972) (lf 811059) (lf 811059)) (lf 13690830859))) (node (node (node (lf 13221601413) (lf 112160655638556) (lf 13221601413) (lf 13221601413)) (node (lf 7449468971) (lf 112157300277324) (lf 7449468971) (lf 7449468971)) (node (lf 5973385237) (lf 138004682702958) (lf 5973385237) (lf 5973385237)) (node (lf 3244303) (lf 1044953870872805398) (lf 3244303) (lf 3244303))) (node (node (lf 14026940557) (lf 11543429164) (lf 14026940557) (lf 14026940557)) (node (lf 1564735) (lf 15301689444) (lf 1564735) (lf 1564735)) (node (lf 12913153249393488019486) (lf 91262015504392) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3342667) (lf 8191327237512327004198) (lf 3342667) (lf 3342667))) (node (node (lf 8043492070650799079562) (lf 15301640244) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 98531217785703672605851654) (lf 1130511268542185492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288199) (lf 7453151215494289850380) (lf 135805324288199) (lf 135805324288199)) (node (lf 94567060389932) (lf 1044957173836922968) (lf 94567060389932) (lf 94567060389932))) (node (node (lf 6778363941) (lf 8265123232001670463546) (lf 6778363941) (lf 6778363941)) (node (lf 130306155323595) (lf 138004682096672) (lf 130306155323595) (lf 130306155323595)) (node (lf 1859763) (lf 828753600833699860) (lf 1859763) (lf 1859763)) (lf 136348502523990))) (node (node (node (lf 221195) (lf 125354795368476) (lf 221195) (lf 221195)) (node (lf 12282388627) (lf 136353133035596) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348809) (lf 1130517869235929162) (lf 53332287348809) (lf 53332287348809)) (node (lf 3309863) (lf 972867685371379744) (lf 3309863) (lf 3309863))) (node (node (lf 3557007381) (lf 918834384642424884) (lf 3557007381) (lf 3557007381)) (node (lf 21475369022) (lf 16443113480) (lf 21475369022) (lf 21475369022)) (node (lf 6510288929) (lf 999890383049900040) (lf 6510288929) (lf 6510288929)) (node (lf 3457381) (lf 15570763952) (lf 3457381) (lf 3457381))) (node (node (lf 86321998758028) (lf 918834386655871030) (lf 86321998758028) (lf 86321998758028)) (node (lf 48933166964745) (lf 134701986791446) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355080093924) (lf 1044925282898968588) (lf 136355080093924) (lf 136355080093924)) (lf 100064618512438)) (node (node (lf 100066766635142) (lf 981890277923520576) (lf 100066766635142) (lf 100066766635142)) (node (lf 6376005711) (lf 138001058676774) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161176) (lf 7969876226739257507860) (lf 206716307161176) (lf 206716307161176)) (lf 15435874315))) (node (node (node (lf 95118293049477) (lf 8043600165833586163756) (lf 95118293049477) (lf 95118293049477)) (node (lf 101717107859607) (lf 1035953265466703956) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354476007624) (lf 693635708220506120) (lf 136354476007624) (lf 136354476007624)) (node (lf 3424565) (lf 999917870841004064) (lf 3424565) (lf 3424565))) (node (node (lf 86871553228934) (lf 918844280247222324) (lf 86871553228934) (lf 86871553228934)) (node (lf 13356277955) (lf 1130484879725854732) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 15570763784) (lf 15369789603) (lf 15369789603)) (node (lf 3482023) (lf 909835988728627270) (lf 3482023) (lf 3482023))) (node (node (lf 10671579287) (lf 981884781439172662) (lf 10671579287) (lf 10671579287)) (node (lf 8560262142083443769540) (lf 137999044313114) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449960495) (lf 7305793435686459179020) (lf 7449960495) (lf 7449960495)) (lf 918844280247222283)) (node (node (lf 90068884532267569981440010) (lf 136352327729216) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 1130512369530224682) (lf 16040714439) (lf 16040714439)) (node (lf 2056379) (lf 972859988789952534) (lf 2056379) (lf 2056379)) (lf 918820090991247388))))))
set_option maxRecDepth 524288 in
private def p27557 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f8c30285fd0bfe26441618aaf0fce1f945bf81d316aa09c45d081e51f721bf40ef852b17462e7c01280290332250c0de8143028a23640fd81670156021433483af0b1a297438c8bb3177e0e342c3c6f30b0d2e264a180e51511195614f8f5b0bfa17fc5c4806703a640c406781431f3a051c0b481830caa264407b8a9c8cab2c045aa8b7715a201740598049153a40e44c885fd05862abc25c84bb0caa065a5cacb9516aa04645684b958222043c56a4b7596ea2ee40868af29713412c5a88ad302222e245ca8b990be20a52825c051019a0402824c58d16f918be31786c8853f0a7c7ad50478bfe0b8c16a429f853e2642822c0670bfa17fc0a281410c0a009400880cf0392088c0b3468986e6109214fc259053e1a2438e867b128609a40718a888e1b1c3c38650438c860262820cb8b03a62d9a81fc25504d140f61d78c44a0730b7481c8f5a933717fc81c899aa0770b8c5c4503993220b044fe503784aa099a81acc4507ce3132819c0670bfe08120e9c17f03a540c603385fd0bfe033c0ac8142a05f04340848b26a05b0fd42c6502b970a15a45c84f599eb22b4a814c4010b193ef61fa80ac961f012c6038bff161e05ec7de5027a03e0b6a812c5ff030a09ec16d5023819e3eea7d5c09f01463eaa810d02120462bfc0a48b02a04705440a58b22a0432c9c5bf814f16092cae595810716b13ece02881851f65407e055858ca007400c5a8816b16a940760b48ba302d605b45c281d316b93f0e0fd80991f8619a280dc189099d40662fe8c011f022ffa80bc5fd0756401c1d8802f00e540560cf852d03b5404e5ae8b3102122b72808c18504f6403e0288102a01b17f45768f8115d53f6602580991fb203e2805c71d0d11402605582daa00f17f40358f8107562c541e08c56a00b099c7cc85e0a00705b40b98b7e8cfb19f4133500197ce14b462a4fff8e3218ca7fec5fd17062e442968f81171d3fee2bd8aae9ff300f40434ff78e3219a27fac3fd1fbd3fce0b5814b013201cc7f8c63b0e2e18c27f7c5ff139d3dae1f78f6a9fdb0f9c1f58c548c531abc04c86290c893fae31f80989fd3026419f863f1fcf1c1c3554fe5809a013c5f24f6b80ca17f47b54fe385fa3f8622683429fbf17f42674fdd8a5a0cfa7edc02504113f2e2fe83e707d63f1e60f8f8118353ede2b482fd09220e720e9c06703a53ebe7c08c5a961f03140648fbb17091fce7d78c0f1f8e3edc02986050bfe17f413c82db03be028c0558189030200a40d28163075e2e9c5c38b0f178e2fdc6138c1f0296124410687f29f5f014c7d781a51f953f6632387070c7d3f5e0b9817716ed3f562b48b6e9fa7017c0308b849fa300f40e44faf9f5e014c7e5cfcb03bd3ef622680f89f5f181430180651f7208c461f85fd002600a47e8809f015605a40c4808b010e0ebc1d8814717ee00947dd80611f7a2e1c6138c1f01920fb4248856907363ebc09546538dea194a7e8c5ff05b63f2e13c8c0e9f7b17fc7de82db04f20a1c5b24fbd830a2d827dcc5ff1fa130fe30286030bfe3ef47dc80651f963f3461f82311fa306b41044c3f9f9a30fc7e7c5ff05c609e416a4fcd9f962f545f981e915f53f2e7dc8fbd044630ba7dccbbf1f7206145be810d15f53ee67de8fc70bfe3ee416b4fc98e32193a7e3c6050c0617fc11a82391f8b01a40d382088d4f0fe426746238e2e1a9a30ec3dd009e05dc04c863b0c7e187431186c10d56104425c833c9f871c6431e4fbd9f7a30fa7d7c6530dea1af232ac0991f5e19527e0c5ff0bfa3efe03381409f5b3eb40a5806516393e962dd85af00a2014c1468fa49f7b17fc61782e305ae027c1244fbb83023e727dcc2e3187d3ede2ff8fb580d208127b5c3c10755197e0358f6a8c4f189c32f46ed8e361bb27d9c27b01f93ec605e824c83a717fc2fe8fb08397072c00981d29f6303540a24faf8e2e18ea7d6c1470292052c5a78b1d1f5700ec0434fa98bfa0fa41f28fa798ba3e046324fa58bfe029c16d4fa380a61bf60d281de8c5b18b437e4fa180aa0bfc1a64f9f802a00a40e44f9d8bfe17f479cc06702891c4e1fe84ce83633ce434441af835e06c42e1462f8c5e1c4a7cdc2691f331c2c7cbc71b0cf918ae386862b0d360b7a7cac5d70b8a185c14885f69f273dc401546878e3a1a1a79cc71d0cf5232e46584ab1159117e22f83391e713e4607b82728c9b18bc3264f8f80b6119c65746cf8e3a1b3a366c71d0d993e362ff82ab055a0984101467f8e1e19fa7c5c025004e1412214c07b02c5108621080a108513e26008802706593e1e0d481a71ef93e167be8f8380d2069c1014f8180d60fdc18383ae8bf718542fd4f7f81ce00940e742af8bfe0ad41574f7d8bfe0aba7bdc2b90c253de61ad8d189eef01541a44f758a6a14fc2e14f73814a02a40154f71835206ac2e14f6f80aa0fdc1a44f6d80d62bd47b5c3f9075d3da602a85f30baa0d427b3c5f109113d9620080ac9ec7034c21c4f618baa17e27afc02701dd3d762e285fa9eb717fc4e844e589ca184a7accaed09222bd2264c06b06023d62263c4c90156131a7acc3bd07de0e9a7abc5750b7216ac7aac2bd0c253d4e15d86129ea317842868f4f8e161b6e38d86da9e9b15d43094f4b8b8216cc0bf818105153d260698f4781b605827a2c417083e02b27a1c5cb08d2178a7a0c5cd0bc5) (q (ReplayFast.packedGroup 6 0x17fc846908b139d42365be85fd0b6e16bc2ff81ff139a19a42aa87191f0218f45b783e70131422e2fe85b70b5e2df42aa85691f022dba843c0a30bfe06640cf820916b941d62dd85af01e6043483a9087057e0a3c84546438bfa0f9c1f586429fc33f8404c508b83ae2dfc0f482710bfe2e9c590829d1295421e0869087175942262b48bfaa10f043404f8bab20ce2e9a842c18917591c1638d87050b4542060cf829d20fb082c0fc507386e2109a7fcc2ff06592e2602080e6964f0a741624b23805e2c8a2c8c52b0b212c8e0a5807083cf302c82b8bd483af075c0f3907503ce060c055905920fa1ee48398b228f731804030805d00c62e8c5858c0120323dac22684ef1806136c3dc4b23a0b2079c591810d17452c8e0f3818103a605a405180490bfa17fc5c48b23021a2eb48408b27047a00bc0678099028618ec0a387170c6201c4105820d1ff22e7a5c4c0b11711420e11e8c12a1032c148188b2697133d6c05580b701722ed45828f6b17122eca7fcc1a51ff2072283ec1e7030641ee0868bbaa0ef02ac1f183e718b631bc2a4c5490b2141d60868ba0978709146054b898ad22e225bdc10d1765079e0eb8f5b030606040e9816900922d6c5aa8b6716ee416405b907916ba018411e80990c7e1c1c3558bc304de079c5b7856916fa0e445bd41e78156029c05180490bfa3e041d78b6d00520bdc18081e716d614ac822c359067d2f1e29581e09787074c5b081d303062ddc83c818116ce075c5ad905916ba08f45aa80b702d2012403080990c821bd43498169013e2c06164858585ba093a1c8c0ab0a7a16420ebcf5b030606040e98169014601242fe85bb0b5e17fc0ea828f03ae16145aa8b6716ee02dc1209079178641ec83e8099160218ec31e802f0e2e1c64318861f03d22d6482b8b5d033e0e440a1814700e207d44a54bc383a62d842c2c585021a2e9a32ec3ed1f51190e5d98f811761161604f824f03d219740eb818302d202ac05180490bfe0b745e382410b0a41145e18bd120ca0824583819900ba190a822c18320ae301c82b81690156027c126858d0446302c58583ed00ba41da7f0c6410dea1a4a590cba320ae2e7a32ec09f016e02c45cf90451609161612081d71eb6060c0b480ab009241d42c241d79eb6060c0c081690156028c02485fd0cba09c45d68c4903d2075c0ec80b718262f2482b8bfb00c2163462683ed0ad20264622863f1f020ebc3838c4305ee1aac7f0465d8302074c32e81d303062ddc83c818116ce09045aa80b71eb605a405580a3009217f42ff907b013218ec38b863120fa2c040178b231642033c0a1814700e601c41d8820b075640cc5b78b5d0ad2412283fc2dd041609221c8c1d316aa02ac05185fd004e031406783af00162c845b7839102a201ca83ec1d316aa40c40898b20a0f7018402e8b5d20ca2c0283cc5fd07ca0fa45b78f8116d92f1e0c086d3821a2eb232ecc1304e22d822c2c23b033e0184320865d0132076c29585850b223ea463741018b7616bc089810d16722d94066805101fe04040c282888d2b17fc5e38fc517ed1a46066906e8c870b2434886950e0e1b4c32d864303b6026429583ed0b1e3ea283bc0990c8241d637a86930591415e0d39056a0e70fb42c68fa8a0e30144080506f80a2061c07f506d81c2037c47546a58e0e1a927d9c0cd1f6541ae14e82caa0d31a5c357506785c6093a832c0650bfe08641025063819a03b2830cf99206d417e7f88098843b00f410e81a70391417631e8098a0b72fdc14e8c12a0b301a47dc50578bfe01a410b820696470424591505585c60a3a829c27905e12dd65ca8b74a0a30a74094504f853a07e2826c58d185d40e603081f88cfb1c6c33e414180ce18142fe85ff0492027c05e8141205f3e7406781669ff3019c30285fd0bfe0044020803d02ce050a7cdc69f0bca1a8438a4f5b8bfa2ee655784a515112e262c68bbe8d171c6c3454b2b9f3a033c0e9902f16422c8e0898b549337027c12747e784aa3e6a3f1c5f105311bf6362866f8d2e18e232ac05507e20bfc1a44637808203b2312c66f0da618da2d3c0bd044609221c6c065017a088c7fc429f8c0a195414f816110c62e2459142c389a2131a14fc29f1eb619541c682c31321161e337800b0da61892161c1d300ce1f8c2fe82c30fca169c59580ab03062ddc3f38b5b03ca3ee437e81df0a562d745ac80290332250c0de83af03f62dbc33483e50b1a1c642c38b7c8fcf074c2d38b2b013e019c30086052072266c15f82f10bfa17fc5dc814302ce1f9c30086052072266c15f82f1208b088c1264bb9813e074c5908067002204c43f3886302a22c0411180869657074c2d386010c0a40e44cd82bf05e21f8c7ce802503be2d6c82287e796b207a456845a78c02181481c899b057e0bc43f182710b4e3e7401281df0c0a019c2fe85ff0282059c5578943208a2f040de88d9010a129c52e45a784e2019c3f186050bfa17fc2d3816710c6050c01281df165e054458445a7830602ac04f827103a6019c3f185fd0bfe169c4318143004a077c5c48b2e8b4f09c42d38107165d169e3f181e50dfa250c2d388d9037a2caa2d3c7e30dfa09c412c80850b4e2afc0e0826703d61bce34086658dfe19922d3ca5d0b4e16dc30185230ab2150c515842508122a74633844d18ad0e3632a829f1eb6) (ReplayFast.packedGroup 6 0x428414e82c5025e41340038005162607e4105808721360d7458c50a1828e13540eb800120b23f4c81e81690092407c5e180990c761c5c360809f0146300c5d1835d02962c2c01d80890762063c208509f8762104283ec19d20f941360a58ba3173e067410681f89627000482c901f178640f47ee81d71fa605a404f80a7008600ec585907f16250b160009059178605a404f80a7034a0b1226ac1d7000241647e9903d02d2012480f8bc30132190437a86d1209a423c84f8c011746421c26a8c06a13f407c826908f03ae000482c8fd3207a05a40248bc3013218f438c8669053a42840fc820b213d428680f904d211e0a740eb800120b23f4c81e816900922f0c04c86410dea1a4c7ee809f014e066482c8bc3058b077c13785850589427e7ee909d813e093284dc1d7000241647e9903d02d2012480f8bc30132190437a86930c7e1c1c3558fdd013e029c19f852b21330794124826f05ba0b1283fc0490132190437a86930c7e1c1c355863d0e3219a41ac82f9067e14ac0f081e5033209bc0fc907f0589425e16e8248a12b004c0f050938bfa17fc4e289bd092242462268b6ea11f000482c81d7211b3d6c8158b9aa11715a41ce5087800241640c39075821a2d72839c5fd0922216a5e1c23d1785413681e901f03ae000482c8fd302d202ac05380a3009217f41d583af077a3dac1d8904d18162ff412290450131413681e81d7000241647e98169014e012411e8099208a2e34589802f1fe62eba822c63f0e0e1aac17b802900920d645e3833ea07b407c1f583e918de061c80bcbbf021a2df27f6cfcf16c93f760008fdd18261fcc1c88c2a9fbb02ac7ee8fcb209931462b48c50872b08f414e8007001204bc1ca81fe9fbb075c00090591fa62fdc11e81690092026432086f50d26075c5c3800102d202ac05380a3174e3f746138187021a2d827eed05917ee08f414e85fd0bfe2714165849104de307c1d7802903bd3ea67c08c6098a3123c4e14bd5800241645fd81d71fa602ac05180490bfa00c40ce800b03f60bdc2b4903c97a33fb462e83e318c92d46624818716cd0006055858d000126fe615853b1835187614e89be80032d440c2800100af015c121824517c1015e5f982411899000683a8b51030a421c05185ff00ae2fcc5df8c4d18de00046058209034e07a45ea400183ae2e6c02f816900923ea404c863d0e3219a432780ab013e028c2fe829d033e07e41058fad025204b40038001092231947c083ab075e31741d883011fe6314c58e83591ed618746344057a0ea2d440c2908703ae17f402b8bed18922e5c5e88c07053a31441f383eb1f5f3ebc6304c5197a2301c0cf81d7172e017c0b480ab014601242fe80990c7a18fc38c87070cd21aac0ff856918c23e041d78c5b05ee0c04296904518a12f4605185ff041205360d381e917a1015e0a6805717c72f6c591c1e90d29015e0a681d700ae2e1a0a6c3ed20ea075c0b480ab014601242fe814d1eb62e0c5918fd3170a40ac04c85691f020ebc31f8ffd171e0bdc1808707171a1aac8224b2383ae064e82b81e91701053602b814d174207a4590414d87da41d40b4804900be026431f87070d56015c0a686410dea1b4431d87170c62075c05185ff03262f8c7ee849118020814832820b16462c5a7eec1690156027c25e84d109b2136c7ee8bff180a41cc6014fdd83ae18142fe906520ae058c42d814b03d22c1a5f1c6050bfa2f9c5eb849120ca058c584814b10b5064e1f6907502d2012402f80990c7e1c1c3558057029a190437a86d10b6e16bc19b855503262f9c26ac49109aa12f20c9c3ed02d2012402f80990c761c5c31880a30bfe14b40c9820520ca415c10581e916462c1a0c9c5fd18021244555414d8156028c02485fd0bfe0e2c1d7802905ee0c041048bfd17ae3f7480c405787da41d40b4804900be026431f87070d5618f438c86b90c9e18ec38b863116a2061405580a30bfa16dc2d7814d1f020eac1d7855507620bdc0c98301080a3dac8458be300ae2c540a5901697c7017c5f18b090066052c039405780be0124296833f00ae0d647f98b12a11701245d08bb1175e3f7629690448327028c05585fd16a206141f681690092017c04c863d0e32193c35c814d075e0bdc7c0863f0e0e1aac0c98ba1176a2ec41ae8fdc8327421c5a8860109de028c2fe80ab030a0fb40b4804900be026431e87190c9e1ae432086f50d2605341d583b11f0218ec38b86c10c6217fc845829d058e273c4e4819309b6405c2968be8a117311c62184db06ba10420a6c05f07da05a4824908b188a12442b4814ca11717f42ff829d091a2712824c5fd0bfe41245d650798ad2270a83acb51030a421c0eb85fd0bfe02dc05880b916fe2eb45dd8bbf174e2c145da90651ed62e8c824cbb3053a15a424889c296a341d405185ff16b62d445ae8209034e07a45ac4b51a0ea02ac824907516b608ec8438b7720f2075c5a885fd21162dbc2488569155d05361ce8007029a04aa845c1d716a2017c0b480ab014601242fe8f81075e2db417b83010a5a2dac1ac833f0d561c1c31f8099016e2d52843d07503ae16ec2d785ff0312061c1478b6716a22d6c0f48b6116b2415c5ae829d210e07644a55087a0ea061c5ad8b61203e075c5a8818916ce07a45ac905716ba0a74843805f04822d5405b81690092))) (q (q (ReplayFast.packedGroup 6 0x1b4e3698baf18923eae8128c38975f17fc14e8c0700d205367dc8209029a2fb2369c0510da612445b58b9f87f616325b5cc45204a30d25aac0bf04712d262ff8069041200a42fe83fb075d1b4e14e902d0b0f124400085fd0c06108c03583fb07560ebc014830107ae17fc0568209017a2fda211c5ff1802075e0348fb904122f9c0d380f383d22f32000c0ab03ae03cc05880b900022c0c5c98f6b0b1a423a0c5cb1b1ed6319a048d09318c1000607980b700022e9c0488fcf1755024607980b701622c1405c8bb51ed62ecc00090591746407c5df85690bfa17fc5d68091053a0bec4e18baf071e0f244d5409181e602dc0588b0501722ed47b58bb3000241645d1901f177e15a45d3809103ae3f4c5d69049053a2eec0c38b550192062c5cf81a504463f420c5c049006206742c381fe81e700040eb80ab0bfa03cc0c58b8f1f021524847418b831603cc0eb800120b23f4c0b480ab009217f42ff84230312061c7ea901f0da62dac7c090511692193c38c863d1f5602625a4c12b025a032414e8b668da7407c2118189031603cc05585fd0bfe2d243698b511f023eae822903496a331745d88bd107c2052c80346d39692407c055800101e6108c0c48fd5030e062c7ee81d720b23f4c0b4809f009217f404c863d0e32193c33486b91f5a2d447c08fab019204bc14e86d29f572d9c5b7839521152d46621829d1f552d26828842380024164211901f015603cc7ea8c3f047e3f7426ccfcf17f1108e80f80011fba03cc5a4818b03ae41647e98169009202642118fcf030a2d92211c6410dea1b4431e87190d7219a43278fd302d202ac04f85fd16a204b4095800708460a746218c4d1f02422c62244238c821bd4368863d0e321ae45ff90191746301c1cb83b1097a134426d84d9180630141b8842296a305a404f80a30bfa051c5a88fad20ea310c5d68f810292052c6228b3b162215a401d839b0762022283ac5fd0bfe411614e89c49f5b2efc6268fad053a082c097800503f12d465d18c07031e12f2322c6450131190e5bb849116dd062e0798001015617f40c58189030e3f545a88b6b1f021524822810d0c8541165be83e716dd2dae0c38b6a9fab3f5411e823f188615246264fd5a0b22fec5ff854917852d46254818b030e062407981d7000241647e98169015601242fe80990c7a1c643278669208a3e042a4905116a204a400280c903fe3f545be4b51831641440c484b7053a2d42828c00120b2421c5d1504596da2ffc62180c920a1190e3218bbe9fdb2f0c83a4fab828e2ec40a4814b16822c541c68fab20fa2f2a0c5c18b1fda40f683d8b769fdb062c2fe849116d63e047d3cbb3021a2dba5b5c0f309ab2ec40868b6c831700040798b4920b204840eb8fd302d201240c2818b053a08f404c84d50c7a1c643278669025200140fc820b03ae000482c8fd302d2012404c86410dea1a4c7ee809f212e0b1a5a4c0ab0bfa163432e8c5b20ee3ea226ac147000241640798121030a062c11e829d03ae3f4c0b480490bfa026431e86410e321bd43348693203e135462d8c6f17763e040a4814b18c22d2458d85691f56082c0fe44d5831608f414e85fd09220b14163818d17623e0482442c58bfa3e9a0c5c5fd188631247c084911889048680c8491180d03ce0eb800120b23f4c0b48049203e40f40798b9b170a135411f809881e717f407985ff16d62712079c12101e60b1481e901f03ae000482c8fd302d201245b58fed013242142fe818b20fe30fa7f6c0f3058a3f740eb800120b23f4c0b4863d0e32193c09580c91fda2d9a5b5c0f3058a40f480f81d7000241647e9816900922dac04c9045210b062483acbfb047e3132822c00120b2075c0c58c3f047e3ede83a8ba296d70b145b584b703122d46842810d16a12dae0798fdd0002075c0c58fcf17560434079903d000202ac05380a30bfa2ddc2488b6f075e41141808b6a81e70b1481e901f03ae000482c8fd302d20124079818516a22fec626823f013218f438c86b921363edc622509b83ae000482c8fd3207a05a402482c5203e31345fd823f013202ac05380a30bfa2f561d7904506023102090c12117a941fe11f8b5d180e41362268a9097ab2f540c28fdd00023f3c5b2cbab021a2d925eac147058a40f480f8fdd03ae000482c8fd302d201245fd8c4d175a08fc0a4814b01322cec588863d071a3eac38c8bc90416187c3348bd4858b40f480f81d7000241647e9816900922f0c04c82c509a940862fe85ff138a0a745ae8c07089a130259fc26f0595135681e901f0002075c05580a7014617f484783af208a0c045c642c589aa075c00090591fa640f40b48049203e2f0c04c86410dea1b441628c0317462cfc8438c0709b612f2162c2c503ae000482c8fd3207a05a4024901f1786026431e87190cd2193c7ee809f053a04a400281f90416093259fc4d503ae000482c8fd3207a05a4024901f1786026431d87170d8202ac05185fd18062e8c1ae9087180e124426d8c0108220ec41d542c583ae000482c8fd3207a05a4024901f1786026431e87190cd2193c7ee809f014e028c0a384a9058a4084589829d20fe04bc00280c703f22cfc105803f010d2c4e5d1814916610b16254814709aa075c00090591fa640f40b48049203e2f0c04c86410dea1a4c31e87190cd2193c7ee809f0146) (ReplayFast.packedGroup 6 0x7f409484010b0a031c11f83f907b2017c00080490bfe049c04c863f0e0e1aac32d903d033e14b432181db206a3112063c129080207f409180c720b21fcc5fd40c78252100409181fd0b0a0fe41fe83d90b6e16bc2aa8bf7018e049c7f781ff8a5a2f6a063c0c7024b090c5ed412383fa048c82c84d917f5048e0fe8129080216141fc83fd07e60f6402f80490b6e16bc2aa812503fe18cc091906517ae090c83d901d0c51048e091816b160918ce301806d076e0f4c2ff89ac824b07f409483d900be00042ff8127024a2ec4319812320ca2fec16b82e317f1048e0fe8129080216141fc83d91616048c5844bb183fa04a4200858507f20f646008be70247090c0914633805e0edc03986330e321b0c16141fd825200040fe80b717823fd45d84bcd84e215a44a44bc787e60ff462b4bc183fa02dc05880b9160a01945d38bc7053a02bc0008bc11fbe2f347b58bb49fbf014c0564bc182520fe45e04bcd866e16dc2d785ff0b1a15545d98bbf174215a483b4bc7974641945824b19963241946014bc183fa02e409483f3091e317a0fec5fd0252000435381fc96f70d8c2084b0780d617f41d78301003a0eac3018fdd200e02b20fec129000217f40fe83d9099d07f609480010bfa07f4583438f87fa100462e41fd825200042fe84cf071e08f402f81750092026431e87190cd2123c0fe80530c7e1c1c355829d02520fcc62f835d178e07e41058c1f0eeb028412641fd83fa15e419b838f053a16dc2d78555091e07fe8008fee83fb04a40ff8bc100a60e3c11e805f02ea012404c863f0e0e1aac31e87190cd218ec38b86c1053a04a400085fd0bfe2dec32182c30a560ec41c983b7212a1dd40fe84cf04160284200808b163907fe09481ff178340a463241ff871e08f402f81750092026431e87190cd218ec38b86c1053a04a45bd80010bfa0b0c1c981ff099e067c2008bf296f700042fe84cf167f0fcc2008c68858717f41ae82c308210e3e094838f0bfa0004353438f825200041638b7b167e09140ba812900be000402485fd013218fc32087070dea1aac349838f20b2300483e8b01a0b22cbc5808bf6965f00047ef4b01a0b2014c12280a107e6300c321852b03ca09bc580438f967e09140ba8129000217f483f8123071e2c1e247871318a90e3e1228175018f307c02f804901320bf41c780690c7a1c6430f805f009217fc1048013004a06640d38bc10062002c06380ed165d0e3e02480990c7e1c1c35580010bfa14b432184cf07e6308a091c06900be012404c8129000217fc82b9065040a0824105819902463fd462a863d0e32187c31d87170c62017c0248bcb162a00c41c7412380be012404c863d0e32187c31d87170c622c1c01881e917ce2c2417e8122960f18f438c861f0c761c5c318805f00922f3458382fd005e048e0918070a0ff091402f81750092026431f87070d5600042fe8c0117ae41ec83ec71317fd41ee00085fd0a5a190c601905187e6133a59fc129058e2cfa5bdcff517a12cfe61781e7981601a47dc8bf303d2079a3b9c77318aa0f6c8168c568ee70f8c1ee902d18bd12361208bda858f17f40008401099d04a6094848d20a241ec0818c4903172dec61341038316017c0ba829d0205062e05880b90315040e61385fd1f0231bc62d83eb047e012404c863f0e0e1aac32d810300a6190437a869300023f7463382c716aa14ac59f81e4858f01ac2fe82f7075e0284163410398de08fc62d8001009216dc2d785ff17da15540cf852d03b61dcc137827102062dda83dc48d20a2301c035814ca0ef14b44e65051891a123c6304b7b800217fc5bd82d6871f3f44038838f0247048c00550498af612e61ae806b009217f45aa834105ee12e484f83ac9867310c16b82e3186540f600085ff189b2f8462682d6a06b09bc16d4fdd80d617f47ee50258602401e05e83d69fbb0fbc0608baf975e0eba626c2e317bd161661f8c4c858f41645e18585058d3f4601780748123190437a869307e231540548c65047e05dc14e82cb012209bc0814fab8142093a0ebc5ff03ad2dae61a82e3183d04a65cf902d02521632321c3db00920bf43214b558092190e1ae833e825304a46308c67014a0ffc62d8b6b1892053460386431f563f5a321c5ff00020b6c1ae812918c20bf41ed80490c862d525bdc2e31871190e63083db0172017c02486ab0e0e18fc04c823b17da0a1c5dd810d0c852dae09483ff18b60d7417e80a507b602e402f804902ea0534603823d013218fc38386ab16ab0cfc369c52b0b1505362ff814c82531634369812909220ffc1fd8c5516d6424a094d02d0251161e2ff80690412006c5aa4129973e161c11e8fd1092205dc369805f0092190c62f80c901720f7c04c863d0c7e1c64383864f0cd21aac094858d18be0f7c05280a901420ffc62a835d178e2dec0fc4587892217f4211858700d60fec00e83ae9fa340b47e84b558c0a180c2ff8069040a082405681a716a93f4602886d30b0e08f45cf858d00be124462f80b902ee01241ef80990c7e1c1c355863d0e3219a432780510002029405083ff18aa0d745e381f916f604a406280fe978f01240cc8009033e0cfc5e38be696f7051c301820b16f6021c046803f079d2dee30185ff07a62c5c03789ac8da71b4c5bd903c975f00740564b7b973e12443698b7b0c85)) (q (ReplayFast.packedGroup 6 0x31c2fe85ff01e6015c04881fd07e22fa44e2829d1806415c0f48bce812305d402f80490132190437a86d1018e17f42db85af066e15540488bed17d21304555844506722fac50f837d17e1024606385fd0cde05d402f8049013218f438c86b90cd2193c063800118de31a40f383ef01220a7419dc395065f04b425a839681e705d400180c700be000402483fb07ea0ffc62f8c6717d2315c12080990c7a18fc38c87070c9e1aac3698fe3160a2dc2001c00301e60f6459740f381e62f8400180010bfa133c063805f07fa10041fc8c430b0a311429682fd0c862c6c35482c38e321ae2079c0f307b20f741f083db0b1a0b12079c003000217f407984ce831f01a4056414d80d60eaa079c1750006031c02f804907fa10041fc8057013218ec31e87170e321b0435c80f317ca2f9c5f982fd06760b0a079c05f02ea012404c863d0e321ae4334864f0b5e10042db83fd0aaa0fe405480c701e63154550861d072d03ce02f81750092026431e87190c9e031c00085fd0bfe03cc14e812f13820314064852d01fe2df2079c05f02ea012404c863f0e0e1aac0f3907f0a5a415c32180f280071014063805f009217f40a680030692063c6248be1188605dc7c08c450b1a015c2c280990c7a1c6432786b9065e2c6a1a4c5fd07be0f6c7d7418f82ea000c0a680c700be01242c680570132190437a86d116122c742fe8f8100be05d40248099018e17fc0c78349208a190437a86d10c7a1c6435c8175018e017c203434986a6015417b8348831f17f406385ff031e41142fe8f810c821bd4368863d0e321ae40ba80c700be2c5425e8a1f09ae2c440eb840b072d2c4680c8c05072e0db41d98bfc961317f42db85af18ba15547fd8aaa80070534063805f009217f405283d91612312462181771f020ffc62280570b0a026431d863d0e2e1c6431886b91636000c5888bfb076b15a41da839a962317fc83282051622082c1db80749637422c1cb8bfb076e4194588432f8bfa3e0462280c700be180c17b800705f604ac62081e9028e312c5e4836f0a3a01141c683d3065d101e20285fd0c062c5425e8407072e292c80c906507a52c566308c07072e41941db8b1a9613053402480c716120f6402f817500ae02640fe86410dea1b442fe8b21162a1014300840d09de2a92590c17507b22c765f684bd09b62e8258ac5fd018e063c58a8aaf143e0d1c2bd8aaa962b18f438c86b90c9e05d41ec80a1014a031c02f82c503ce0e5c14e83b107660edc0968c53163a051c01f8088831f18f438c864f02ea031c02f8007025e04ac0f4829d080a17f430084ef1642063c55241fd818e17f42ff8be5138a0a740fe4b0982ea0f64052805f0bfe0fec1ff8c5517ca090404c863b0c7a1c5c38c86310c9e19a435c8aa1072e000c1ca8bff20ca081458a820b00e92a8612080a1014a017c1d883b3076e313c58a9065007e2ffc840808a8c3b05d402f839503fb2ffc0f490571795053606385fd0b6e16bc19b814d0b1a15540fe8be10cde16120fec14d0b1a015c1ee805f009205d40fe8098873b01ac5d7433ba1160edc5eb9065161107f602483dd06ba0cdc2c6863f0e0e1aac0fe863d0e321ae432781750b5e16dc2aa80c70bfa187419d806b075e0bdc7fd8b548677101430084ef07ba0cdc063805f06762d54800857b07391876202860109de031c2fe85ff18de2efc0f384db0c390cee063805f0bfa001c17e833b02562ecc0c78aa083fb0cdc19e834105ee0bf426c900118c9053619b80c70bfa16dc2d7814d18922f840bb81fd16271614357c5550cdf14b455541fd87ba031c02f804907f6311417e81fd08471b4c32141fd8d521aac38c87070d7218fc1cb8099076e08ec588906517f505361ee8337080a017c02481750846015c20180990c7a1c64327866f029a02a4063800103f9053602f81750092026432086f50da202940639021029a415c2268b5903d22d6a337c63f0e0e1aac31e87190c9e18ec38b86c102ea02941ae83dd018e017c02485fd067a0d0417b8007075a04bc09583b1053a10440f3818f0a5a2e82211c175015202941ee805f000201242ff84231626026411e824117da2f5c226820916b6009407f442387f605d4052835d07ba017c02485ff174e026411e824108462f5c17e9065040a0cf4584820b0d5e0edc3378fd0974f012431e863f0e321c1c32786ab02460cf2589c3fb07ba18f431f87190e0e193c35581230da62d52582c0a903fb03fc094c175014a017c2ff8025018a0334104812f02560a74589412382ea031c02f800705fa04bc14e8422818f00042ff812903fa031c05780b7016202e45d68ba7160a0b5c0328bb505c60fcc09149d18b1a1612063c1290bfa000406384ce82d7047c2ff816b20062eb4319c28705b513662fe81ff80d60eba091cfa50159031e09483fd018e306c00085ff03fa04a41fe8c33018f04a41f980c7184600042ff81fd02520fcc0638c4705ae0b8c61b40c783fa04a42008123018e1fcc60940c78252100409181fd0b0a031c11f83f907b2017c02485ff183e15a40ff8099024e27420ffc63f0e0e1aac0ff86428247048c09483f903fa00042ff848f188a0b6c1438fa6824707f409480c707f200042ff812309b2311416b82e31869136609484010b5e0ff42db855503fa161400085ff0ad227342968c4c8247) (ReplayFast.packedGroup 6 0x2461fd800300be0124048800520b2000c5fb4005866e000c06385fd0b6e16bc0028555024605d40bb858517b6309c5f1852d07f22aa42b48c1e8247000c002812500be000402485ff0132048c31f87070cb6079c16d8fcd04de40545ed41e78006001409181f3018e0cdc2d785b70aaa17f42ff8bdb20b630bc29689c083af41d4609412580ae04947e64005800610040028177184d00160018123000a08ec5ed4005800217fc00282d707f62dac079c05f009203cc04c412380062f8a081c0ff16c100161fd80031826000c02f8049091a0012048d083000b024404c4003818e00042fe800300a6416400283d90206079c2c681f90b0a0f9c0eb812283f31974063800103f23fd41ca41e782060f6419b83e302463f742c68bd082472c1c62f410387b20f741f083db058a15245838c54800b000c0008123000a000c82c8053018e047c00086050bfa17fc08181e705b60a1c203858d187e3edc19780c11fba02b403287c702c615a43978bb302962c5a203c32f07e21352197cbb5021a2dc20f3c103000a000c82c8053018e00040f3858d080e41d41974407988e16140608fdd08150cbe2fe8c0303af03040eb41e7831641d462383f1188505ae0b58c6907e231720c5cc0307e22ffa0b5c3f507fe315a081c0c7000217f4081816b0b1a30fc20381e7099e062a0b5c103000600042ff82db050e09bc0029059018e017c024816b187e101c0f3818b07e60fe46018c5f047e0cba203c103000600042ff82db050e001482c80c700be01245b88b5d1fba08fc5b7832f813203e4161863c83cf17f4826416b80be17f41fa83b518062dc40b980c9089a2a340fb8fd8820700140019059018e017c0008049020616347f680990c7a1c6435c84070982017c024800320b2040c2c68fed065d040e002800320b2017c024816b076a3fb404c8103188e0fcc62441038c7a1c6435c8005076a000c82c80c700be079c08183f307f22cfc07c8c5e876b10041fa8c6682d700140019059018e017c000804902d63fb404c863d0e321ae41da840797f6311c2c28fdd01f231121dac05f00920cbe04c80c70bfa17fc82286410dea1b4431e87190d7200140019059018e017c0008c031fba12f460082fd095a0e5a0b5c05f07f60fd462f8c4718060bf411e829d013218f438c864f0d720cba002c00300020014091c17502d500160028003000217fc1da4005800a000c0008423024616342038c491fea310a203d059018e00042fe84cf03f317f42ff8c5b180e31bc7c0829d20f23182091c05f0092001400184231faa026431e87190d72416406385fd080e048c0fc4423800a000c82c80c700be000402484230b1a3fb404c863d0e321ae42608bfb0b0a03e45838c44898318f438c86b90006416400085fd099e040e063805f18de301c08180f918c1108e002800320b2014c063805f009217f42038fed013218f438c86b902462fec2c280f9188a01ac5ea41238c821bd4368800320b2031c09144078b1a001600180010bfe00141dac2db1f9e0a1c5b240f985fa422a003c33d000e0bf407c8b6e82e717f42ff89c481e718fc38386ab0845001600280f302ea04041fe8c4281e70014001905901e63fb4063805f009217f404c863d0e321ae40b981f997f6310c2c28f81076a31120b9c00320b203cc7f6805f0092026432086f50da2001406385fd0bfe05cc8228c0707fa2ffa0b9d059024717f42ff89c5097a0a7426d8ba2800b000c000800502ea05cc0918b66800b000c82c80f31fda031c02f80490132101c31e87190d720014624858507f2311417e8b1a800b000c82c80f31fda017c02480990c821bd4349863f0e0e1aac31e87190cd2193c20380a100a6031c0f3829d025e001c0028b5503f214ac105909883cf416460383f90c821bd4349863f0e0e1aac82c81e716023002091c1231861101e02f8049080e0262074c04301d1101e32086f50da2031c19dc4d30979048e029827f03be009408240f380064164063805f009210041fd83ff020203cc6218bff18aa0a7411e80990c7a1c6432786690d720cea080c17502ee3122079c3fb0802000c82c805f009203cc0488099175a08f45d140f3880a000c82c80c700be012430084ef0122026407984db189208f460340f38bfa2a92048c6d30c7e1c1c355863d0e32193c3218b5502463112001c001000617fc16b82e302022eaa001c0030122311c06080c7000217f4079858d0b0a101c62180551f02102e62280ad0bfa01a484487c6880f16145f085fd0b6e16bc19b86ae81e7000c0488c4717c2031c2fe85b70b5e0fc41fa8b131885024606380010bfa02441ec84cf01e50e562fe83d90002132c063811f0c0a2f4462b806b07563dac26484e30832058c6278b5118b20d9441840f38bfa03cc32e8c6f07d60f9c7d48b0881e70f642c640918122000c59780c70bfa16dc2d783f307fa100459f8bc70d5e2fa2048c003018e00042fe809101e62fa406087c903af1f3405640f382ea017c02480030122163402b8099018e17f42ff80f3208a17f47c0833700aa0004203839503ae4062203cc67180e03040c7439580aa031c00085fd0f9a02b408f8605018202f458c8bb502c607f60a5907281e7015c00180c70bfa16dc2d78555161219bc31e87190cd2193c0ba80c700be31a40f380c1053a3eb409640918006)))) (q (q (q (ReplayFast.packedGroup 6 0xe1ff8fe508020f647e980990c7a18fc32087190e0e1bd4327865b0d26000c7d58401000202441378ad300022b9c028800101fa3d64094409185ba0ffc7f28103164e02445c1410387fe3f945f08091833e1b4c0ed40038c7a1c643278bfb18022e1460384911609000619785ff0122000416b800320762e1a048c091020617f42ff80670002051406781d316c2042459a410380062e1a048c003000217f42ff80911716410403381e68123024400085fd0c06048c081905902d6075c092840500d60eac1d790251fbd040e0918003000217f42ff810302fa01ac7c083af171e009c0a2417d8122048c000816b0325040e09180010bfa133c2d780910b6e0cdc2aa80570246000c00080490bfa031c0be838b00d60ebc01382f706023e745c68b9b1ffa0d641f5833f0fbe1aac383863f013202c40818f6b160505f60488123000205f40b585af0b6e0cdc2aa800300022e4c5cd8b83024a030429680690fba02b20bec0910006031c02b8123000205ac05c833717a2000c5cd8b83172214b402c416b8c0a17f42ff817c824b000c84641238122000c7ad80010bfa04940fc80c7024641645e182c702d6062c2b4833b18aa0fc462f42c78152024482c81d703a617f42ff80a50002051401280c503f20f640ef826f058e3f740818c6716e2300c22680611fb10b1e7ad8fb7202e15a47d341d780063d6c0008b9317363f748154123800604940fc80a5012200042fe85ff03ae0b1c0e98145004a033c104812306773e047ee8c56858f2e4c1f88b8e83f302940018f5b000217f42ff83f3167e0fe45c98c5f028a15a401282091805075e2d780910b6e0cdc2aa8125000600040eb8fdd18d22e4c5f48c670a5a074c5b8844d1535075e04880a5000217f42ff819303a6051401280cf0412048a0c9c0031eb62e6c5c181932055049605480a50122000c00085fd0bfe07e409280c7058e41645e1833b03a6051401280cf03c2075c82c84051eb6100c2a18c0918e215a463142c7800607e409280c70122015c1634125814a3d6c000838f1fea0fe4092856918a90b1e05280010bfa17fc19d81d3028a009406782090246075e7c081d716d9048e7ad9013058e15a4091433b81720f6405280031eb601242fe85ff171e2e6c7c0902b1722415c832820500c62e04581820b013200c41db8ff100e9048e0918b6e83f302440fc832f80022caa163cb7d02122d3a162cc0b0a5a2f5a0fcc0b907b2000c7ad8049173609140fc90591fa640ac1fc80c7172e026431d863f0c821c5c38386f50d821aac3689049067507e60018b9b066e3d6c2fe85b70b5e15545c1852d058a40ac1fc81f915550b16001819283f3000c5cd8b830a5a0cdc2d785b70aaa091405c840507b201240638403172e1f7c04c863b0c7e1c5c38386c10d5612e20fbc24117ad0246048800320822e2c2fe85ff00ce00040f3c145019e042459d417d80ce3f040a28019019e05f40564091a05a040c048858c820702dc05c8bb48123000c20080c707fe0fec1ec80a5020608f481680010bfa17fc0f380911726074c0a28b71019e04245a241e7800600042fe85ff171e074c0a28b6d019e075e0848b408123000c00085fd0bfe02445c881d3028a2dbc067812382122d0a081d02d02064164091417d817a059a091c003170a074c5ae85fd0bfe019c0008145019e042459840c980ce0322081c58d03ae000c05283fb08020ffc09181250206031c120817c83af02c405c8b1882fb018c1ec80030092026431f87070d5602445c983b50da6074c7f18b70824b000c00085fd0bfe2e3c0648bfe8247000c00085fd0bfe2e0c0648bd68207000c00085fd0bfe2e4460080c99fb60512063c17902fa2ddc0e98b9681231b4c02cc04900c618a4321400797c216142fe85b70b5e1554621852d1551001638086a10d3e0b82001c059000a000c0818fcb185d00160028003018e00042fe8c23000e03246178123183602441f8858717ee15a4615837300b62872091c7f317b630bc30285fd0b6e16bc30185ff066e14b42aa8aa9138207a434a81f30ad207d460f88c31ed608d2064c007057e00140018c230af20fd44e84007800a000c611800718360fc4063800103ae161c5fb40078006304c0ba8103018e032482c80068207000c002902d1845001e0038bf6800b00141ee83e107b60d2416382c481e70a741388946812317f47e34005800a000c07980910fe63f3460d812500be00040248bdb020602640bb8ff5184d040e31e87190d722c8c2fe8f81183e031c02f856921160e6c17d8409182e30ac1b78a1c8123000c0638091000601a47dc8bdb03e62c8a079c0050006306c1ff89bf0b11001600180c70bfa16dc2d78337000a03cc3f98fcd0aaa19bc5ed40f381e641640638003012103ce0018005018e032619b85af0b6e15542fe8bdb0cde30ba002c0050b19001e02f80490006420c04c863d0e32193c0f980c7000217f42ff905b0ede04bc06280c90205001600180c7000a416400387f3012317f42ff905b1389001e00280010bfe100400381010c663f5a003c3fb0802001482c835d0006031c00080490bfa17fc04882db04de09e41438123000e079c54681f71375001e1ae805f0092026431f87070d56191c0038c3901e642420f3cc27089a2d82091c337180e30045ae82fd161e113432490690679) (ReplayFast.packedGroup 6 0x3dda350c02501d91a7e1dd80728d2f0cc42b883d28d2b00a40e7469387e23dda342c2670cf33e5c34c82de845b14742f88566845708b411586128cef138c21346739f0e0722337c2ff024919a617f834a8ccf127c33d466385f20cfa32ec3f1024908ce1e5808a845f08cc308822e8c9f17c4327465b8a3a0cc232bc185201d193e2688488860b0c1418185c28c97033407f464986ea0cea323c5f10ac9190e01d90628c8300547af400780ba001a31fc0b31fe501661f180588c7b0184827463b81722dea319c4b70f7103e603180f88c5317147b4462180823dfa30fc05d1fa118760008f588bf701040e445f986ce3de22fbc5fd1ed901d602e80748257017c095412f80be04ba19fc04f067d01c602e80708733018c1cc433d809e0cf21a1c04f06850d060278340825b017c09641db809a076a1cbc063072d01ce02e80728beb1c3c37345f38e1e1aca2d3c70f0cc5168e387864a8b131c3c36e45878e3619ca005c7070015161638b86b68a931a8434f45298d421a12293c6a10cf1149635086668a471b5c36445218dfe1ba226ac6ff0d69134e37f86de893f1c7424f44cb8e3a1baa264c71d0dc9130634b86d489771a5c36244b98dea1b42250c6f50cad127638c849c893f1c0c2d1400b8c42002a24ec61f0015126e2e285fa891f17147b043a780d60e9a047c065011d022e032808a891b171c29141df80a6077a1d4c06b07510eb603583ac83c7014c0f141e180a607820f2c05303c908260348208840701a4101420780d2081a155c5ff0555108e2e285f2881717f424e44078bfa127a1dac5fd09410ebe2fe849a869701541a5410580a20412044c0650111021e0328086811b019404640ff80a203fa1d5c5c70a410e6e2e38528872b171c292438f8b8e149a1a8c5c50be90d3e2e285f8869b17142fb42b18bfe0ac2156c5ff05590aa62ff82a8827f019c09f413d80ce04f20a1c06702850d2602a834c867701541a7432f8716002217bc00120190bce1838f6e85db000457a42cb80022bca164c00115dd0b1e0008aea858b0004574429f80022b6a102c00115b107f60008ad483f7000456841f980022b320fbc0011591079e2b8861283af1a040ccc6ff0ced064e2ba823082e7186415c8f4c828312ec7f082ca824b01541a8409985e6182c17640918d2e1afa004c18b000617fc171899b05ad000e02b80910006002408f829f024a41640008aed15ba05cc2b48afa8013049482c800300022bb456e817315f60024060824f07ce08f400081d315a2012c56a816f00c6064c04c810701662b348188ac88247019c0c181008013000482c8add0ad20f9c11e81d315a2012c56a816f00c62bbc09180990c7a1c6433486b90326050410581fb001206741cc8ad9076e169c56441938c821bd4349823d00022b540b7826f05ba0b220b9c1730289062e0008ae4824b024400181d30b7616bc147812482fb07047a84125823e0a7c0e98067000217f456d8aed15aa2b44026824100c605bc138812515f60f9c2b48add2066415c832820b15b22b240598037000e0e4c4c1412580c6013400085ff205a2bbc09183db013218fc383865b0da6076c0cc819f04122b72001c00320b20494846858b0a7a2e620b9c53d0b150496092805682d706940e74129813e028426741258122049c094800320b200042fe85ff15f6049456e4129a05204a20a2c00115f104a60008ae70252049e0008aec8243190404c40038006015e0008ae080070004569800115ce0004576812700ae18142dd85af00060a3c090905720ca058c02f80010bfa2b6c5688afb15aa2b64564804d04e20f9c01b814b0166205c7f98393102904862dd85af00060a3c09381208007000c0c38129800218147ac8af515aa41d456e906502c607f45644127a03e000a092c29d18a10486000812115b903ce0008afa8007000c063c00115a5000e001809180022b9a001c05f012217fc00180690412006c102820b20ca415c0ba80f3024a00040638aec824b03041f880ac818f000457d83e715b6013406340f38bfe000c03482090036415c83282050416024402f817517a23f940008aed018e03cc080c0c107e602b2079c5af0b6e155400085fd15b62bec5758f590cdd02460008ad30b1a0ffc0008ae700be0244816800300d217fc102820b20ca415c7f2877300022bb4063c00115b62bbc56c8ac9048200dc1db80b5000f417c03a40038b6e16bc2ff8003012242340ba8101188a2f845fd85851fea15a42aa8c43000e14b409389cc812302445c59029018d02468148100800700040018091211a03cc57385bb0b5e0a3c2ff829d024a2f9c5b78271129504962dd85af051e048614e80010bfe2b6c5688bcd15f503ce048908d0b7616bc001828f0bfa2fec6008bd716ba09c407983370e2617f4090898281e717f42db85af17fe1554162848f12f902460008ad30006040c81485bb0b5e0a3c00085fd0bfe2b6c5688ae71eb203ca001c1030006423400085fd0b6e16bc2ff8adb15ce2bb457d829d0ad2270c7ac8ff50aaa41dc5754003a05a02440928b9316fe02ec001858c824b16348168103012210040018125028a04a45dd80bb0769051662f80bb176504a614e849102e5049662380bb1759048e0008ad501762bba081c00115b903f6056801f01fd0246048823d04762f82048c1f717f5)) (q (ReplayFast.packedGroup 6 0x115c3dd4bcf838202741278051199e0444703468584a61a125e6cf970fa31a64170478b8aae1e2c20687d0979707045e0478b8aae15743c54bc983d233aa5e0c83117572c141334b8180a23834669810d1cbd1ef6029805119ba385c0868e668f6f014c02887b7193e045c6c747b780a604440858c848ecb1e1c2ae87b7001a006c0e7805300a2118c3b287550f9e03dc0e08e048f6f003400d81cf00a601443a987bb038233340888e048f5b156c5d58bc28f0f1e1c3db84770f091e1e23184670f0d1dee3d681d90ebd1d8e5df8b8100a6003400d87630ef61ef475f81e91e7e3a640e7855d17911ef602887bd1c722f0402886d31c452f0602980510f7a38645c087630ef62f0430b829117561754211855b17912eae23187d18eca07643e847bd97021d8c088877b80aa01446908cb10892345a3b1cb810ec634840288cb1021e33223b1cb8117822f2c02a80a900a61dec148876300b607643c287bd0baa156c5d5477b8f6e1dec5e68051032a38025e6cb810ef61edc0ca81111cfd2f2e02880531d7e337c0888e1897832e045df8bc09793014402a80a9013a109c79d8e391e620d7c5e3c4490f092f06028805500a63c447868f051c5a3ad42248bc10baa175c5e1c7bd03b21d8a5e0c34d0c2e1b4c76e4bbf8152029c2664bbb8152029c0288bbb177e04442668e2c977f02a405384cd1e212eee05480a7099a33f25c0c0a9014e13345c04bb1975e2ec46448051176b041c6524bb180a2330c5d7cbaf021a044c6ca4baf9b4e04246fd4bad803200340764b81975a2e042f88baf16fe34725d7cbb1175d2e065d68b809767043473c4bb1821a3a025d7c0511c812eb605380a9099a2eb40288e41014e02a42668bad175e029c05484cd00320034664810701da325a5d7c109003200340768df0975b17c41be8f0c8fa71f4c25587b0975716342a9471b8bfe1c6a461c2bd11852e9e09d816097473e5c13447798f0e06543bc4ba181ee1e125ccc09d049d2e5e6e481e919312e4e02a80511c4e33d40868e72971b07a4742478b8eba07643c54b8b89f615425c3c00d0036073a5c0cf0d16ff02a404e842695f3183c57c4b7d8412080c12d8b7b856a0aaa5bbc17f01fd1aee35286ba86970ffc1a54b7187860c041d34b6f892a3ce25b6c1af03bd2dae0438b67856e184a5b2c491025d2d8618785c296b708ec0ed4b5980860cca5aac0ff051d251e15989468fbb1f7406f80e3108d1f7640280e112311ca63a6872101c61ca23a6c0e101be1d3207ec05101f91b2e2ff82b30c25197630c8f7a8b3b0e1432e83888a230c6436584430b3a16842888b0504d11b2e36386cb09a614a43ee4b5186322d3e27b850a968b2d14269850d0b32167c2f08f9904d52d16340871104d62d0e2cd85e09683162c61f4b3f8df2165a590c4fb16412cee15e8575010a08d259ac321064e00aa598c03f011d2cbe77e8d0106b23c22595ccd71d560d647564b278b121bea591c5d50d2f185c1a843d180d60194011800f0d2e0f42590c55907552c760df8512963701ac0338406963310642784b1784d22c5629487150bc52c4e15c8b118b8e2c3e2b98612961317347a84b078a1a2c1626986808f4b15a42c9476184a609a2397c06500ce0592396c1bd0e57094c80247279b46052c697472589ee1432082c10508a30aec215c065003e003c033827381da0592082c273020a1c94259876084e709cc07080df0ea109ce39180e30e5504160358067020a12cc25287270e461cbc12c8269076a101c33d842b0e5a12dc36685d301ee11742284105803e003c073810500d2019c3b6875104b209a433d86870f4a174c07b82731b220a746c44b038ba63e42580c5290d952bee007802103910416051801f020914ce29985c295f31ba411b4af58136093a579c00f0042073a577c42707a52bb604d824c95d706b40f04ae9807e022a0d9c1b3036a170a573c5c3036a3df2572c7cd057a0222570c52d06812b760c082a702792b6e1ff833a95b3144c56acf4f0bc11c4e27b85108adb1c4c2b64ad38b262b463168710959b350c0888d2895930a4c1a64aa9805e0edc0394aa189220e5a546c52d1a9d287665a856919552746022802a939b14044e1c5d90b8527061c785710ae6023a4dfc17f01aa0412152c2d7054a1b024ddc22912fb02f40454947859a096c15448c3810a059a35cc2f50d7213c2418c4f50a19205626486d881e3185c30940eb81e2004407546f18de2149c10847f38b121bba3eec26b066b167c288432b8656005419a47cd817e022a3e4c03f07860c0419647c780ba018410846718c3213a2265c4cb0ce11a36346867f207d1ee609d840a8ee713fc015476f8b8e079a38ec4ff09fa00aa38dc2b50c251c6612a82a08e2f018c030870e8e271c34377470f89ee15ba383c01103911c0e17f836d1eed1bfe01f80888deb05340ff830107ad1bae02081ce8dd3171c0e746e782fe035409e46e58aea0f5236fc0a10b191b7605a8039077601d236bc03b01d9151e1be86468a8b0304126430b8a8a151c2e1430986160c242e146d5860a0cb2119c22904651b4e060824e8da30ba430946c984de403a360c2d705b20adc36046c581821092360c25b1ef91afe16780ac8d73062408046b783123d9219ec2f906791ad607f80271eed1ace1fe81248d5f0ff419d46ab87fa) (ReplayFast.packedGroup 6 0x2cc01c8645048208ec2128cf119c60ec4039814702962b7465d434380aa33d40288ca5089a0fa40549069068614ac296858f1a0103be02d805501de2eb4647444b89ce184c054809d07961092077c16d096e076c0ad805b0c9e03bc1a98051175a31f42268c990982112a327c16d0c3a076c0ad805b01de193c30984e717e61cfe0288ca706aa32b230ec4b70152029c028801d003217f40fd84d91f3a113430e87b48c9f006400680ed1595112e304844b09dd13062e285f10c2a34440a287a106320c543dd81e70f2508861a9805103f62b3c6538355195a32cc27385f10c9d03be02880ef18fa32cc3d685f117d103be00d80ef098232641108cec8983183c3028611001a006c2f881c90cba0a62077c44d0c220d4c2608611193233541cd80ef0e7e1d4c0e187ba8f7f016c0298bad1909193e2258612898317c45f6444b8152027422541a389f60eaa0bdc7110bc9056e1a9801d001a0cb400c800d01da056c0ed817b034613043278c99021a36b2327c16d1726076c0ad817b03461304226831108aa17c4327836909aa1c442f287be8c9f076c0ad83530f0e17c432783530ace14740298dbd0da307a46d7464f83f212fa260c1f906a61e1c0288d990cee139c30987cf1b25068e0bd815b06a6076c0d181f906a61e1c5bf85f11b9a12fe5f58b9905d70bac36841a3815202745f2417b82da2e4c1f4815b03b60d4c028835d18fa3264226864f0346103c0bd41a380ba018c63983c3192105ee0d1805118fa05ec0238645098212fa5c9c15b03b62eb402a8de9170f17c41a984848c5f18bc2f2413f856e04fa0adcb93170e0d4c00e800d065a0ef433b818b0f0e076c0b684b700a22f8c6448ca519ee11345bf84e70c26056c65d840709221ed25f1c16d170e0d4c0c581db096e02a404e80510f522fe4717844d17c6109a5fcc7a9170e0d4c0c581db02da12dc02980510cb62dfc5f1844d1c2607a47044be3803a003419683bd0cee1e1c273861302b6101c3d084a50f692e1e5c38bad1ba92e1e5c3800d00320d740768c88970f01545d68dd283b7076c0288b8717c60d7c710816d17c62fce22687c097c7076c02a80511c3a05b40ed80551dc6111c3e04b8783b633ac0b681db00aa33a422287c096e3186427641db86a602a404e80550a1e2eb45b881db191e2b2c64a8357191a1b4c33b8b3d970e109a0edcbad16e2143c1a9809d03b60d641af8b3d1bbe2dfc3698677170f197412641db80aa01440ed8d9696e301545b88b871bca0d9c6f14b8786be0d746f54b7180aa2fcc6474b1586be0d7479e40ef8032003407747d7960a144a110c2210bf519de054809d0ced1f3e17486d28f5b006400680e681df0af40774787803a00342e383308cef0f1c212450f8152007426c8008890f04ec12d82aa82db2eb40b6444f962a40fa225c4250ae2159a0d0cf3306ce3cda0b6c16d00aa323c0d08de31bd21eb40298dc106a6196c0f48db2834301540b68c8f1bce01446cb81a109c6076e0888de483430d4c5bf416d86a602a404e816d06ba0d7c0d08def1bda19dc6f841a182da0d4c0d08b7f06b20d746ee81db170e36d20edc05303d2370a0d0c35302da0d641af835d00a606840ed8dc317c637720edc4e31bbe014c32d87ce8343014c6e38de10cb607a46dc416d992e0d4c0b687550f0e121c64a416d80a632140288c7d191202a40238c81021e32542718c930f5a32641ee835501761f0419c844b089e06840d1816d00ba018c02f8c73192231fc24b8b708347014c642809d0482322c8338c8682db05b4821862703b5068664a8c890be2014c642819b0346068464186d90e12147428785df0fad076e07b81da8343068c0d0849e97ef177c24f870897e732541ad8c9283db1a0433281ec97e313ec2464bed8ace159427d838e97d702742b38573049918fe02f863e97d30aec14c4be789ea142a5f2c4271bd9154e7cb826c8a9f154c2d8854e97c7196c0f48db4967b007400685c706622cf25f0ce25021a39c25edc3591de9196e00e800d0cb5056e00c800d02b603ba5c3c51d170d2f5e02a80511bfa04246d44bd58aea02141eb4bd18cfa1c2a3f3c7e70bc92efe5df8c8118e62f3e0a58c7e977f2efc63b814f196d2efe0a8814918e92eee0e1851297631e2c67a47558eaa2e842f88ba78032003407687a897432e9c5d08109021a006400680ed1b592e9e5d080511c06014400c800d022603b46ce4ba180a232cc6658019001a041c0768c98970301446594b0f867234623dec2b7174d1eb602a87ad06ba0d8c6ed47ad80aa323c1aa8c8c8f5301445d8478b86ba0d8c7784779820e332a34bc5d705221a5a3b1cb0f039d1d563b1840500aa01443aa87a90ef23e543c583870eba2efc3c280f71c791e2e3bc8f950f521d543b1805300a21ef43ae87ad0f162e8470b47bd8aba1eb63d68755001a006c0e787bd03d22e023e7cdc503d236da3bcc7ad0f521d543b1840500aa1f3c1c38779177e39fa3e7c09d001a006c3de81e91702073c2ae8779049e39b23d6c755177e34823d4c7550ec62efc02a8d2106ba3cd23b2c05300a2044408c8df68eab1d543b1840500aa1d943c383870bd22eea3b2cf950c2e108c3c387ad0ec91d563b1840500aa003400d87870eaa0e1c3d4855d039e2f3a3aac75508c61d4a3d4c40500aa0e1c2ae87cf0f52))) (q (q (ReplayFast.packedGroup 6 0x98427f85c296ab0b3412d8b54999306f413345a38756168c1cd4cc58aa215341ff8f76996f06247c64cb5894629d25ffc57117fd32c62e3857116cd29be53784a7146132462eb825b056e3242656c2b70cea1a6c16f82bf0552059c0f9806d04212fee5fd86749957083c653c1990d3a0b7a5a2c0dd02c12b660e18ad908822d1264bcab7192712ac5444845837a2d82139c84504e615c46274c9185560aa4099813704422d52231c5ff005609842314b7f928e0b345bf4c8d86020eb2645c5cd13212eee7a8870b0b3e19f256cc1c315b22eec5b4c59b1755154e2a985e4918f231c5b4898098ff08841544c7784063df263ac5cb152131c67a785de98df31443894b07960e09b2634ca75094e28ea633c5c50bfe096c2eb85c297af2f5c101496592ca128c4b34c659152128c4554c63837a083a315c62b0bc1318612d82b095ab2b545a74a45894a12c45224c5f81c630aa5ebc4ff17ad2d9e2ff8b6698bb12942588a4a97ef094c5fb4a43894a12c42558a4298b712942558aa498b3116c54a4c5784b6251c16685d7052208841444c5585a6063a629c2530ba2127a3b9c39b091a0ca43b94c51960a09b2627c2b70276102c2de85c11f0a0e3c1e181628b4716fc7c2411d8d36168c08e4c4d88b611c450a4c31838630c47a04bd18386178e1298bd10bc52dfe1108ace96d3070c5b0c25304cd211615b8b68861b0c345b04273908a2dfc59e82b7027609ca625c2b304b60b341554845804a080a41cc839189620d42568844989712bc25a8a30907312c425584b31071312601e808893b3276425a88249883094c6204c47960a09aa622c3ef09d1310e05f80888a0b0c3c2824c418372099a61cc1c1106130de1f783a8986b17fc12d89cc98670c1c1fb83a89863094c5e84c2f8baa1552615c5530bc5309e0ff83ef07ad308e15c80f0983f1bbc2c48b4e98372fb41cd4c038156300a38cc11f0e31305e013801501d9106e20d80ac9817038c134401d803a302a609c5c50c2a184a605c0a903fd30261fd8c02980b0c3c18083aa836b06d40d3848c9807082401481fe97ff0c9459041a38aae068a5fec5d50a952fee33f826c97f319ec1334bf381ee3e3a5f5cf9b05c1154e2a9870a8fe713dc3f98b5097d300540e74be580360822078c5c501e106c638c81b1206d1fce3f9856e97c715ec542452f867214ba5ebc1a7071d2e6e2aa854d0ab63dda5c9c41908fa13a25c8c325071d2e3e19481c7071d2e1e19483d68e97011c3a54b01960209b25c2c0470f012e0e0d6820897030dcc5bbc5550abd11ae235846d08ae286222fc57b08bd2dae2ff8b6a95f3183457c4b65847a41aa02cc0b900b1114e2e5845282db10140b64b4982ee2d92570c3eb15c11a7e05a869e8c7b08f431e40f987c603e21a1c3db06852b9606a8b768c3f02fc5724233817e08ca058c0b10c3d17de00085f6962b017c2fe806317223e045c78061170a41645c18b49173616dc2d78b14828717f42ff8143004e3efc05581ff0302000a30ec0a700aa0b1c2fe80a90c3a133c17644bf830612fa59ecb3d01162dfe009820296df04ec2034b698276102c2e08f7c96b7017c0308718967b0284101802907512c5629685550fbd1c0e1fe870295bb070c109478988fa1e2418d8782959f096c1444837838214323fac1bf10611efe36d86608f77009400881ce8f6b165c56885e4811b02fc04647ad833e2d6a3c3c4a50f0d1e4e7858f170ad23b32229c45b085a114a3c3c4b3096220da3a9cbaf19f51cfe2e785cb158919de5d78ca5175e043c661416d86ba05b232dca290af628aa327c5d909f6152a2fccf7d042e3e120d0c1a11a3e17e469141a1962a0682287cb270b2512fe06d8b6e800f02d41f0800688c7170c182844b8a0600aa1a1c2fb07660e5a110c1ad040505760ae8ea083b7076c3f681c10fe9076e0de81bf1009056e01f808681df1174231846914f5011e0288047089603bc0ad835f06a607ec1ae8e3706b238cc0ed8e2082b701440fd8353195e0d6c1ab8cad194e076c651404788960d0c0778353008e056c7b38b8082b70d4c054809d084e0d4c1ac850f06ba01440fd8e3b0be212fc70f404788960d0c023864f0442056a287c0510f0e2da2110c05106a6044c701850f1bf1056e028844b03f6193c56780ef06860884273804702b60af4394415b8896014456781fb068602740ad8ca284430d4c30886770441193e028844b0cb60d4c1a181fb01de193c3c38b810be212fc651465b86a603bc225864f00a2014c1ae8e3b1c2a196c0f48e0a8c9f014439f835906ba38c2225c44b06862e1c023864f0212332a327c107008d18e60e4838e89cf139c309450f8a1e02a404e85f10da62fac2138567049a171c32e44c18872170a225c0470212011c0858047020e331a1a1c04701ba1ea20edc6770f0e02a404e8b3d0da505b679383631e6503be077804702da03745eb416d81de044c023415d83d23a1a0adc2eb049103be023805500a232a40838cc4808f0d4c054809d008e109c02d815b00aa03bc67a8cf306aa33e2077c15b00b603bc02a8d191a220d5468f40ef83b6011c1a98f66808f016c0238bad1901011e3df805b02b6076c0b6835300aa05c4077818b15c6322467a8cf307d20d5417c8cf90686011c63c844b02ba1eb2023c63901520274023801900ba) (ReplayFast.packedGroup 6 0x28e24b8ca73096229224b2c0ed02cd231e18c8a068c6326046dc88c689470adc00e85ff0aee304a172c41d082a02b200ec2e5003a2fec55942e585ca2594627446b92fe30c446242e588d611e4318825b08d6128c64582e5095625ac5e888b08e27070c623871289470b9431885c118ce11ac27b825b094630ac2f1cdc91169128e251897114c2178a172c2e512cb371c318450196d21432225c501089518c63188c4f08d6259431882b702762a5462c8a7c952b233c54a81c30b962d124b2c631127105ee0bd850c8bc7070c2f1896494c311842368a609857118423688a6968b2d146154bab97561c4a6e6c59709c20b824b8c5cb0b9a25c26e4c8c9085e370e43b8bf7110918c665a84ab056e04ec7be81f3116a2a2449081c30c6111ae2358ab90956370a6e3c5c118cd370e2358a8a97831bf420846319782083a2c2c5850c6105ee269817a97ef17345fb4c6f887a10fc6374c7f8d0a31fc1334dc18b963d4263fc2bf0d020ab40cc81f3041d2ade2ef8f4f0e492a7e2528a9e88d72fec00e8ab317f611ac55b4acf84b631fc567450f8a1e1c92235c46b1b86315c27b8bfb154a37044674dc397f611ac6e18c91057e27c46e389389a3b0adc0128d1c9b8f13dc16f86990db620da6e1c8cf154a13dc6e0c98b152a24e4333c1c304a610c42e9866716c1127e24f86d90e49230625288c09b73174c12986669817094c6054db589562a0a6d9c4ab124136be0e088769b530c6451d4da7822a09b24b2c4ab12c9365625184ab11512fee2358cb48427070c5fd82129b1307045824d218386084c5e0cbc10e49324e2bd894095cf17fc5738c7688d711ac633c13b056e1ee41da853f1b2d2f0629386e2878b0f140b14b278956128c5384b0596c22c143924a5384a624be0e1872f97561c92002c0050b2d17462cb872f05bd14c65938596883713e42e8857b03b214c2209c4130835245e0e082531781046e07b811a922b17fc63b8f7d004a00a421c81b28eab058436b81628e5f18b434e46a181b241c20a6c3f90299168e1f7814c84e709cc172c4ab09462452139c917094a24ba00ec2b7003a0b9430b8cb118ce04ec13985a318ee36542edc0130d41168e09d82b70b82098c1da83f907520054076816088d704ec15b8a5285cb007415b82e518ce04ec13985db096e14fc3aa85a308d617b42e08263076a0fe41d483010e5e058237bcb350755117e110827905510b9615b82e5027609cc235853f0bda17046cb83b485cb2834649801d0dee319c22f82e48bdb0b64155445f996217b42ab858b0aba1abc2558a6d150a117c5094c67996a1bda235c2b70276176c00e825b08d6319a649cc930ded33360128029087132de193839494a71704235c43718ee004c235472f8c6e0e5237bc01d0e5e185c6588a528993132437b472f8e5e294a62dc57b15691cbe00e8cb1196e2adc53e8c5b05ca12dc3aa85a30aae17bc125858b156a15ec77045a38ae20adc2d18325065209843974cb78276313e62d8a7c989b162c7734bd7921e12c448f4b17895612b4484490d922e12c44864a5194a212ac58b4b8785b23e3258bc4ad1471294653d84b114a12bbe1fc83a8803b0074551ca53095612b451d4a5394fa12c45294273827609cc203466b833a002c335903894df18241cd4a4389f60e5251ec45b147928365218a0c9447004c014832c941b29bc25684a3145d270e2e384fb13851f2650084ad14191cbe15b85db0ae20eac24683231f0e34822b6c56d0bc118e62b88081170d18be31784428bb716fc27f8c76880712ac201446b81da365200ec2b7003a04ec172853f0ae2133405280a907420ff4200846b076a0c8c19283290b6616f42e0843700563df411081b50aaa159229fc0a3196d11ae1f983a1079d0b962b88c4f16dd0986032806b01360294577401d803a0b94130401780ce005c6c444638b422c5a201c4a515450b9619482b705ca100c63b813701d9100e13180ec85cb0ca435042618ae2007419482b70806118c5eb8a23196218e417282a90b7e09840e4848c88c706d41014403856e1cbc5eb8a23098e00741948325064632c462682e502c2059c099807b0f920f2423185b50bb614e429f82a9080611ac10144638a2a118c2b24c4d803a2f5c31c4463989a348400c843908c531360128439199918e61928465056e11fc0b089bf0ea511ae00d80ac88c7171c66684631ee6014c02a858d0aa91196232846b08f203bc535446588ca313431c4d99894629ca65ac4ab19692f5e2b88a23003a0c946258947026604dc1108b550bb2080c2b281b488cb298c53d84651419288e30d8cb08f53019c0108c768c73288c22c8a92803b32c42b8801d17fe186c31c8c2701022f5c4a385db1b32006407682950f5136662b88c271b3201940408ccd1a41007600e85710c710076658861b0ae20adc6138065010201ec5eb801d128e348468b8025055203b483882e50cee15c46138065010201ec00e8d2117ae0adc68b8cb10c360aa41728947004a41c4076847f0ea50076054801d084e0f3a6ccc2b70b7a170421c838f026e3e1231cc029002a13f431c4d9787f21332492c47908d224926cac2b702c136467d882f09b130aac15680691a2d353e03380690559348615b8d170056347609b8c769a2f0984131802a984f309c1ea4cdf86020ea2666c5c70bfe)) (q (ReplayFast.packedGroup 6 0xeb427e8301071d245648a8dab192a04346cd4915920232bc0898dfe9203041c0848cc691cb00a401285fd1e723eec05588c789b2000a462cec919c60d6476541318262058245ec437027222f457783b4917b0ebc20583a902723dca44bc135081522562ec86f50b8507ae0de81ea90ff06f481b47b1996a313a3d4c28d0f4b03642e146f584ba097c01546f19d663a540f48cfa8d9f02141e946858b820a2232fce9f171a339a318c04301d9034e06880d30b8517b614983508a7f10dc20544b78b922a6a24fc2c10d09107620e826388e6098a20eca6d08ce284a20acc5d18d1098e22e8a1a81030b3c131801d08aa1864276852709e2105420e82b7099e04ec52481630b5a02041e58b6a88b7165c20284f084c70b3c22a8263096e116c318865f09ca1b3a22dc2cf04c6115425b849f0bda14fc252845b15211b661fe83868a7f13dc4908a6d0386370224fc2cf04c6115425b849f0a7e2ac425288b28a7f007445a8a951129127e131865f093d139623a84e4896f096c00e82b7027614fc2148f7d18ee0aac20a801b18a9127e54584b704b6127a29fc13b0a7e298232fc2cf04c60adc12d87a9003a18546488a4905a6254c32f866791ca231a32fc4550cbe24040e18c6e8cbf2e1417284f0887b21fc239845d14310e7e1e986f5073e197a131c263087a0b3a318c8c5116110f621e85ed88ea11a4453443d88ea10f427b84e588d229a221ec4691226258c0e18b0884c70b3c33388db08aa007415b85ff0bda10f4304860704c6139452485c10f7110f62f682b70bfe10f452485c10b5a16241df86128bdb2b1c27b86d90c622a2a131c2b7027614fc13185ec8a7f007415b853f09d510f622a801d09d2149c21e87a5094a2a2a21ecac7056e04ec2f68251128a2a2c0e1843d1755199e33382cf0f6222c445e86f108b2225a3d8c7b1122a22d23d8c01d149216d43d888951239199e167866712462394378c01d0f6216d452486f09247199c4a9892304a224bc23989069247199c4a98a49094a11cc50f4901894a240422c89228ccf2a243338251125e2482333c9531512292453a89210cce119c5364953952a007248ec86f1b1221ea44ac47308ba2252472c47308ba285a463ca6908ce283a43fca6b08ce28423d2ca7308ba2a3a389c7d704cd178e48884a7126915ae0f9856a8b1304ec1da456b871615ba235c09f05b110ee2b3854a878b13dc2b5439d87f60e72167c43b0ba6162400e843b0c320b3c15b85ff0e26178c2e085ad0c2615dc1e2846a8bc71c4c524846b894a11aa2e9c25b0ba516262ff801d0876186415b887f0b5a184c12d85c109ee0b3c2bb83c50b121e942f1487f8876292416785d30b12245452485d30b121e962528983186224d22c4c4f70b12178a2e9cd1d003a186415b8947059a080c6c8801312c916264b78c31124110ee167858904b610ec3d2846b10fe12942e9487f894a247221dc8c70b12096c12882cf12a610ec25288e4887724bc25284f710fe17345fb843b15a9239627b88e50b9a3d0456a870b08761c124a9c7a50b1124c607b8e2a918f231c16748d7894a12c4523446b88d624c2389c91d0ba722c4618896a8b13162416788d70ba61c4a462c4a51189174e2e98915894a23222e9c4f70ba6129449a48d79512231e45a84f70ba62482389c4a512622b6446245d3838605ea2c4c2b7059e04ec15582bf1efa07cc2c4806d0ba612c438988c7153a172c31548c7856e04ec15584f7118e229445f8a61085a0b4c6e148c7856e04ec7be81f31a42127c48847138e2627f2449c5d90a991c4e47e8d211125174e54489211a4222d2251c31b118d0b3e16784a30b5a0adc2ff85d30aee184c4b8801d0c32096c2e087128ba716b42e0801d056e17fc46b86190c26174c1e2c2b70789098e1318a0691af096c4a28a8b0f4a18c427b8ac68f4b096c2e0801d0e270adc09d87b9076a13140358b868c631294547842d0c611b6649984a5123d128e25186d915121e94378c4a5155d1b6600e825b04a21b6437884a50e251ec630a847d15911c4e49a8a951192070c58289550632038c38946d984b61b6445a452f8af614ba333c4f71416199c4a947a5803a1bc615b85ff182617041e2c13b078a0ed236cc92114a625ba2c4cd1d056e31dc0b2801301d9124e2bd8592859f0b3c2518a8b0962297a167c493059d149e15b81330a7d0b3e2c482cf0a4e1b3e54384a51559174e25b8a8a8b13149c54389fb094a2ab446b82b702760aac7be82bf03e6058c0368ca70421149e54588db093e12de2528ab0893f007415b813b1efa07cc53084c516de058c1c5806d0de21c3a249c49318ae0b3c5dc849f094a22d4536896f08622d4224fc9831522232453a85d3085a127c49a44938b12129454484a5003a0adc52486150b8a1ea445a8a6d0f6210c45a8896f0bae3244169891505ca047c27784b7037e1c9436c86e30db61b3c29386f909261e941074b518ba6127c49046e18df2164a361c2c30d85162600e8a4915222abc4648a7513da10b454a8a1f06322d4437085890a46110c06e8cac96d317545b44bd185a6298224fc4f70386094c24f4b698c2a11f45a2c55b08452a5630a847d16310b3e15b813b05560b3c530c2b70f52007409d8c770852006c05683a109862dba524cd1d140f0adc4c0c13b0ea925c64b884a5094e) (ReplayFast.packedGroup 6 0x6400f8d31048208ec69c8d351a6631cc0058d17054e0a8c2fc81e91a5d002e6988d3502d2007c00582411a720064056823b1a660094103824705ad002e698823b1a66009410482431a920fec69f83ff1a7a0bf42008d45003208ec6998d35048234e404b8095018a009c008801f0536345c15382a31a562d2432885f91a5e066c005803118e511161b9869287db05a407f428184be0364140416998e605a46a34391897610420b4c1691a7a0fb46a4853b1a6e19241ba8646845b02e4639416989ce35041c88d31009a05a405583dd1c1a34a40c2817f030e34e46958d451a5a090402f80bb1fd63f9c639835d0f9e08b42228d4309b635242c8833f05f2351c1bd8d3a89b70fb4639422d872234c47068d29030a34e4120816902fe34ac02f84e71a8234b405d804d18e60d741ee8feb1fce136c116852d142a3522116c33f03d20be46978d371a8e08b469d4a15815616423e7c3911a62383469481851a7209040b4817f1a56017c2738d411a5a02ec0268c7306ba0f747f58fe701561f3a26dc4e71a8238346948d2d030e351426d8d4309d60d6c2228a148f9f0d04570852b1bfd139e6398d4715fe2bf43248d371a6a0df464580ab013e109c3e7824d0aea139a6fdcd2d021a34a2566c1b3041114e629c8d38872331cc1f68d490722351a1f6c3ed0c93350c08c8d2c87db34b40868d291a6e0fb470c8d3087db02ac1f68d47021a34a469b85f1159a34f405b81690092061469c824502fe34ac02f8feb1fce1924242835306f637ec19f4acd86ea1212324c52b0a5a192469e43ed87da387c6a281871599386613f8e189c3f0fac1f083e71a7a350469f837105e538767068d289c33077c01290709c2b14f46a347a581ae1e92706cd2d021a31ca705cd3f188e34f2702cd4106e6351a700c061047a3faa4e8c30513a137fe2c78d489bfb0b8c69b4dfb85f234ea6fbc27f1a6d14e613c8d368a6714e42994df19be2343c1ae8f289be30d541ac8d1a939f27e44e782c1131d362e08881170232362a157c2b5055d1fb66f887f101c61fb26f8c0df01c221ba5f0cbe119e50e661d9839882d7171c0b54333807e171c18083329bdb3a5c75b81e919fd0abe1578181055137ae42480e3100d37a607180e11015379e4b789b90582279a4dec9bd12f60b044f54de5857603aa6f1c35d06aa34426f0c01300520cc23b6c36b07551da63b684b10ed11336011801f0871029605280a300d6019c2664d9f8aea3d526adc5b50b7e152a393c7271b3d053e6ad8e43029e368a6efc5c71bbb15cc32e4d5d80d2019c12d82ae9943053c6ae4bcf979e320250eca1d194108be127822e8ee715c43b9426b83da09aa6edc029004e09926e4c57107552f9611b8be5031d31a60138435076a31a41d74c7198e22d3a6e3c3a109860eba6e1c2371b8302f40444dab8b8e36aa6dcc31b169d19f648f831b121d0cd619a867c8e5717343954695808a1a541984dab8446072a6d0c59f04cd364e2e385c50acd1bfe0df886e8d4704ec6254143878202fc0a146238c461a8a199c3c306650e161c283871b260f2437f4d9b909a038c4044d93817e0e1a6c8c5d9051d301660283a88adb13e42bd856c83d71bcc0f54d7585120a340c287a901fd355e0e185009aab08041574d2184f22db268ec1c10a01338e2b9848c99a710242cb45318a62144a4fdc18313f532a66768ea503d23a2a025c0490096013c65446bb8c22058a1ccc2fb07321aec18f488b807a1f32434c88b038221a265ac5cd0bc10e6e2b8839a995b05440a48d548d0b16cc3424c9d82de02ec3224ad187e20cea49ecd311b42052c6d248e7837a06fc49e488195a2165a433c86711ce06f44404867838206fc4334bb3976604640868e20976732b465144a1993a04645d941978942065a656c10f19d53276669810f1939329e15d816283a314740e8414387de1092063c143018d32461b5865487c70bf41f1833e9917027c055842498df063c4a3829498d3060c09e4bb5830e403a083cbb5020e321a633c06100be355a62bc5730755315630a84f0989f13ec2ab848c835b06b40ef4c4787ee0c1c0924c459f56163a577c30115dd30c60718ba29777130c62283ae8a032eec2cc850097772eec2f041d1808a0742615c1dd03912fee168809897ef185423e8422979b15d41254bb9835e078a5dac113021a364a5d9c10d1c192eae7168bb319f92e3e09d8b8d856e0aaa5c3c0470f092e16072876096df0d647954ad195a217823bcc1090ef12dae02980510b7e16c41464b6580a236725a8c5d90aa92c260ba8b64960b02143724ad98c3213ba56ac575171d291e2b98a4691cb17fc4724ac9979a40fa556c24701592a3e02186d494d33e243184a6180860cb24bfc97f094a25aa360c209046d005e15b806700d2028c3608016820f044c0838ca294070aec0b347c98f9212ac2588a0294a717642a84a49875a000a523c4ff038a12320dac1b5041128c60b38163019e18da39fcea903d233c225bc73f096d286623c8a3085030a042e14a1783ea083a507ce971afa08347664a07975e330c5da8c8893fb019c0348f7c924701ac49149fb83120aaa4b2cec51aea0834744453f827214fa4aac613205e058a266c4cd080d1a7e01c869e8e0f009438349538c3a058c0b3806711ca033c81180430006248e180802a923b))))) (q (q (q (ReplayFast.packedGroup 6 0x37e2124c09d00a209245d98cc11bf204447364d1580a634540888e8903d23a8a68ac05300a2381c689c1e91c21343604e824f00a239bc5d6810699df3a9c0f48cee890f0adc2434d0b8bba0a6230fc1610c3e057a65bc55f195117262e4857b0f9d2dbe15e80850aea08e25aac2bd0ae6304a537c5d506991c9e23e87d28dcf073c32f40d58dce03544df817f16a905b60b68d1f16de3cca2a8c5bf0b6a16ec2e08b6d0aa105b60b68de31a31132674285f11d110ede1928dc8872b106c264859282a31574537855d084616c41ca414f83c613fc0d2848c81630edc05841498e4e053c0a881491aa531f6198832d0ae22fc2311c3bb00720d5417c80930c460c7a1a0c3eb06810aa615a82a89203172c4804b0980c201740318d6a8d1f0be402783eb1fd104b60ba8b09053a1a3c7e4812c98e717f42e18c69886e10d40154c678aea0f7a41ac787106908b6116800281d32e24074838e8adb17242b64c51807a073a09fc13f0561310e83085de987f06fc6d7482f896a12c441745638ac63c4a379c06100ba35a226cc6f303e10fe60c183f91f3a009c26c4c318b6a16fc2a6415b87a6056c1e74859894a21625d8c1c10b1d2e8e29c855483ff18440ff4b9b8b362e8a5c9c55917e12e2e0878c7c9703213c2388832948f37a442780df12411bde52386f68edb0dcc3b64241848223c25becd9b01c2037c48f4b7b909e12bc53e4b679b5a1de470146518b7e19425a4c25503821cba583c5bf04be1bda50cc4751431090606f80e3103908f6120823d1d392c0e54184b310bd2bfe2da85ad0b76170456649018b9a25ea1d1c3a318d122f601288bc888b17fc48040818a0e0202167c507059d008e2d48444802f008c00b44b78bba12da57ec61517252b8602e8c6695932e042b347a984be1ea24a9c5d5173522f600888bc920318144a9410b8216240200bc00f002d10f635e843c8cab0bcc32a83d2954301047c942a3854637c41af835b06ae3432151c2a315420d941b08d1295433c8c1b38d0a85470a8c7924a9397623c02222c5b10b7e16dc2224a7b8ae21064535c325079d160e2c1859284b30b0412c4a15803a15d45b34a0b8a0e157a4fdc5d517163e8c5f84199833208524e8c079018519be1c4866f070d259e27d90290a9525760ee81b6926303dc659483185220a9a12cc25916051ae630c82bb0d720a9a3e7cad30bc11ee651882388ea715d438d471388d224c2151c2a31e5d1b3e2ab86968d972b142bd8ac68d9311d453646bd88f611a423a8a0a8cef01847e143099bb60c22336c2b7027631da331cc511061194e0e08b068ca302bc14646499cca384c0868cd68c8f070c322c6db1f2e17e66d0850c8b23133c09d82da8b1f0954389453b8086305c198453986123dda273cdeb01c2037c48d44db8c321b2a25ec2c113ad0f961f28aa08973058c01d816088f3010401e816488df00ec621446b80760222222c3090691109e26288968807396c66081e91cc50ffe7608e9b03d2349a1f6c4fb0ab232da1f3c18d01be2b221e1c41917a90c0602d8cfe83ff0f5c1e9830103fd04fe09f82a881df03bc1e1847508f2298a095c12b1aed0f0e07783c315250f7e20c83d6878703bc2378a6a8697060c79c430b8cee1d4a153c61905760bba151cdf106c6345213dc5d715ca0a2a11dc575084908b68148c3e81f3014c07c42038ae60e3a0cfc2b7033d07364ae84b112cd067e3dc819f0b1106be1298c310e163d0a0cfc9fb1b2d06462018d9914f505ce2ba86ce82d30f0c646412f85760bc2095cec7041a3a2a080c3c315d1002e639800b1bf503e60d289d0818b10940b98426815f06bc0f0409387ba0d54331400b80160fb2048c0c11f79002e70e801f003205a404880ad001634e469a8d3704f60b8c23540918142002c69c8d351bfa093a005c0d51a56035c0628025057e02440058653012610041fd8d451a7e2d2414e812a8127024406c80d715fe2bf404985331a8d025e24584ce8127163c048400b8122024c06a8d2b02ea025c698804d00be036406b800b15fe2bf409080af07ba0f6c69e8d3f0616311a057c02701ae036404880d51a5605d402f800b012e34c402680930242007c00c8169015e35146a081011a6902be57f8afd07be0fa469e830b1c0a0d2a049c019003e05a4057822d015a0fd46a0409181aa34ac0ba82bf01ae031400c801f004a05a46a48091015e08b40568d4107e20fcc1f78d3d1a8a34fc24880930d7a03e4095c2031a65024e1168d4107e635141f78d3f0922024c32984b9025612f40c88d2c8123352409780d51a56017c0058175012e34c4026819f0c8a02448218627004e07346a2823b0a5a34f46a38c470692111469f836f1a8212441a18d3a84770afc04b8d3101ae03540128169040634cc36487ac839b067c01386b31a7a2ed404b8d310a5a013406a8d2b00be002c0ba90430c4e0afc012826f0f5a2df4699419f87d60f9c705412f82d204bc2ec900e825f352406a8d2b02ea0afc04b8d31009a036406b8011004a2bfc57e85c309f6080c69982b1033e0a74097863d0416073469781bf139504be02f800b018a19b47fb865320ba04bc1f583e7091634f47c08d3e840708245bd8202812f37dc01281de8017002c01281df0016025c6a482450a71025e00580251c2a078204acb7b04420ac2005c0270022) (q (ReplayFast.packedGroup 6 0x17b630a85ec8b9f155c4fd40a78b9e029a2b5c19d0ad62c1253bc571091926be23a8469135d020e2d98758808700540418043184d29c67908d0906b23c72526c1091c7d261654184ab156525a64b484ab1309291622a84f101dd28f65938a76945f280c0678ca6933b180c2e180d31e8d034609d87bd0eaa00940688c7692fb12c451e4909819e03b2425c22312f920d63c382d985b212d42548a2e8fff20d440084b10ffd20d625984b51211153e2a7884b096220f22a7c4b3096a28da16cc787133a20d2157cc4117250aa6157854f05b206b4154446d8b8216d45b68c30826f04dc015446188c211b462c46778ad219da2a8c5ad0aa10abe6ad854f035a0aba49ec93d195a32847224a33948a28cc2538a70944b26cc25889a894432d445124905920a28845264ba788ea2a12512ca25108d2c5e43084b31509243658b890c974725845d0c4b112dd2e666f384b112c2277416089ac92b3295c2588a82839b25640e64987930e12ac4b54959895a12ac4ac49f193e212ac4f34b879f46153a5b5cb65109e12c441f4b65896612d451d49d993b212cc2588822901b2034259894e96a312cc258883a901f203c4ac84b51021203e25984b1101d29ae0468a6a87270e4c0fa806f1ad50f261e484451559217625984ab10b922a625884a711512cd615e8b109663033c35d48c19b2a23046324b2d86463722145c0d905152c1e01e804102cd19b612d866c955b18647a94a7b8e960eba1bfc325083229ec7c0837e92cf17f458847039486259c1bb8bf10c12290c278870309dd259e5f88609148613c4276836b12cd1bde2b986f68e071c0c4b34a3d88da28f253ec0a10cdd118653e846114d92a8667d8dd7022639da546c46908ea2992535cb310711289625a8a32944312c453b4a118972022c6534a058012015a500c2d301592686714810d19f126762538842932711d423489128d9311a4364494d87e214e21d2c4c3075e371c56c83a5186d24be572828e924707745294905895a12ac519482f85a202b20aac155042904f609e882f1401240e51084ad140920b64168a2691ff34744a14895857a224e042816280a711d4029482d9a3a241a3f4c9a1095a26723f1c619025d1f6650984b310651ae650984a5143d12f622886b916e1081e103894d040e12f44c9420793460b044ab41b38366081a3e9c03f1375128625087b71cbe04446fa47c1837a06fc48247b7894232f23d2c255125d1e8627a86528f0b3ce46534781852a01523bdc7610ee703744614763920612b447f419d857a06723aecddb0a711d662de85c117451d360c084a309de0f2c35d400b801631ca3a5c00b18d11cce0058aa08def002c37b473180162c1a35cc00b0d71112e005844a8123002c04847298016225238ec00b0e391c9e0058c6e8e43002c55646f58016248a35fc00b0d7d0b9600582e48dd7002c37a44138016104a373c00b1a2d1ade00587728c7b002c59a418f8016063a312c00b0d6d048e0058122815b002c056461d80163d12015c00b005514be0c682e089f31d4c040413d896604f2279c00b15b2024402a44a3991613ba227c48516e10a360e084f504a6314c5fc42498aea308a0cec575010a08da0bec0bf084904f6258882c820f28442518a24815309e40d64051806e08340ce80710c4a18f2023c1dd112500660608fde801b1e9407f400b974202a45d380470492002c1488019001a03b402887b7020e1174375855b0f01041e3e9800b0f0a2da45e14051801a0064076805101532e9c023824900160a4400c800d0e4e17c43c0874b170e1d7407680e301ee2d92053c4f90a5d02765468d4a80a3014448a40899e063acc2968f1480ab186415d82f480a7038c227400b80161f4a00dc57114d5002e005801b001a072404e824d003203b402980548017022412480a70c3218740298051027a002c32e85ad0b4a2eb414782e300ab100c0288106801709240058019001a15cc02a8229015203b450140a98e661cc468e872080ab02a42b982490c32022409e805500a632a42af85d90b1a155427987e90f821d643ec85cb02f904f612482b90c3a003400d86e90ec5029e04482490c321874029800d003604f414682b90c2615cc05386e6851b0274029800d003609340e4865e827b014c02885ad0b4a0a32053cb6b0152015402982250b1a37b45a8855e81130a545d3400b8ef60a54394877b0f422e640068019028e039c028874d00163634641810d1b45002e00682490032051c073861d013a014c00580890aea197456581e91659002e1248019028e029c0298051178e002c09e894704b60b3410d8d91196d002e0068019028e039c00580530fc52f1e12482b90c3a014c028865d047216b42d290549733092430e8dde8fc724f40f48bce8f431ca400d800d0dd2092430e8ddd039d1dee0a38051003200340738a068e53051c3948147013a09340298019001a006c0e480e70da336f43688c868ecb32bc1388d068ebf0df456c46eb8ef61e843af805300a203dc70b805300a203dc3b28c9e84932e9c68687e31732006c124800d039e34343758ba697332e64029805117672ecc20146eb8aba0a62124c7d31732011c02a805104921bac6518bc719d11bae675824984922e9c30e80190036330469381091a2a373c5c486eb16aa0a62693c0511c413306088811900a2) (ReplayFast.packedGroup 6 0xde61bd83788b9b156438142d997460b642e385cd0ae61b640bd891d0e5a2ab4506472d8006062c82380568db3173455185fd0ae6171c32e817a8aa7154c36c45cd975a173439688a5096222d23ffc4a511691fbe44f889a8f0f22c425588cc8adb076454242d9901e05ec3ff85cd04a617843858f97107218643c3856d096a0b6466485fd1626226a2b6c78702f620e430c85cd0bc21c2c7cb85c70ada0ae42b9894f05b11e1e41c85cd0bc21c2c7cb87ff04a605ec5c285c709621e1c66485fd1bba1fba389c7130966210a3f8c559148506660cc8680840f26f41038339139d001e12180068adb20043f88845102111d623a856c939b28ec6698a128ebf1d7c5b8456d974e15b454449098bca1c443168a5909262972455c5e50e2218b44d8488f8c32253a39fc73f1d1d214625a881c836f1c740db800a845f1c74005409b80d2019404d822e811b0234278484b84361f8a0aec15d19d1210e3f884b10fdd1ff619182ae8db322ac256889a886300f4425442f885e21042188842885f10bc21688508cdf3984707810d19a9130617283d288df1b6433741078ffa041a235c46b08de02844844305860a130242ec85d16f51dee3bd84b3111d26c64af859292ff12c44d8489f894a227a213c4270159223e252885a8ef3223c3bc8c9886f30de4278493d939a25fc49e49cd9e32340c1af8f1a92ff0d941ab8d049293330c4a48e7092d7257c2558c5b192d257e5f18a88909b370c11847fd92be25ac54047098ffa29cc254884c88a7114c384496b862a0c6452a495f862e0c6451c49518c2a0d324a7c5fd0c2525261ac8e72927b341c1ac8f1e921304941c048f38d962d02476c57b157923ae2b3814485b7027c16d48df89e213b406083f3084923766f78a4d1a4522860378214829305245df488f96ce044c0868d9c90f321e4447836506c2347a447cd1106ce3caa198c0270661220e73d8d11021a38d23a6c1890e9921e67968f3d06c6348a3bcc779196505260a481e9127921ce20487b490df185c537485999b60d5c66c482b9d462f247444825904a3372413ced51da60d6467348259d760d6475e481787e613b2406c2c9058a0d54163478b95261e2c5ed8cf8900f155c59147fd896621623c5c78b06aa33ca3c6c2f505de427416d477b909e12a453a47138fe212d444d458982760adc2c484b90e951c3e40584b312411c2641284a913bd1b3641584b313cd055617081bd02a90e8e12d83a30dd5112e4e6844b0e511a1e566819c8cd728dc25884ab149d114e25984528c7328f45938a9e878b1c5c1e2870f047e19aa315c4b3100d154e25584b11141154643784ab10e514be25689a48a432014259891889cf23ac25588ec88a71294413439b892e060c35342af8ae22fb41cd42978b9a1cb20bdc6c902f60a5c4a8845311060abc4a1445382f6250c0bd829708a6252453c896a88a705ec14b89510bca1c542a484530a5e205a229c2b502f60a5c4b584b112fe257c1c8c13b11250a5e0bd89430b9a177c3858f9702f6302c54441af83822d820bdc17b035e0a5c4748885055f179438a85490e22199417081bd03e2044c2a9429791ba21e40de855301c6253a0bdc2970bca1c542a4817b035e14bc40c429782f606bc406417b82f606bc15e8ba112c202143da84050c72230c484816284b310143da417b835e26342f2870b0dda1b6c27b825902f62d3c47081b9062212c446f425989ee07040bd41af84b217342ef87150a921c2c7cb81af052e14bc154c2a910150a5e0d782590ffa15cc2e685df0e2a1524388862d0a421c2c7cb85dd052e106c29785930af20abc1c88bc31816213a1c8c55916422e4c789836d170d0abe40384e70ec109663fe85cd0bbe1c44290870b1f2e177414b82590496106c76f8edb05520aba19bc78d142632742588390855f177444789408553302c42288b484b306bc3fe85cd0bbe1c4431685210836164c2bc82af0b9a177c38486cd0d0e250449085dd052e24b412c80f711e2114c19b82a90ab2121438942a98aa20aa2157c5cd0bbe1c2c7cb877b0ec218ac20a8b9901ba1ef20d7c7fd0b9a177c38885210bba0a5c0d7824b055e106c2ee88f91db63b7c447c55909090abe2e685df0e163e5c1298cc91816223a0d7c8fd0bba1ff414b85dd035e121438989ea835f17342ef87110a42106c0d785730e163e5c15741af93c606bc4f447fd91e61ff42e685df0e2a15243858f9713c21f743b0852f10091ff647987fd0b9a177c38586db0e4a070438a85490a5e202a3fec5cd0bbe1c2c36d872511e607043fe48f3954217342ef870b1f2e23cc49f8c0b108a1dec45648f3954223cc2e685df0e2a152451982df05822892519caa1056e28cc4c0c8bd13012a862e685df0e161b6c39286ed1a3a30fc5508bad92422ade258891091e727842e685df0e161b6c5a783110e4a06e427b86ed1f2e2eb42b581c111e5278655b89e097871774242871310051ff63fe84b311e92eb65d68891108a23da5d6c72510d707040df886a91e723cc25888f494f3038c3f34a37946e12b453c4b518952129c41f4b2d881a228255bc5cd0bbe1c2c7cb8c0b11ed2a8655b84f718e206e4188856a8e271c4c8258aa091bf15ac46f4131a0e204c480746b793f61ada582c61909e1011e2818046917b009c45e49fb89fa2cb213dc29104f5))) (q (q (ReplayFast.packedGroup 6 0x30ac63e49e194ee014a4efc1bd03af285c0eb887e939f241c81b89a291ef0a4c2eb829891231b9c15846a587760c7e1aa831e8a2f145c3dd431f8c6a1a947f382f901260c7c2958a0a90d721ac47b81bd1121273630b812e9313155c671496d80ca01ac1e9494d99ee33f42488cba924b2624255896c922b15c45c8475d85761b0e30c876e87b71d747bb434387b61b0c1a143db87b60ecc31d410b922a362c492810b022a326a492cd8b171632020aec15d0892381c6898ca28a7314e44a68924896f289c25b8a088663004419849518bae25424b3cd7b18f20d646bc495d8092013c67a494f88122cb216cc2d91d21210e2d9884287d33ab41f48eb48fc301a43c987e0926f157c0a2492f8aae0d42492c3fd09dd242657286ba919f080430048cd8b1603ca3dcc2bd0f7108d615e8575010a255204cc5730d8101f615c8bfb013201f411a44ff8ae613fc0e2838e916317f4124428b8516170a0adc12902b522ae2eb861506a10f3e6238ad11f420f3a011c0231f420eaa454c8e50ea91fde19183290dd5039645980e50fed1bfe0e086fe80fb01f4056484d837e07042a843ad8c96059a006c00d1f1603fa13dc25b059a09ec625430d861a0eb211ac2350472069c44d484b8c12184417a42ef957212ac54542d185760b4417748438b7a17046ba4839926e12ac48f482d93ca12ac4f745238a46110a32ac2f30caa0f5240dc4b71b51205e46784ab11691a9e6d9893882b71a9c0ad47c980ce01a403286bb046d1e36167817a8983021415e88c30982058a3a6c08507930af451843c7878e0f22398cf770d260ff456c450182ce13060678630859f1cc428082cf010a329c260813b010a15d44618ca7019e1cb660b8631184d13063988501059e02142ba88c3194e033c15d84c08bf3407c0488b9f02e5130651880ed00261b02238c37b06fa2f52167c2cf0e5a12ac3a6439f819a1d52167c73108a214042ee8507059e02142ba8ca708e2060c26082e5073d13060428ca7030615d42288497098111c630c8ad90832159c47585f91b3d0b3e2808507059e11545828419105a11c43a6c9211aae22d22fcc29518750b3e39886190576177416782950f19140621381b90e9a17e428089248bf317943858f97084e06e43e486db0bf11f26486874d8e62141c3a684270bba1f223f7c02917d11f2615d82951462088c02a472d8e5a24e23acc22b1461128e0c184a28e9b072c21347319a3a1c3a1e2c38b07891cb66ab88ce8c03140c45844c78c0217f426384f10832168c001841720351c9e304874c89e7114427946d584ba1cc2213c6d500a625621d2c451074a109a336c66d0dab34745d6466d80a62882328c2cd1096251a16dc2db05e113962cd86f91f2e332214bc98d052e234a25bc31b062e284a16cccd106b23a4a15ac9051a3a243213bc2770306133a0dbc1e915ed035615d894e80a70ad406184fb036e080c2b98b9300a60b642e380d5057a2daa06aca230d8200fc06a884d046201e41274475934a12cc40d4445857a259a15ac0c309f606dc101857317260b642ec85c70bfe096c15a8a8f0bfe176412d86d5007e059c5b541b7818606dc2ac80530bba092c196c2991dbd06de02980c30bba1af42f2870b1f2e1c4431682d90b8e13ec14c8415036e17f42ec825b1aea2dac0ee866c8607028436f875885cf22a43f741b7939a12c448889ad10fe22920dac6f514f504ce12d892f0555030e36488ab09622422060c81709e1023614c8f1280a70b640468b6b0576014c27d87f10ab20fb45c985d919c6030400e8fb5116210ac19085c70dd6267431e40c18bb21732029cb6b00a6030404680c305c62a8c2b985c7097a2ab42db832c81872dac02982d901820b342b982bb011a08c418181f315d606d41bd8475105503060298b6b0ae62a8c15d85c7155a223c44f405385b204cc16680c305ce093406085dd148a014a061c13315460b641668fb505a22dac04685c708a2187402a8ad904f209d413e8415117a130c0db80ad00ee030a099c65116d6023416c8aa3213a1dd42ee82a70266014c22284e480a712dc2ef87110c5a164c5d6895f0962014c4d641338e4e04cc20f8ad88ca32dac3f18aa2860715cc15c8303046112262de85b70ca111162e48ba6865b080c1bd8ce28607080c27f8208811b177421e808c85ff000c171818a8267312c09986a3099d02362ee8b6b011a15cc60d8f89154615cc15d85c7155a223c222816900063eec3aa408d954602342ee85450c321214278427785762842046c2d90b8e210c27d808d057609dc2b982310472080c03f80d484ef02342ee82d9108609dc60d82ff0842290c244882b0a860a8c3e442ff8c060aec02a87e304ea0b3416889c31e921d5479c8495089d09de421808d05b217642e385dd060609dc2448eda84ef02342e382d91086176418185dd1f120aec27d84890c620b2c0b385d915d200fc36f832d0daa0bfc13b855486073e2415d80550fc61d5413a86311f76059c01f86d4811b0b6442184fb0b8e02342b982b9046208e4101803f01ab288c1968209060630d2046c83905b203ac42180d50bba18647da8485011a1cb2458c25d12b903562ec825b059a251c625822101aa364244fc91d0005226e1668208908717742b284851dc91e1651787848e5b2594381c7ed1b9d1b667c4863102cd) (ReplayFast.packedGroup 6 0x6fc43841a9849606a414c8e6a835306a412582990232339a0d4c24b0352157c19641a98326179438a8549032221ac170824b0a560a6476f8edb0ace0dec1ba837d1da63b5476c8ce70c4635c4089810d1b96190c70d4191839606420c9c1cb06ae064612582991d0906167048cd1021a39720bac1751c01052e3948b6c828301940348aed02561d12096c24d109502de2b6896e81470f2c11d87cc80a30fc4344402f805e3992024cfe7068100be66b802f02323acc0c981131b7e1924024819101d606140a380ab1c8e3ad406680b70c623aac01990710d0a0a2444b85d7182e1b5c24184851ac21aec1ef82fb074e3aba024cae50c9100be0c98eb5022636fc32480cd016e17042da81411ac200bc0e6826f050a096c12e8ea90c623aac0fb80511d5a0fa40d48eb502e202dc0a58ea91d6a01240d582091d3a08f40964051819a2f745ef80ff15ca028c723814b05f63abc18387331d0608240288e9c83ef03343188eab005e0d4c595836305e63ac43498ae51d5e1904723814705f507360898dbf209619220d5c1ab005e073419e86a91ffe01c4105824d1d3d05060898dbf0c861922096c29d00be050409641e787762f0434f41939cca064c66b41cd9cca335c04f8190835718c475541a995ca391a0cfc51d0d29064e32481130d2236fa0c8c6490226192c6df4177969a2d2c3094169810a130463341239f3e1c1c21c400d801a082c42e801d001a325c35389df139212ac4dc40a5837a1c2c38a8f9702d101f615b825b0276121c7be82bf03e632aa006c177001a064442e819f102e02641398638801b21740d4800d0d46067c40b80850aea01f42d587b9010a15d415d8247112628c409a812307422f9203ec0a510ba06a400686a30bfa067c40b808501320aec03e85bd0b7e16c43438f7104122cec653812302722c1c225850480fb21740068817033e15d404281a90bfa06ac05286a3032602640bb807d01560e8420984650caa176421d407d90ba003440b819f0aea02140d485fd00fa06ae17587b880fb02942ba82bb112601f409a87208353003442e819f102e02640bb8985059e0bba0bbc1a9033e003430b85c510ba0aec46085fd03ce232c50a81770f0e154412a884d0e5d06a60cf800d11621ec20cfc00d0aa606a40e68a0d0bfa217415d819f0c2e2c4448281fd0cd506a650685fd10ba0aec0cf861716222414335827b03ee2d24486419f94a206a43858f970356067c0fb41ab941a217435182cf039a241402981b90e562432006c00d154506a652885e10bca172c50c897d095a298a0b2c16503e61c620cfc90d206e06e402982b4801b00340d5819f0956205c41c82190352095411b81c10e5e2a1a0d5c19f102e08dc255828f1a3a23d20cfc00d102e08dc0cf878d10ba20b449282170355067e00682ef001a205c14f885d04b6186c7ab819f0f6109ce68e8272853f205c11b829f1a3a139a14fc81710ba118449c87730fcd0a3e14784e109ba2faa147c7b509be001211bc85d0132261208fd03f0cf6402c12a82bd033a07cc150811f1125086652882178322086442e41ab835220e41608584835326dc25589c6801b205c3d8885d154608643d8885d1546029404c82bd046e1fbc3dd800d160e00aa006c85d1546026405282370fde06e410b85fd0b8a069c0d581a503522cec7d5899b05ae064c4a9896b053e175c006828e853f25a42878986846f02142ba82bd046d085e42e8aa3010a15d415e8219042e08de46185db0d81085e42e8219042e06e44e489f1093e1a9a10cc2bd0721085e255826f10ba379c35389f10b0a26e20fecd89121907de0fb897f134d07de255852e832717e45b78fc5167505de44384ab111105a613685490a4a05a20b9c1bd0df21bec3808f970b4e1524136816983e2044c17040c78c8e013634c86f91b9900e62ea8484806f17542114009972e36ea003c1450072001c10b8056800f17fc01c8b83013218142fe85bb0b6e16bc2dc83b10ae6082c2b18323018e081414f804d02d208e40fb8009006e0ef460485f7059203cc0bb800682d3086402b40398b6e2b5430285fd013215cc01c82371382064c0b480088073026401c838d00ad00e628e8099076215cc37283d7205a0e2c07981f705ee0b140638103009e0fac01c823f0c7e07f2091c17302460eba04cc74d11860af444980cf010a15cc260872d09fe04ec04c4679840202022c2c8c301ba19e481f4413882605ca0ccc845037a066216dc8df0d7e0b6c21245638b8e0e3c30185c28aab1eec58385551152073a288c0e30a2115563ac81ca88ff1f743c68b7c87cb2ffc602415d82ba20aa1dcc90f037a228a17dc2fb07720f942c2807288df11f457e841908dd1196232847f0ac5072658381c88a8f305c0b3435786ae239c0e08874873b4274178435791ce2342014c18b0bfa17fc1ce89ef0dbe00542fe85b70b5e009c014805700120cbc7c086f505ee155440682c506ae05142a382ca93df00a40ef46df8052077c2fe85ff13de0e76813901f0dbe0e7400149ef8b6e16bc079865b0aaa0c1c50247fd8bba1ff402949eb8312063a35fc615160a2dc446f83f3191641444e686bf027602fc65349e991be1f8a497c5d5125d279627d85570baa3e8c66241eb83b207ac42246e18c8e1b82272c7cf09ca164a4f1c5d909f627ec6e48329198a)) (q (ReplayFast.packedGroup 6 0x684429805b01be185c2ea84230aae156c50d8c9508e62992070c1a101d6038401f86170baa108c2ad8a1b00b609ac48940e183420384401403f9f2a068408a8403034203ac01f40e181c2244a01fcf95034200fc08a8149021e21544948a9701be0704138410f83da043c230890a821f3e540d0803f022a052408782fb01be245c429410f84e207040f2897503b236946e2810f1b1d05264df904b20e200940f1814910ad045608a86171f2a157421185b103f2338c246861107b6403c84e823a83f33e540fc870720e20f6a0fcc617022a157424f842283db045430b81ed0aba0e5421141ed83da072c0d08621148e07e20f6cf95007e07940d081ed11620f6c4df904b0292200c409885510a610bc14641ed9f2a07b417b83da83db3e540f283db209607b201fc1150342185c7ca838503ca00fa1c2c55d08460e142d883b714d615cc671876d14fa312201fc1a11f2a00fc201c6210f760efe838810a807f068401f83bf07b706841e3c0eb02150efe0d48f95202241c48078011004e027c0558087118e092201fc1a10c2e3e5401f9071078e004415c808e807f06841df803f1b822eca1dfc11503420efc08543c7a0e208ec0088dc0877f190423541f983f209220e6c1cd1022038c3fd41ed83da100a16dc51b0ac109c66d18db7021e363208aca1b04e206847ca805b05b60bec0ec8f9503ca337408a8cbe85f7238c06f881285f3068407542db9436016c0d080eb083a3252138ca1b0342016c494885501be286c0758a6704d711cc64a41ed9056045436841a1834207b4135855b153509ae0f686170846175454d41b384a60b220d0c1ed0c2e3e5450d81b30846175449489770342094c02d82c9117506ce0d9800c835709940d5892684cb070422f41b383520aec30b8f95018206cc609802900ae0b8c46341b384d6171458283c70c2e03045b88f9503520aec09885e91436180c2ba857103760f2c1df81cb0ac2060c5018a2f099e125409d80ed07b606cc00981df04ca122429982db05c624f402d87b710ce09c43b28a1d0ccd0b6e0e58bb284d70aec30b8f9508de00345b88b050182304c46f81bb02b227320f6c5c50a560bec50d81ed034215842b9846f155a00320d0c2bb0c2e3e542e284230b5e367c0d0842108a2030416d41a183423e8443c41ed85f614ac15d86171f2a09ac2d985b90d42108c2b0876f03da304c46f81e50a362eca0f6c26b0b720aec30b82fb0a5616cc21185610ede286c7ca892d00b610840f688b7129e11da0f6c1bd05f207640f6884485f3256c256897284d70bec50d8f95035224b402d826b05f2127407181eb12c50be650d852b0b8a21f445381d908e6038c1658def1b8a17a45dc426b85f6286c7ca81a9125a016c29582bb0c2e037424e887d04a6076417c826b038222e425c876f059611cc45344b98c2e27a450d889d081222dc210847788ee346a24ec1bd09b209b217dc2fb125a3e5445f81eb12f5106e60b859d16b218c4598848c820b353c08242fb85f615744968f9508350bee4968f9505f615cc20dc97b15322a7427a8837102a106a17dc617084616bc17d446f85763e541658131172911862588912835306a47ca88e908de21bc7ca849c88b31eec31b41a988de3e54437849d0c2e3d747ca897b08c215744ab845908de185c7ca897b1eba15744ab833910de06a2230cf95131a11bc23087a088b311644b741a99e062b6c0d48f14893f16bc589449d83b207940174489904a21641b2835f1d7111be00684bd10de2c5a232c4b310c1118600684bd148d117e0de88b8889729b42588a40887709a44a144338e4a250a209c5d516890fae02b8007049508162ba8c23116216dc0a282050ac21fbc1f584130006231c7c083fb1f4630ba209d02720123e8c4a943eb8522062a1f4cd1d144d0ef633f870d1686099a1d7c193189d0e9e0c9838a866b1b6c0e08334872315741c843958b620eda041c5ab01050e465b4846e816b02d4554433d8b620cf21c6c50312450e2e27d898886830af43e4432d8f1e0cb219fc611133908be2e3822e810716e4041433d8b5212220dacb1b03690cde2fe80291491064e2ab89e513f6064c7cf4137856e27f409b8c76865b02ec19b43078132014a17dc2bb01e10be60f28cbf19ba04540878c851f66327a17bd09d201d0bce02d8ce085df0c84590413388be04ca16bcfab0d890b260de84d919910b1667385f119d90b0602d82b5838207c4322866085430c5c0e087d7035d0a7e649859283cf02d40f3429d90ea038c45942859602110a139ce7d1cf60d6466540378aae00da12ec47d001908f65b4800c8477195c1784237a0aa0a5210ccd5f1aca07a463d421789fa0e3a0feca0118c107de61f88d3037a24fa098d04b0261073607080df11c106ee0b184b9014702fc051415983121642073c14d0b462b62067c5710bfa171c04c801d155a05ec12d8bd1090d00ee01d80cf02b2039a0b2c2bd010a05940ce41a9931e15ec4c841938ae6068c62785cf008a3fe20c8c57b072903d61b78fa08197064406581a9038206aa065c193049607340fb8353032606a42e588810f9e0f842f0870b04960a6476f855f06f60dd42958ce71da63b544ae80310a120be419f86a9038206fc0dd8737093a03d42198e1b0e0a2b940658e5283ef092c2b3832c839b0a642348eda8357) (ReplayFast.packedGroup 6 0x6744f6814f154a016c0028597031a1bec42d85a70be607c41b481b9037a0c4446482030b6e2d520cac2b71825053e20681950009008e02d814f13061a5c0118aab0ae62abc2c5824b0af63ba20a7caab029e15cc46481eb1269053e0ec826f029e0bca011caab06a62a440118b0e833b11cc53a417d94ea054e0a98ab102cb347449a4153926a054c0e08165001a11045b486631555054e50f831902a606e40e188c90ef631742ba82bd033a2dbc0f984ab154a304c557832f0fe5054e2e2858f02a505962e28bb102a72714006877b082a185427c4151978a08345fa41438eaa03aa088c91500a5034630c8ca709461e12064c0851405018e06e816480c3250c4878809126623bc1c9887480bf18441e685010d75017602e805f0fca018438b405d8fca017c02e80618dde1c3404e405d80be0324031805d00c21f6c2b785990b3e178438587150b0e3e5c2a482110e8e1d6c13482e104ce054c0dc83070e69032602f80c90bc2017c2e587c281931df406480d10572017c16787db022218643ea84ad0f3e026425787348223054458840d180be0b3c385868b01a21d0c39c811100a61cdc39e8b5b0966129439d871f019e1d02088c70b1f2e06e45b0873681931df4064870a81a31c2c2c387c681931a2c3ad8b5b0eee0b343d984b3094a1cd424387ca813b1b242f2405f80be1cd425987b280bf1fac006806300c2034415e81511826027410f805f1cd20324767811919c9017e0a885c50c2a367c02f814d02f9017e2e2861502a2367c61982bd1826087c5aa805f00c222f40be849715de131407f8df31c96018402f8e4902222da423e858b1c9e3944224895f09621e52088c05f00c2050c726835519721dfc08887891c9d05f630a84ed09de11f40a1409d8b8a18540a88d9f16aa0174030809d15c22c2461986f302fa125c6b78ae51a9a11343e1417d961230cc379861500ba01840a68c8d0b46359c6b684e906aa11f43c4877e813b0174031809d057a0544609821b1ae5027615e81511826086c02f805d013a3562064c61502a205f204ec1510b8a18546cf809d027605342d1817d09d102760648499092e2b942e2861502a2367c5cf8b8316aa02745dd817d88fa069204ecc3300ba337c1d4830f185e1f7c0be81a1035202746a841a980ba111c2268d811afe361423e895f0cb60c643ed41a18f2a12c43d1417d9ac6361c2968d828193300c0644151962a23942ff8209162a074c031806116ba300431983f9180d034630a806300ba01840688b1520662c2c6008f6b07f213ba068c0d1056e05440d0874e82a31d6c07181510eed034630a875b01a2068425880e302a21cec3b3876f02f9068602f80610e7a1dac0de81b082fb017403080e3042605443b840d18c2a17143ad80d10e7a05f43c884a713021e9a068c29b096212940d0876f09f203420d2c5c516aa367c0d287830f5e1eac3c88717062e307a0d2c06300c212c43bf87990fe61e6a0bec76f0f5e05f43d540d181a21f120d0c76701a21e5a0bec05d00c21c5c2658adc82bb120400441518d1a2d6a0a4c5070195043e48f845d125504166e58e1b0212339a07bc02b0dce3552060c7211095027e82982f480a32cdc59c8612807f1a9436e4029834a3142004c00d001200a430b8051160a030401f817d140500fe00480510c2e03047ca803f01ee0aec5828b710052171460b873103da2ab446f81bb02b20bc2028c00900523e541e3900f176a027c055842509d5002630b8f9501ee043c00487bb0291002608780090c2e13b401f80c11f2a06a407b8b6902a206840ae82e905c6041402881b30e42060c65380ea836707dc25041a19f2a07920a8cb691f2a07940d4810f0012185c276803f098e3e5407b80290b8a057417582290aed043e30b84ed098e377c7ca80f7021e1c1c0a4c6370215043e014861709e2107c27684c71bbe15740878b690b3a2ba421185b11f2a03dc085841b01d5043e60b80518c2e3e5408740098c2e13c420f84ed098e3e540d48b69005217140a481e500a2009c00a80ed02a21fbc65482eb0466280c523800882a3185c2788c91029213b42638ddf1f3e05420a4cb690c2e052409284170ce100a60148f950c2e0034087c0f7021500a60758f950c2e00fc00680f70052073408782bb152a2dd425086c310ce2fcc3e0886c805300342ba82b9007e185c7ca8c1301ee00a2087c03f0c2e3e5400680f7021e0924014c1b3083207b40d080290d5506ce30b84f0821f185c7ca803f001a03dc0e681b3152a043c25041b39f2a185c01f800d01ee171401b83910ae20f3c0f68aad035200340e680eb0ae2185c1c8803f006e0f3c2e281ed05d610740d98e88839b00fc30b8f950b8a072c3838037072215c483883cf03da2ab40e641ed859607ec22482c6839b2e247ca83be836706f438141a185da0b2c22381fa82930ff4359855b0c51045607586370e0e1eec0038d9e821f06f44338bf3113103de5da84ec81c303dc433403f807e185c2ea84230ab6286c02d80e1021e0be401f86170baa108c2ab81a11f2a04540e581c1190607340d987ec822b038408781c1007e185c2ea84230aae156c08a8f95034200fc30b85d508460384087855b1436052427b8d8905f6194a0a4c979054228fa08ac6170b8a1d4c102410f85f2038401f86170baa108c2ad8a1b0aae)))) (q (q (q (ReplayFast.packedGroup 6 0x40dc0dc838f0fee025404c83290b8e17647da860100162322072c0b1012a026444680e5037a008a072c023012a02c404c809d022203944434111813a1c2c7cb814e81cb00343888665014a07c44cb80010eb902c60588023013a1c2c7cb8053037240dc0a789a48163008c04e870b1f2e014c0dc9037006612c4439899e812b008c04e870b1f2e025402981b9206e11d42588850812b00cc35e8023012a02c2003c0071bbd02c64dc884f013a1c2c7cb80df207d025604e8023012a1c2c7cb80e3207d02562b884fb012a06e41c783110966207c21682410c5d0256011809d0e163e5c81b824104d900ce058809509f60444019855917fe008c2ec80e50bfe096c4e180e91f3e1c1c21c81211f0a04ec4ec4121804602c427d8111006617645ff8559012a039407482b713b103a612d82cd056604ca072c09d0e163e5c0dc903701d226bc07240e9a06e265c258899481cb02743858f9703721c1c13386370b36317c0dc903704da41b440e82bb02c202d657287788163008c04e870b1f2e13ec08881b9206e2ffc0588d5d0ed102c636485590ae6051427d82ef0222071403980330b8e1ca437b874b1ec60a040a285dd053223746ef8482812b00cc16e8d0a811f21dc50b88f0804700345d6808f057e008c2b885c7013a1c542a48094804717f40114095924212cc16f880b155a23f2047cbad0046023c04c84fb00e6171c2ec80b10746025400540b18ea212cc39140958bfa377c2ec85dd03ba0a64144408f8046023c12d8b8f0e1d023e43b80230bfa15c42ee85c712863ed438788f1155a07d412582991d85008e011892080e7071c56a805280471294011406b85762ab40b088e50391019e0dc83bd0cea001463184a703e629744a389df1359017602e868e80c3017464e404f80ba0482023c05d20b900ce2ac8bff09f6171c2ec8c3d0066019c1c68a53008e06943f88b9307da338c19086110442050431e86eb0e52036c069833f086e31dc6ec808f061a018450780e4808f15640338047009e0fd427d81c2809f13ec2ac806714a63c1c1c68047070e013c1c14067808e0d1c2c640478066156427d85d90c9e011c033836b18ae151476f40678ab23c3c1a284fb0a9a2ffc619806b06da019a035c5591e162ffc27d8c5707563bec110860907661e4c4978a5a80cf13ec2ac854d187a171c2478389064e1f840a5863d01b2034c185404f8ab233fc1bb851f1e1e013c78583fb07c9013e05c83dd0ab2013c1a9852b07c60bf43548fe705863ffc035825b0daa2bfc14180671d9a3bbc0ba8e5880d7156461e84fb0b8e17644e1806b0c7a0c14032848b1afa0e5c058806f016901ae61e80d901a638bc0848dd8806700cc2bc86c915a61792019c4fb0ab22ffc1a985070bb23c5c2a6864f068e0d140358cff1e1e0f843648f1306da315c77d8221075200cc3c983991e1501ae1b886c91e2500d62ec84fb04b617fc2e38d74805717645bf825b1b26150c2b3824b029201cc2b381490bb22dfc01a853704b6014c2b882af062200ac0338069003e01940358017056203a414383d3080a11ec2f2871109aa2ebc1b4402b8ace00d402982af065214dc3fe85ff04b617646c985c303ba00ac00580db012a0a2a07cc2df08a502561698053065215c40ee825b026e31dc305800d05ca056c277407395f601ca01ac56702aa17645bf824b11b617645bf85431daa075404a82bf006a23ec16f85d10d360d742d381ee812b159c607825b1386176460684fb0516150c0ee825b0ace30341108095159e019c7a58611056e01cc09f88651d0a2fb411784b506520ee2039cc0f0e0e03e44134035849600d40de81dd0a863a140e88826806b092c4ff80350a56159476f4035805e096c56285d905120afc0de82df0d323e5c34e862d0b0e09bc107821504da1eb40ab80350cb23ffc6698597081e01ca0a4c14902ab17645bf81cd0aae28b20a4c9070292289c2ec8b7f039a092c44c89d709ca06f474283bd051e147433a869b0df63b4c10a81550b2e0f840f341498bba17645bf8148839b092c76f41c38bb216342a541bb84a631fa0d9caf3068106c62b98007113d06a60de88a0834b24bc3048c4e833b17c43c5417d80b60da419a86b082d325c40b4870882a707cc63140a784ba0022002c0a7156205f40028a1f14ea054c553855d001a0dfc20a417d814e2ac4002825d143d008e01180a71562175c0028a1f0aba05965fb800c814f24d40b280a7037a23220b2cc750bc21c2c7cb8a75029f038c13640a79a3a2a9c53a80a7082900160028ab1029e0594553414f926a016c0028ab1033a17943888665029e06e40f8414f800a2ac40ce85e50e160d4c02982af14ea0c44071862f1736118a053c0990966216a002c0a700b600140be814f0d9e24d44c18253034a15cc16488c8834b0d4c0be814f014e001436783ae82fb001405385570601053e00280a7126a067453a829301c62a44216814f071615cc0dc81a306220a120a7c005014e155c1a989e30829029e553819d126a07042888a74804705f4553400580b6001455382b51269001655580050ae2292c55784090af6165437d85f5014e2a42002c005004600242f8805b1556162c557857b1a01001649a89ed00b617140ce814f154a185400284050812292c1f586130342092c7d5822703fd06861628cea800b) (ReplayFast.packedGroup 6 0x704322403f9df233f41ac8f04806307042884029837e07c2010c361006d003e01f800f0b8e00a4018802100a217146108adf17ea2f646068c290ace011460a837b00810116295800f0b8a011460c80930d5a189c14a826f0f59011600783750083309400785c7022e1164599403f80a2003c2e385c5007e072c0d3821d04161ba401680450082308456f8b0d182a2ccc36e83bb06c630a418f80371832045c1ba8c24807f00a4018c00f018e2b7a014c00f0b8e1714014855f185100a62958051001e183c3068c2918422b7c2a1853d01723064616835d005200c4586803f046206b460680a904fe30445af824502f2017402c80cd182900fe00780511852150c60c8c2100522f142e381f68063003c6148c21017200a45e2803106ba00dc2e3860f0c0e1714306806d0472032c1ab842707620f5c1bd8c25007e054404f81ac807f01d431a8469009100a600785c70b8a01bc0b58029039630540168b0d041600fa066c333183901be022816a80a301bc028837d01f5031e5e2800f03d22f62037c00f0b8e17142b38c2880a3003c56f8051001e04645d24051801e3092010c00f1852171c2e2855e801f008400785c5087a121463540219b26003e028800f00d200840328af915d9014602880c700de033456b8b9d0242048a066c0fb00a2171407c80cd01de03f40e0810e819b03ec02885c50b8e03e41ab80cd0b8a03f40e08bd681fb171c2e28a5509622a02077c6070b8a115458c80ee81f3031c21385c701fa264c07c40fd8b8e070454680f983ee033623888c3176e2bc407c810d16e5031e3078dab146101be066811080a301440758a471595014606380eb0c1e181c2e2860d00de2c94028810d052a09fc58f406f8b8e171423f8109022601bc5d440c781d6171407e80c7090603bc5db8113168d03f62d285ad0b8a281c11b8298818f03ec30380eb026613c41ba84ef06f2171c2e2860d030e41bc088802500221ba414c8137080203f439080bd07be109c5be80c6826f171c2d485a50b8a2dda099c0fb0b8e16a42d286070b8a0df4276810b030e024456440f98c1e2b941cf40cd95c62ea430786070c1a03e4089817f00a203340a141119752183c303860d15c603e4089864b00a103ee61d80fb177a04442e282950b8e09fc07f8bef0f7606dc5e940fb8c1e181c3068c3b01f603ac523817681f72ef430780fb0eaa05fc08840fb8b8a0a545de80fb022304445bc4121973a171414a860f02260484594817f01f6050a091c1210226192c59441218b8e044c0868b1f08b22d5a07cc0f916c504460868af681f32b8c0868ba881ab15ec55f40cf91da2aea063c357165101be13f8b52806f03545148a1b120e00dc51380cf001a18542e28a13096212cc0888a091066001427c85fd1346367c0638898806f033c00689070c2a01bc62781a3006e06e418884551426038c2168284809b191402640e98be236c206ac0e9019e185c03785c50222001406a87d881d303a407c86b88223129450940f980de033c2fe800d18260af43ec40e993ae241c44c8a2b02e6124a063c9df145501f62ff819480df241c0638a270ae201bc03e89d50962279a03ec6110c06031c5138609162222640de807d0c22180c0638a270c122c4444c8571141228ac0eb84b5134620cc0dd84a701b704ec002407d8c22180c0638a270c122c4444c85711412255c0de80db096a20cc03e80e5894e0012063c0e5113201bc4eb80c70c8e1b8434c86f905c20b7c2cb824507c20cb2072c575141212c4509406f945603a42b886110c12180c58880e5019e241c4ab8899141206640f581bd00de28a441985570262064c33740e981ca289c4838d8912ad03960728573144e1844067857504f60a44304813d05a203a402a832b04520eb425b8be081d3240c3f48b490ec50396067827b01b728ac48389a313be2262067c907145a0fa43ec8a2d001a241c2688a2b019e275c04e87110e2a18b42a482e105be164c2cb857f0afa0cb2067c09d0e163e5c06781b9037a014c04c8898819f186413689cf01ba32c43de84148163001c30c8445166a1f8c21881b0812b092c742408d9b6217c46dd4087890a0232039c19d02d900d60d987208067062c82383368057155c2ea85ec804705ec005c5d9013a1c2c7cb85c709f6008c04a85ff04b6170c01a820b0016014c0dc826d01ba048c3de8b6a8017176404a8035041602c4019824b0ae21b242ff85c709f6096c2e1802b071e1ff419480730c02021c21b800b04c225b40da806509c62592043c25b013a1c542a484cd0872036c7be8891056e0afc07c4073804600d404e870b0b0e054a015c033012a00d410589e3005615c42ff85c709f6176412d85c31f3e1c1c57d851d0872033c043800b007a0f541d084991f0617fc2ec81fd18c209e4181403580e6039401a40878bfe176400981dd034e0c0c04383d707aa0fbc24c81fc81cb00cc4f185d9012a02c42ee8299005500d60398023012a02743858f9700a606e413680dd0e261ef4173402b8bba00ac01a40b181d22dfa039c5d909f601cc04a8d5d0b8e096c072800b016202643bd40e5838a233a058c5d909f6025412d8d5d00e6171c02981c50016105204ac6c9004602743858f9701ca40dc0de8095016202643ff80b10066044412c83d0822302c42b884fb004602743858f9701ca)) (q (ReplayFast.packedGroup 6 0x161c7cb8023096622d4031870e80473e5c2c387f910c6172458b8bff17021c3c15485e510fe318c40c80a5104207cc4a386cc800f013c0218099013a1c443168007162e26c425985c910c5001e0278043000e008a027c043009e002c061405391b2172446a404f8086014c0dc804f12c21cac488404f809e010c2fe817b1bbe014c0dc806700d61b2448085df0e16161c7cb8b61103206a4442406b809e010c2fe817b1bbe014c0dc806b0d922404621872b1295019e02780430bfa05ec6ef8053037223a44a184b5196a202c385806b0b0e023a027c005009e019c0bd802d16a1019e021800b01ca29742e48a58809f00140278067094e2292027c8350086014c0bd86190576039c027851b140a03e2027c8350086014c0bd82bb160e051409f851f019a02143e68a2f009d021656c838302520ff413b40678086014c04e8005094e178c052806713b9018e0de826d02ae0852027c7cd0c6e280a021c043009e2c0a021c063009e010c01680851565010e027893f157e018c02182970ba6272a042c04f1b69018e2ee80cb010a013c03180c70009018e0bd809d0e2a1524385868b1f2e013c4fa893f05be018c15f848713950216027895880d704ec15b84790ce5013e3c68085094a001404e870b0db601ac048809f0a161104027850d037219b415e8313063a12c43768f9708560af410589ad14ba1e74488825b027609a47be825704020f142c4409f896201ac04e870b1f2e167c27b89ab096620f446b87bd01ba10ea04dc0fd001902460358085012212c452e409180d6027438586db010a3e5c5a78db9088240fc48840859a3a2482035cd1d00d501c6579809a80d7027438586db12862d3c188843303721bb402784f70ad61c3a027c09d0e161b6c47f8c3f0e49012e2dc8148808f002401b860308a20214153872705ca01aa021c93f13be234a01ac00d005b00b46ef8573013200d40998619088a0344058818b05c6015a01ac619005a111404c8ddf0ae600cc01a8b9300a623cc0d84035805a377c1e4822300ad00b601a87e3008e00b4019805500861144038842700960fcc02740718c320aec0aa404b808e012c261802d006605a201fc451007d013e20f803e809700d44e887e308a220bc01a802d00661e02023c02d006a00cc3f1805508a22b6420f8417007f20bc14a4035805a00cc02180350b5e16dc49b803f008e2b643af8371205a152a023c5fd029a0bfa01fc4c716e100d60168247057603f41148163006a280c51782250066010c4848047007e0434318834b0ebe220c0bf866e808f280c5178631030a05fc5f0403f805a00cc14a403588a204d41d2861d092a2b62019c47d001100b602182bb005a00d401f8291008e08a401980f0808f00fc0168035001217c40a287e3007e002415d803700860cac035861902aa00b401a82910bd617c403c80c520122604654817503bd00fe15d802d006a186414a803f013e23ac07d8567195100fe016822911d604fa01ac055031608a407e402d88a2010c30c82bb02c6128c5018a2f006e13440a382dd065603b460b8013020e002403584e30e6203fc025802d03be027c418889b052200d404888c512ce252401f8b2f07b208fc0598171032e013a016c0430576280c60b810700121cc4228861902c6128c51780ff009600dc195806b186e138c0aa8111041600b402a82d912ce03042798949007e2cbc017821b01660f640b881e90486066c462867719ed00b602182bb1406305c08380090e62114430c8163094628bc07f804b006e0cac03580ed005a055410581470be209cc6548219006a024417180b307b20ffc5388071048a05bc023410780860aec30c8155084e0cac0b184a3145e159c08380ff110505fe0dc84271582070433e410d8c321944086417d8f7a00120bcc5ff001a05b62ba80fc819314dc2a080ee80630b5c0048566800711f401b86150006032418a8a5700b6038c5b58415088a1274452400388aa000c07185a1050a038c22a80030b42110c36384d504aa2d940de8030800711540018ab701c6112c134842d0a461a0a001c47d006e115430a89211476016c20482c906d205f445a86b115063e5c2b9826704d206e4523838b057a304c222895f123a2d04001403188fa00dc22a805b00620da42048a57114a20fc4d6857300f901ce77c8ef309223952035c61509de0d4c035807302da1aac60b877880d70d4c837802700d501ce2f8835300e61aac0bbcc17140d05d6666812282d70a8c1c0803680d71aac0394063a06e40fc0dc8062801f003c0354115801e04520adc00f0611052e007814a82ab003c2aa4153801e14e20a8c00f046905260078842815f003c0574143801e3dd20a0c00f08d904fe0078aac827b003c27c4137801e2852099c00f09b5031600780c48247003c6904121801e367a08fc00f0f510446007895481a7003c069410f801e2b9a086c00f0e3503f6007865c81f7003c11540f9801e184a077c00f0b8503362ee80370d7a0a5402d848519f5032640d8036810b003c02f8aac8087003c30c82b90aea01140648d9f010a2254447804311ca073c36040c7894a2a0a05cc03700b60a4c65240a98f1600da049c40500eb010459f404d83820132037c2c1006d011e7ff804680bb1dcc08f4059881200da028c319006d01262ae85d717ed011600787528083) (ReplayFast.packedGroup 6 0x14e0038611006a002401e8003001a00cc2f884b309620a4402d80690396014c13281db00be219a034c007001a002401a85f1028a0a4401e8249005a20ec4078d890a9d014e0038009006a17c41488dbb209619ba001c007001a002401e80530ae2000a02fc1311261014e0038009006a17c40a28033182637940354035802e001c01a80eb014e0152002c0530009011e0288bb0806b00d40038073008e017c19582bb0c2e0bd42a287751f6202a42a38f7680bf001c30b82bb05ea011c0398fb10db2001c40380070576185c17a877500e615140344047800e029c003804702b900f600380a7000e016c004805f0be200f407584810026326202fc007007a03ac00484810026015602d8c88807b001c0048481007a185c15d802d00f60154153818b182615142778189010202a4534805e81030ff435586b502ed01ee003800909020aec14881310be200b401e8779182e176c53085fb0e62077c01b8545195100f600380090c2e00f415d803500e6120402385f105220514098876f039619bc0d5886700b624c2023c0070576062c0238c1280e7029c003403d800e029c003807b00e6020429085710d9e313c01e89e4810301ec0398521000e1b3c1d3407b80e601ec4898919123615c4072800d002603ac1e7805b191d01ee03d805b0c56001c0048481002603ac03980e5096620142b883cf191d01ee259880280e7001c05380070012120400980eb0a0e01ec25984a5018605b40e581db01d201ca03dc0070012120400980eb0a0e200425480c302da072c37f808c80f332240838dd280ef016c68f40738a0e072c036c1db1b7501ae02d8c98809f3e840274037806e01b4795403780d6344401b8d1880db3ccc0868d1e80d703ec0838f2680d30cec054405380a601ca027c04f1e0d017e0b3805f0fa5019606d8b8c80bb001c3fa86db0df2185422d40578e7e3b442a181df0da637840544053929a043402b401d99ce03c4769401780260032003c06b010e005c034801d00a6026412a80070e5e06e402e401d802e019403489df00a5005e04280170039019e6688e09021236c202bcf051cae124477f404f825633fa021c04319e6041c7784043806e03ec67a401b80363742011c0ed19e90076011801c802f182400b8066807b3e7c027401d81b6005c15b801d0b7a16fc2d8810e803b007401e82b7002e010c02b80d10b82058c1558f7d1f0a27ac05e9029002e08842ff813f0196005c036809119de3a32021c01d007a17fc09f82b7002e01e4021852702c601dc15b8b3d0852063a03cc01d007a005c15b85c1018a3df47c28c77075219e4214800702c604041c7403d856e005c066804300ae17040678f7d167a058a00ec01d002f005c06d8023894a020200bc895007a0adc0b1807b005a005c03f80790046033406380ac8047008c02180c501ed01ee04e813702f2186a03bc2b71efa0ab40c482a480db0adc06d85c11efa16cc00e8f85044203342c685cd0105015e06d8004807f0eec36e86fd0c7500f625384a5011d006e644810d1ba5004e52380dd0c32280c15d8451005a058400d84ef017e03040098f9d00220b94045401381ba006c01686190576280c27780bf16e204fc09683cb0116222c009803d052217c42a281df195100f600d80dd05760584227875f0169006e06e82bb02c2280c30c801b014202f409782f5007a0a440ac403d8576186406e8a03003602f417a8295005a037415d81610c32280c00d80bd025e0bd402b813f00f601dc050818308a2174c13e8275097e03bc01e8097014900f638e85768037037415d81610216280c099803d090a2b94503839b005a138c0c1803f019a0a542e9809f01aa0044045801b000e01a402987a501c601b201fc0dd05760584099803d15ca00fc5034057a0660fe41168103024e15a4034403d8576280c30c803d031604b201ec03302161144312802d1406186417182910be217ac02b813f007a32a40f28123016616f40a98bfc807b072c01e8571011504ce15d802d0c320934178410b85760584572810a825b0bd407c80bd045204b2095c1071e1d00e6242803906a104a61a98410806f0d5401b411186b600da086c359006d041e1ae803681fb0d7c01b40fb86c600da078c365006d016e02d803681db0d9c01b40e788ce00da072c339006d03562458f38800b101c00240d1876a0012067c3a1000903362618004818f131400240c5886a0012061c5fd000902be0a580ae818306041ce40b38b760502035c06b09660202058c8f913e626645a489f6810f021c2588080814b04e40024007800e2b0204fc007053902760038a508123001c365408f800e28e2043c00714bd021600389d28103001c545406d800e26da035c00710c901a60038ac680cf001c0408cb11581019600388da80a7001c4a2404f8ae20c8c10b404388160012011c53f0009003e06a80ce80170374252817c800f0034021804f0ae2002c19283df00da2ffc003809d0e161c442c3862d00ce014c0de821480170334011800700861774005856500d6003c034806515f6114457a812b0e9101ae0038043009e15c42ee800b0aca1b24011870713c216dc09f8086801f1774021800700160274388862d00ce013c2b2870b1f2e15c436480230d6e06e413680dd001e021a033c29f1285008e0218007009e008c385809c8047))) (q (q (ReplayFast.packedGroup 6 0xd6131802e8067021c017c05b023500ae51d80b301a2016c02c8063021e33b2013c0d10019009602d8ced00d60404043815101d5008e1378014800704240014021817e000a00fc0830005007602280750091004604380108033098c073805e802b014c00140098006014c25980088023016c0854005800605ac04180368007000c0068005003a031407f81010075001600a80dd140d000e00a80dd0006003407c801d018a02f40088027031600640788349003e0cf4011851515ca00d452384e302be00141e0861e803f009400180b303c2047a00cc003003a03140c5825f01f215843dd83310032008432f8143019a02a200cc003003a031407c85610022062c013801f01ba02cc29b80af01b2281a00ac00d007a00cc038801508b2000c006801d007a00cc0388015182e031407c85610032150c7bb81030cbd006600e800d007a00cc0388015018a14ec05480cd0055005600e80c5000603e42b08015000636c407c801d018a32246e581e9020604040178543003201e401a403d8066003400e80c5017a062c59a80eb00a900ce019800c8077016c673403982420caa019c00301f200740628087181e372c01e8c1719ce3b4c07d810d006a1a4c76a40218096000e00186a10cae403c83880ab004a009c06b88c7004200cc06481e28067000c80790710cae008400e80030d4202ac06b8027118e02d407781010a2e197a011c5610a2a010a010c003201e040476f401b80d2021a001c003001900563f7819f003632246e8869301f600d2001c00301d6281a001c18b0006005401080230072033476f4023800e007406285190656033c0824015800600740628015006a02a401182b7017a13bc0be816107fa060c04b401580060adc003801d018a0334019869307e2005460b80a302cd00ce00e80c50057339c76a810d1da5000e00e80c50006138c015803301d2016c5038bab194a305c226869319e900ce04a818b003a03146788eeb021a3bb47778693016a056a015c18b0042281a001c095003a031401a8023006600e40cf803b0056000c19580e9118602e407080668077025400e80c51f4200ec67a807d19e100ee00e80c500b500e600e80c5017a00e40274033806a007406280bd008600cc01c86af09dd00ce00e80c5006a010c0c580bd016a056c35584ee804700740c580c5017a305c010804306923ddc05680390a860284048853500ae197a010c01d0bb6031405e8a690a7600f408a80f103c637b200ec01d0042031c0118081019602cc0f2802f006607644bd898b08ae02da019cab51536263c22b856c804700340108085003a031c07b81e5005e008c0ec88e9131a0704331843f016d00760108f13010a031c00680f7003a008e55e898f158636244a0401d803a0084063800d01ee079406d810300460222010c01d0042033401a4021801a032c0198020803b0074019c0ad01a601fa00ec0331db600ec00e8ed4807703f46734033807600cc4a08077010a2af403a804d080a035455a403b81960032019c033023a0792019c58b1db6197c76f8ee101ea339c00e808506e60dbc3f780351da60f84092803304160ff41fb8edd1dae135c1a1803f0922045c6b88e530076372a00ec123003a0fc433440f5805e3b842968ed48067072c0fb8032818f022c06340238676049404287ef0de10086010810701ea008c7814021822200840768cf282233bdc07d8cfa820f04440838cfa824700d40768ce6823b03dc00640d3817a003200bc0171091015e06986368007000c02b40b1800602c2038c00300e102e600180b880fb000c103400780fa001a015c007000600aa08dc1a1000d044e2098006821f000c16b410b858a001a084c00311ed040e0018faa8203000c4cd40f99156001a07bc951000d03c6497800681d3000c4de40e58992001a06fcb55000d036e0018c4481ab315400340d197ee001a067c0031799033600186d28197126c00340c7891e001a062c47d000d03062118006817f17bc00340bd8c2a001a05ac5e7000d02ce2eb8006815b175400340a7800620a2052c0031329027e00189e6813b000c411409b8006276a04ac00305a90246001824e811f000c47e408d8aae001a045c55b000d021e001824a810b157400340838be2001a040c34f000d01fe1a6800680f7000c4fa4077800627e2039c0070bae0592036c23d000d01a615e812102ce03e403f89ba80c7001c62a8007006a17c423e807680bf005c420405380060a4a024c017108d011600b8800807b18c429d80070bce14540694035800633e473a811313423754325899b1db100ce0018094805b000c0e581f704963a2200bc00d00122484003800312de005c541802b150a06445444017800e094c0d781c100822f2c15a86810df22a14269859716d203ec28940099242000c00b89e7031a00b40048a20805b001c00189e7031a003430a83e705c21a642c38f970082018c45680451365005e003800d0092000c53689e7031a037c073805b023a0b82009c00700b601ac64485f11929002602087d08007003400380330026002401a85f1000600b4075806a8007001c0198013000600d4148803d00b6005c24e887a802f001c009803300b60024001803d08aa094c3b082c90d06229c326811a8007005c0038009006a17c40a2800d0966000c029809b182604fc0e58de500d9) (ReplayFast.packedGroup 5 0x8c00882b5000a001c00e8ceb01b6003c6924007804a001600a801100b60034001808d0012004c00b8005010e22bc16481bd04aa333c4da82db000d001600a8003011a002400b8099000a00f451a401384c600cc131801101c6003400a8003003e0b2c01b8012802b00a4001801f00420054008800d094a12c406a840501c6030c008800b0ba2006c2cb82bf207e09a4136817304a2019443480191351008601080108053000c00f8011001a024c06a402180de2a0a00ec0d3022500660698120802b005400c87dd01d6004a00cc01504c6012200ac0d3001a000c00f801109e2101400e81c100a214c2005c0d3000601ec005809f00120054028808b003204f40584019800601ec04f801500a2022c00484b3014d005603d80110382144c3718529029e027a005c07b013e005402880110382011c00c80a50966027428986e30a52002c13640158006027c004808b00290066258809e8013006400480290042217c295858b001e256406980f3024100660158029004a14ac131800d0032037c4af88cc8033009400c402b8006007c014802500b6003416580df01d6291c64a4009828e0022014c021010e00a446988b5004a00d2014c0870006008400881bd0056072c541807b01c600a2015c011037a021c012802b0d021a7413680e3013e0b846d3802e80570094332805b03e100a613680e51f2e333c013c69902320b82010c011004214ac61c86db0df226c2010c01101c61e84008c02700520044012806d127500460148003002202344a04011801a000c00f80d50006007c00882cb011e009c010805b005e331c0438031031a04844024029800600a4042802b0006007c29580110ac231340158003003e00342958011010e036c63680df0e1d00ae2bd8942805324fc013c003003e00a4013808b10ee250402e800c804f248402880290006007c283802d03ee21dc29880ed004d00a601580030052022c04789210eae25045f386e30db6152437c85930b06165c2c082df05c202ec03084bb096212ac094402b80520c44490831b122200341e1870e805300a40288920805324840018021003e141c02d82630e1e0b2c01c8d0e804f2c743df8028804b02140014023803e000a00dc00d003e1a043168597080a035200ac4b10135000e00680030036038c00a8a47016600ac068841d00de2a0c04c80328037003401180bd000603744748a47002202cc068802f028a006a008c92108ba24b2002c0df0019000e00180270006003405e80c108aa0044009802f004a305c081803b0656043c7bb8004802300540598073001a02f400880c0807b129c061403b80d6051401bc0df01d5)) (q (ReplayFast.packedGroup 1 0x2c542800d0002000c00f802d003212c452c400b800e2af400680070022002c0208026801b003400280070022002422a801d056a29fc22e8a9a801b) (ReplayFast.packedGroup 0 0x500da00245428465000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27557 : (runProg 6 (evenMask 217) (s27557,get4 s27557 0) p27557).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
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
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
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
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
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
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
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
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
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
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h20 h24 h28 h30 h46 h52 h56 h63 h64 h68 h76 h80 h84 h87 h90 h106 h107 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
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
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s27557 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4942 u90 90) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1054,(R Z5653 u106 106),Z1054,Z1054⟩,⟨(R u71 Z2023 71),Z6472,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3195 126),(R Z7199 u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z291,Z5216,Z291,Z291⟩,⟨Z1377,(R Z5777 u106 106),Z1377,Z1377⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R Z6733 u68 68) u80 80),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3568,(R (R Z7486 u52 52) u80 80),Z3568,Z3568⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5355 u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u65 Z1692 65),Z6036,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),(R (R Z6847 u28 28) u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3832,(R Z7749 u28 28),Z3832,Z3832⟩⟩,⟨⟨(R u71 Z745 71),Z5486,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1866 u68 68),Z6240,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u56 Z2831 56),Z7018,(R u56 Z2831 56),(R u56 Z2831 56)⟩,(R Z4474 u106 106)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4978 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1113,(R Z5689 u117 117),Z1113,Z1113⟩,⟨(R Z2077 u120 120),(R Z6514 u24 24),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3321,(R Z7244 u24 24),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z322 71),Z5261,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5818,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2346 u110 110),(R Z6752 u68 68),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3620,(R Z7581 u24 24),Z3620,Z3620⟩⟩,⟨⟨Z605,(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),Z605,Z605⟩,⟨Z1741,Z6104,Z1741,Z1741⟩,⟨Z2607,(R Z6878 u68 68),Z2607,Z2607⟩,⟨(R Z4058 u90 90),(R Z7780 u52 52),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩,⟨⟨(R u1 Z825 1),Z5525,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1899,(R Z6300 u80 80),Z1899,Z1899⟩,⟨(R u57 Z2947 57),Z7055,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4554 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5012 u106 106) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 Z2154 46),Z6572,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3386,(R Z7290 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z370 71),Z5285,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1554,(R (R Z5862 u63 63) u127 127),Z1554,Z1554⟩,⟨(R Z2427 u63 63),(R (R (R Z6782 u24 24) u68 68) u80 80),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3689,(R Z7632 u52 52),Z3689,Z3689⟩⟩,⟨⟨Z649,(R (R (R Z5411 u63 63) u90 90) u127 127),Z649,Z649⟩,⟨Z1790,Z6144,Z1790,Z1790⟩,⟨Z2648,Z6896,Z2648,Z2648⟩,Z4223⟩,⟨⟨(R u20 Z879 20),Z5561,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1954,Z6352,Z1954,Z1954⟩,⟨(R u121 Z2963 121),Z7100,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4618 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5050 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1279 121),(R (R Z5753 u106 106) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2248,Z6664,Z2248,Z2248⟩,⟨Z3509,(R (R Z7409 u52 52) u80 80),Z3509,Z3509⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z5317 u90 90) u106 106),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z5988 u24 24) u68 68),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2469 46),(R (R Z6816 u52 52) u68 68),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3782,(R (R Z7696 u24 24) u28 28),Z3782,Z3782⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z5463 u63 63) u127 127),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1829,(R Z6192 u24 24),Z1829,Z1829⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6961 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z4332 u106 106)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5611 u106 106),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u7 Z1987 7),Z6416,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7149,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4716 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4950 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R Z5662 u63 63) u127 127),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u56 Z2042 56),(R Z6488 u52 52),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3201 126),(R Z7205 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z295,Z5228,Z295,Z295⟩,⟨Z1389,(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127),Z1389,Z1389⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6738 u28 28) u68 68),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3589,(R Z7518 u24 24),Z3589,Z3589⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z5363 u90 90) u106 106),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u65 Z1700 65),Z6052,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2570,(R (R Z6854 u52 52) u68 68),Z2570,Z2570⟩,⟨Z3858,(R Z7753 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u71 Z751 71),Z5492,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1870 u68 68),(R Z6256 u28 28),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7037,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z4491⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4986,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1118,(R (R Z5701 u63 63) u127 127),Z1118,Z1118⟩,⟨(R Z2082 u120 120),(R (R Z6526 u24 24) u52 52),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3328,(R Z7252 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z329 71),(R Z5269 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1495,(R Z5828 u117 117),Z1495,Z1495⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6757 u68 68),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3644,(R Z7588 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z620,(R (R Z5385 u90 90) u107 107),Z620,Z620⟩,⟨Z1757,Z6114,Z1757,Z1757⟩,⟨Z2612,Z6884,Z2612,Z2612⟩,⟨(R Z4082 u106 106),Z7808,(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩,⟨⟨(R u65 Z845 65),Z5536,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1920 u117 117),(R (R Z6310 u28 28) u80 80),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2951 121),(R Z7075 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4566 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5016 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5730,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2198,Z6592,Z2198,Z2198⟩,⟨Z3430,Z7335,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5291 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1578 u63 63),(R Z5956 u68 68),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z6790 u68 68) u80 80),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3713,(R Z7644 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z653,(R Z5427 u117 117),Z653,Z653⟩,⟨(R Z1813 u107 107),Z6160,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2658,Z6900,Z2658,Z2658⟩,(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5571 u63 63) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1963,Z6368,Z1963,Z1963⟩,⟨(R u57 Z3020 57),(R Z7105 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4646 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5194 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5757 u106 106) u107 107) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u12 Z2252 12),Z6688,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3519,(R Z7428 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R (R Z5326 u63 63) u90 90) u127 127),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1643,(R Z6000 u68 68),Z1643,Z1643⟩,⟨(R Z2501 u110 110),(R (R Z6832 u24 24) u68 68),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3789,(R (R Z7732 u24 24) u52 52),Z3789,Z3789⟩⟩,⟨⟨Z705,(R Z5467 u106 106),Z705,Z705⟩,⟨(R Z1844 u52 52),Z6202,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2735,Z6975,Z2735,Z2735⟩,Z4380⟩,⟨⟨(R u20 Z973 20),(R Z5620 u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1995 7),Z6432,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3106,(R Z7156 u52 52),Z3106,Z3106⟩,(R (R Z4730 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4956 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5670 u106 106),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z2052,(R Z6498 u24 24),Z2052,Z2052⟩,⟨(R u126 Z3208 126),(R Z7216 u24 24),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z305 7),Z5241,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1427,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1427,Z1427⟩,⟨Z2310,(R Z6742 u68 68),Z2310,Z2310⟩,⟨Z3609,(R Z7523 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u12 Z555 12),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1712,Z6068,Z1712,Z1712⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6861 u52 52) u68 68),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3862,(R Z7763 u28 28),Z3862,Z3862⟩⟩,⟨⟨Z773,(R (R (R Z5505 u63 63) u117 117) u127 127),Z773,Z773⟩,⟨Z1877,Z6272,Z1877,Z1877⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z7041,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R Z4515 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4994,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1124,(R Z5710 u106 106),Z1124,Z1124⟩,⟨(R u57 Z2095 57),(R Z6536 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3372,Z7267,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5273 u106 106) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1499,(R (R Z5837 u63 63) u127 127),Z1499,Z1499⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6761 u68 68),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3653,(R Z7592 u28 28),Z3653,Z3653⟩⟩,⟨⟨Z626,(R (R Z5393 u90 90) u117 117),Z626,Z626⟩,⟨(R Z1762 u106 106),Z6124,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2635 u52 52),Z6888,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z4098,Z7824,Z4098,Z4098⟩⟩,⟨⟨(R u65 Z853 65),(R Z5544 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1924,(R Z6324 u80 80),Z1924,Z1924⟩,⟨(R u121 Z2955 121),(R Z7085 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4586 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5021 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1235,Z5736,Z1235,Z1235⟩,⟨Z2212,Z6620,Z2212,Z2212⟩,⟨Z3445,Z7342,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z421 65),Z5301,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1585,(R Z5964 u68 68),Z1585,Z1585⟩,⟨Z2454,(R (R Z6796 u28 28) u68 68),Z2454,Z2454⟩,⟨Z3754,(R (R Z7688 u24 24) u28 28),Z3754,Z3754⟩⟩,⟨⟨Z663,(R Z5439 u117 117),Z663,Z663⟩,⟨(R Z1817 u107 107),Z6172,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2663,Z6916,Z2663,Z2663⟩,(R (R Z4276 u90 90) u106 106)⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5583 u63 63) u117 117) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1972 u110 110),Z6392,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3033 57),(R Z7129 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4654⟩⟩,⟨⟨⟨Z268,(R (R Z5199 u90 90) u107 107),Z268,Z268⟩,⟨Z1358,(R Z5762 u106 106),Z1358,Z1358⟩,⟨Z2256,(R Z6712 u52 52),Z2256,Z2256⟩,⟨Z3527,(R (R Z7445 u28 28) u80 80),Z3527,Z3527⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z5339 u63 63) u90 90) u127 127),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R Z1656 u80 80),(R Z6014 u68 68),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2506 u80 80) u110 110),(R (R Z6839 u28 28) u68 68),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3809,(R Z7741 u28 28),Z3809,Z3809⟩⟩,⟨⟨(R u7 Z714 7),(R Z5473 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1849,Z6216,Z1849,Z1849⟩,⟨(R u126 Z2815 126),(R (R Z6982 u24 24) u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4399⟩,⟨⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R Z5637 u63 63) u127 127),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,⟨(R u71 Z2010 71),(R Z6444 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3117,(R Z7170 u52 52),Z3117,Z3117⟩,(R Z4927 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4965 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1105,(R Z5678 u107 107),Z1105,Z1105⟩,⟨Z2067,(R Z6506 u24 24),Z2067,Z2067⟩,⟨(R u126 Z3306 126),Z7224,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5257 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5806 u63 63) u107 107) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2339,(R (R Z6746 u52 52) u68 68),Z2339,Z2339⟩,⟨Z3615,Z7561,Z3615,Z3615⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z5376 u90 90) u106 106),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1726,Z6084,Z1726,Z1726⟩,⟨Z2598,(R (R Z6867 u52 52) u68 68),Z2598,Z2598⟩,⟨Z3868,Z7769,Z3868,Z3868⟩⟩,⟨⟨Z811,Z5516,Z811,Z811⟩,⟨Z1894,(R Z6288 u52 52),Z1894,Z1894⟩,⟨(R u57 Z2939 57),Z7048,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4531⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5005,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1128,(R Z5715 u106 106),Z1128,Z1128⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6560 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3380,Z7284,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z341 7),(R Z5279 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1541 126),(R (R Z5852 u63 63) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2402,(R Z6767 u68 68),Z2402,Z2402⟩,⟨Z3663,Z7605,Z3663,Z3663⟩⟩,⟨⟨Z632,(R (R (R Z5402 u63 63) u90 90) u127 127),Z632,Z632⟩,⟨Z1773,(R Z6132 u28 28),Z1773,Z1773⟩,⟨Z2644,Z6892,Z2644,Z2644⟩,⟨Z4195,Z7829,Z4195,Z4195⟩⟩,⟨⟨Z864,(R (R (R Z5550 u63 63) u106 106) u127 127),Z864,Z864⟩,⟨Z1931,(R Z6336 u80 80),Z1931,Z1931⟩,⟨(R u121 Z2959 121),Z7092,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z5034,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u57 Z1248 57),(R (R Z5746 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2244,Z6640,Z2244,Z2244⟩,⟨Z3500,(R (R Z7360 u28 28) u52 52),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5976 u68 68),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2461,(R Z6810 u68 68),Z2461,Z2461⟩,⟨Z3775,(R (R Z7692 u24 24) u28 28),Z3775,Z3775⟩⟩,⟨⟨Z683,(R Z5454 u106 106),Z683,Z683⟩,⟨Z1822,Z6180,Z1822,Z1822⟩,⟨Z2695,(R Z6921 u24 24),Z2695,Z2695⟩,(R (R (R Z4310 u63 63) u90 90) u127 127)⟩,⟨⟨(R u20 Z926 20),(R Z5598 u106 106),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1977,(R Z6406 u24 24),Z1977,Z1977⟩,⟨(R u121 Z3059 121),(R (R Z7135 u28 28) u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4690 u63 63) u127 127)⟩⟩,⟨⟨⟨Z287,Z5209,Z287,Z287⟩,⟨Z1372,(R (R Z5770 u106 106) u117 117),Z1372,Z1372⟩,⟨(R u12 Z2261 12),(R (R Z6721 u28 28) u68 68),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3534,(R (R Z7450 u28 28) u80 80),Z3534,Z3534⟩⟩,⟨⟨Z519,(R Z5347 u90 90),Z519,Z519⟩,⟨(R u1 Z1663 1),(R (R Z6024 u52 52) u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),(R (R Z6843 u28 28) u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3827,(R Z7745 u28 28),Z3827,Z3827⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5477 u107 107) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1856,(R Z6226 u52 52),Z1856,Z1856⟩,⟨Z2825,(R Z6993 u28 28),Z2825,Z2825⟩,Z4422⟩,⟨⟨Z1044,(R (R Z5646 u63 63) u127 127),Z1044,Z1044⟩,⟨(R u71 Z2018 71),(R Z6456 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3121,(R (R Z7191 u24 24) u80 80),Z3121,Z3121⟩,(R (R Z4936 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4943 u90 90) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5656,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2024,Z6476,Z2024,Z2024⟩,⟨(R u126 Z3197 126),(R (R Z7200 u52 52) u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z292,(R Z5218 u117 117),Z292,Z292⟩,⟨Z1378,(R (R (R Z5778 u63 63) u106 106) u127 127),Z1378,Z1378⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z6734 u68 68),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3569,(R Z7491 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5356 u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u65 Z1694 65),Z6040,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),(R Z6848 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3833,(R Z7750 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5487 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1867 u68 68),Z6244,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u56 Z2832 56),Z7019,(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R Z4475 u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4980,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,Z5691,Z1114,Z1114⟩,⟨Z2078,(R Z6516 u24 24),Z2078,Z2078⟩,⟨Z3322,(R Z7245 u24 24),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z324 71),Z5266,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1475,Z5821,Z1475,Z1475⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z6753 u24 24) u68 68),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3632,(R Z7584 u24 24),Z3632,Z3632⟩⟩,⟨⟨Z606,(R (R Z5382 u90 90) u107 107),Z606,Z606⟩,⟨Z1744,Z6108,Z1744,Z1744⟩,⟨Z2608,(R (R Z6879 u52 52) u68 68),Z2608,Z2608⟩,⟨(R Z4060 u90 90),Z7798,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5531 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1902,(R Z6304 u80 80),Z1902,Z1902⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7068 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4555 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5013 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1148 7),Z5725,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2160 u58 58),Z6576,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3388,(R Z7293 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),Z5287,(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1564,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1564,Z1564⟩,⟨Z2429,(R (R (R Z6783 u28 28) u68 68) u80 80),Z2429,Z2429⟩,⟨Z3690,(R (R Z7633 u24 24) u28 28),Z3690,Z3690⟩⟩,⟨⟨Z650,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z650,Z650⟩,⟨Z1791,Z6148,Z1791,Z1791⟩,⟨Z2649,Z6897,Z2649,Z2649⟩,Z4231⟩,⟨⟨Z882,(R Z5562 u117 117),Z882,Z882⟩,⟨Z1957,Z6356,Z1957,Z1957⟩,⟨(R u121 Z2964 121),Z7102,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R (R Z4619 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1280 121),(R (R Z5754 u106 106) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u12 Z2249 12),(R Z6668 u52 52),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3510,(R (R Z7412 u24 24) u80 80),Z3510,Z3510⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z5318 u90 90) u107 107),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1637,(R (R Z5990 u28 28) u68 68),Z1637,Z1637⟩,⟨Z2485,(R (R Z6819 u28 28) u68 68),Z2485,Z2485⟩,⟨Z3783,(R Z7714 u24 24),Z3783,Z3783⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R Z5464 u106 106) u107 107),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1831,(R Z6194 u28 28),Z1831,Z1831⟩,⟨(R Z2716 u84 84),Z6968,(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R Z4334 u107 107)⟩,⟨⟨(R Z967 u84 84),(R Z5612 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1990 7),Z6420,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7153,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R (R Z4718 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,(R (R Z5663 u106 106) u107 107),Z1076,Z1076⟩,⟨(R u56 Z2044 56),Z6492,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3203 126),Z7210,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z296,Z5229,Z296,Z296⟩,⟨Z1390,(R (R (R Z5788 u63 63) u106 106) u127 127),Z1390,Z1390⟩,⟨Z2295,(R Z6739 u68 68),Z2295,Z2295⟩,⟨Z3591,(R (R Z7520 u24 24) u52 52),Z3591,Z3591⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z5364 u90 90) u107 107),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u65 Z1701 65),Z6056,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6856 u68 68),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3859,(R (R Z7757 u28 28) u52 52),Z3859,Z3859⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5493 u63 63) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1871,Z6260,Z1871,Z1871⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z7038 u80 80),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,Z4494⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4990 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1119,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1119,Z1119⟩,⟨Z2083,(R (R Z6528 u24 24) u52 52),Z2083,Z2083⟩,⟨Z3333,(R Z7253 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z331 71),(R Z5270 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1496,(R (R Z5831 u63 63) u127 127),Z1496,Z1496⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6758 u68 68),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3645,(R Z7589 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z621,(R (R Z5388 u90 90) u107 107),Z621,Z621⟩,⟨(R Z1759 u106 106),Z6116,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2613,Z6885,Z2613,Z2613⟩,⟨(R Z4084 u106 106),(R Z7810 u52 52),(R Z4084 u106 106),(R Z4084 u106 106)⟩⟩,⟨⟨(R u65 Z847 65),(R Z5538 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1921 u117 117),(R (R Z6312 u28 28) u80 80),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2952 121),(R Z7078 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4567 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5017 u106 106) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5731 u63 63) u127 127),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2204,(R Z6596 u52 52),Z2204,Z2204⟩,⟨Z3434,Z7336,Z3434,Z3434⟩⟩,⟨⟨(R u1 Z404 1),Z5292,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1579 u63 63),(R Z5958 u68 68),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2451 u127 127),(R (R (R Z6791 u52 52) u68 68) u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3715,(R Z7645 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z654,(R (R Z5430 u63 63) u127 127),Z654,Z654⟩,⟨Z1814,(R Z6162 u52 52),Z1814,Z1814⟩,⟨Z2660,Z6904,Z2660,Z2660⟩,(R Z4266 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5576 u63 63) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1966,Z6376,Z1966,Z1966⟩,⟨(R u57 Z3021 57),(R (R Z7118 u24 24) u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4647 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5195 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5759 u106 106) u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2253,(R Z6694 u52 52),Z2253,Z2253⟩,⟨Z3521,(R (R (R Z7434 u24 24) u28 28) u80 80),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z5330 u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1650,(R Z6004 u68 68),Z1650,Z1650⟩,⟨(R (R Z2502 u80 80) u110 110),(R (R Z6835 u24 24) u68 68),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3801,(R Z7733 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5469 u106 106) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1845,Z6204,Z1845,Z1845⟩,⟨(R (R Z2740 u54 54) u61 61),Z6976,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4383 u106 106)⟩,⟨⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R Z5624 u63 63) u107 107) u127 127),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,⟨(R u7 Z1996 7),Z6436,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3107,Z7163,Z3107,Z3107⟩,(R (R Z4731 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4957 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5671 u63 63) u106 106) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2057,(R Z6500 u24 24),Z2057,Z2057⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7217 u28 28),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z5246 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5800 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2321 u61 61),(R Z6743 u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3610,(R Z7524 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u12 Z557 12),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1720,Z6072,Z1720,Z1720⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6864 u68 68),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3863,(R (R Z7764 u28 28) u52 52),Z3863,Z3863⟩⟩,⟨⟨Z774,Z5509,Z774,Z774⟩,⟨Z1879,Z6276,Z1879,Z1879⟩,⟨(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R Z7042 u24 24),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64)⟩,(R Z4518 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5001 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1125,(R Z5711 u106 106),Z1125,Z1125⟩,⟨(R u57 Z2099 57),(R Z6544 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3373,Z7268,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z336 7),(R Z5275 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u126 Z1530 126),(R (R Z5842 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z6762 u52 52) u68 68),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3654,(R Z7593 u28 28),Z3654,Z3654⟩⟩,⟨⟨Z628,(R Z5395 u90 90),Z628,Z628⟩,⟨(R Z1763 u106 106),(R Z6126 u24 24),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2640,Z6889,Z2640,Z2640⟩,⟨Z4114,(R Z7825 u52 52),Z4114,Z4114⟩⟩,⟨⟨(R u65 Z854 65),(R Z5545 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1925,(R Z6328 u80 80),Z1925,Z1925⟩,⟨(R u121 Z2956 121),Z7088,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4587 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5023 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1239 57),(R (R Z5737 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2213,Z6628,Z2213,Z2213⟩,⟨Z3446,(R (R Z7343 u24 24) u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5302 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1591,(R Z5968 u68 68),Z1591,Z1591⟩,⟨(R u46 Z2456 46),(R Z6802 u68 68),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3756,(R (R Z7689 u24 24) u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u46 Z665 46),(R Z5444 u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1818,(R Z6174 u80 80),Z1818,Z1818⟩,⟨Z2664,Z6918,Z2664,Z2664⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5586 u63 63) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1974 u110 110),(R Z6394 u52 52),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3034 57),(R Z7130 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨Z269,(R Z5201 u90 90),Z269,Z269⟩,⟨(R Z1364 u28 28),(R Z5766 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u12 Z2257 12),(R Z6713 u68 68),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3528,(R (R Z7446 u28 28) u80 80),Z3528,Z3528⟩⟩,⟨⟨Z493,(R Z5341 u90 90),Z493,Z493⟩,⟨(R Z1657 u80 80),(R Z6016 u68 68),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2507,(R (R Z6840 u28 28) u68 68),Z2507,Z2507⟩,⟨Z3820,(R Z7742 u28 28),Z3820,Z3820⟩⟩,⟨⟨(R u7 Z716 7),(R Z5474 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1850,Z6218,Z1850,Z1850⟩,⟨(R u126 Z2816 126),(R Z6986 u24 24),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4402⟩,⟨⟨Z1023,Z5638,Z1023,Z1023⟩,⟨(R u71 Z2012 71),Z6448,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3118,Z7176,Z3118,Z3118⟩,Z4929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4968,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1106,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1106,Z1106⟩,⟨Z2069,(R Z6508 u24 24),Z2069,Z2069⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7238 u24 24) u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R Z5258 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1447,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1447,Z1447⟩,⟨(R Z2342 u110 110),(R (R Z6749 u68 68) u80 80),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3616,(R Z7566 u52 52),Z3616,Z3616⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z5377 u90 90) u106 106),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1729,Z6092,Z1729,Z1729⟩,⟨Z2599,(R Z6874 u68 68),Z2599,Z2599⟩,⟨Z3875,Z7772,Z3875,Z3875⟩⟩,⟨⟨(R u1 Z814 1),(R Z5517 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1895,Z6292,Z1895,Z1895⟩,⟨(R u57 Z2941 57),Z7049,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5006,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z5716 u63 63) u106 106) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 Z2141 46),(R (R Z6562 u28 28) u52 52),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3382,(R Z7285 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z343 7),(R Z5280 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u126 Z1542 126),(R Z5853 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2412,(R (R Z6769 u28 28) u68 68),Z2412,Z2412⟩,⟨Z3665,Z7608,Z3665,Z3665⟩⟩,⟨⟨Z635,(R Z5403 u90 90),Z635,Z635⟩,⟨Z1779,Z6136,Z1779,Z1779⟩,⟨Z2645,Z6893,Z2645,Z2645⟩,⟨Z4199,Z7843,Z4199,Z4199⟩⟩,⟨⟨(R u20 Z868 20),(R Z5551 u107 107),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1937,(R Z6340 u80 80),Z1937,Z1937⟩,⟨(R u121 Z2960 121),(R Z7093 u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z5035 u63 63) u127 127),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u121 Z1274 121),(R Z5748 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2245,Z6644,Z2245,Z2245⟩,⟨Z3501,(R (R Z7400 u24 24) u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5312 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5980 u68 68),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2463,(R Z6811 u68 68),Z2463,Z2463⟩,⟨Z3776,(R (R Z7693 u24 24) u28 28),Z3776,Z3776⟩⟩,⟨⟨Z684,(R Z5455 u107 107),Z684,Z684⟩,⟨Z1823,Z6184,Z1823,Z1823⟩,⟨Z2700,(R Z6932 u80 80),Z2700,Z2700⟩,(R (R (R Z4311 u63 63) u90 90) u127 127)⟩,⟨⟨Z943,Z5603,Z943,Z943⟩,⟨(R u7 Z1981 7),(R Z6408 u24 24),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7145,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R (R Z4691 u63 63) u127 127)⟩⟩,⟨⟨⟨Z288,(R Z5212 u106 106),Z288,Z288⟩,⟨Z1373,(R Z5772 u106 106),Z1373,Z1373⟩,⟨(R u12 Z2262 12),(R (R Z6729 u52 52) u68 68),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3563,(R (R Z7466 u52 52) u80 80),Z3563,Z3563⟩⟩,⟨⟨Z531,(R Z5350 u90 90),Z531,Z531⟩,⟨(R u1 Z1666 1),(R Z6028 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),(R (R Z6844 u28 28) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3828,(R (R Z7746 u28 28) u52 52),Z3828,Z3828⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1858,(R Z6228 u52 52),Z1858,Z1858⟩,⟨(R u56 Z2826 56),(R Z6994 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4434 u107 107)⟩,⟨⟨Z1046,(R Z5648 u117 117),Z1046,Z1046⟩,⟨(R u71 Z2019 71),Z6460,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3123,(R (R Z7192 u28 28) u80 80),Z3123,Z3123⟩,(R Z4937 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4946 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5659 u117 117),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z2030,Z6480,Z2030,Z2030⟩,⟨(R u126 Z3199 126),Z7202,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z293,(R (R Z5221 u63 63) u127 127),Z293,Z293⟩,⟨Z1379,(R (R (R Z5782 u63 63) u106 106) u127 127),Z1379,Z1379⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z6735 u68 68),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3570,(R (R Z7512 u24 24) u28 28),Z3570,Z3570⟩⟩,⟨⟨(R Z545 u107 107),(R Z5357 u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u65 Z1695 65),(R Z6044 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2556 u117 117),(R Z6849 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3835,(R Z7751 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R u71 Z748 71),Z5488,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1868 u68 68),Z6248,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2837,Z7021,Z2837,Z2837⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4981 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1115,Z5696,Z1115,Z1115⟩,⟨(R Z2079 u120 120),(R Z6518 u24 24),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3325,(R Z7249 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5267 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1485,(R (R Z5822 u63 63) u127 127),Z1485,Z1485⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z6754 u28 28) u68 68),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3635,(R (R Z7586 u24 24) u52 52),Z3635,Z3635⟩⟩,⟨⟨Z609,(R (R Z5383 u90 90) u107 107),Z609,Z609⟩,⟨Z1750,(R Z6110 u80 80),Z1750,Z1750⟩,⟨Z2610,(R Z6880 u68 68),Z2610,Z2610⟩,⟨Z4064,Z7799,Z4064,Z4064⟩⟩,⟨⟨(R u65 Z840 65),(R Z5532 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1908,(R (R Z6306 u24 24) u80 80),Z1908,Z1908⟩,⟨(R u121 Z2949 121),(R Z7069 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4556 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5014 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1149 7),Z5726,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,Z6580,Z2194,Z2194⟩,⟨Z3390,(R Z7294 u80 80),Z3390,Z3390⟩⟩,⟨⟨Z387,(R Z5288 u117 117),Z387,Z387⟩,⟨Z1574,(R (R Z5868 u63 63) u127 127),Z1574,Z1574⟩,⟨Z2431,(R (R Z6786 u68 68) u80 80),Z2431,Z2431⟩,⟨Z3696,(R Z7639 u24 24),Z3696,Z3696⟩⟩,⟨⟨Z651,(R (R (R Z5417 u63 63) u90 90) u127 127),Z651,Z651⟩,⟨Z1794,Z6152,Z1794,Z1794⟩,⟨Z2651,Z6898,Z2651,Z2651⟩,Z4248⟩,⟨⟨Z897,(R (R Z5565 u63 63) u127 127),Z897,Z897⟩,⟨Z1960,(R Z6358 u24 24),Z1960,Z1960⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7103,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4627⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5056 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1282 u90 90),(R (R Z5755 u106 106) u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2250,Z6672,Z2250,Z2250⟩,⟨Z3512,(R (R Z7413 u28 28) u80 80),Z3512,Z3512⟩⟩,⟨⟨Z459,(R Z5319 u90 90),Z459,Z459⟩,⟨Z1639,(R (R Z5992 u28 28) u68 68),Z1639,Z1639⟩,⟨Z2488,(R Z6823 u68 68),Z2488,Z2488⟩,⟨Z3784,(R (R Z7728 u24 24) u52 52),Z3784,Z3784⟩⟩,⟨⟨(R Z703 u110 110),(R Z5465 u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1833,(R Z6196 u28 28),Z1833,Z1833⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6969 u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4342⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z5615 u106 106),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u7 Z1992 7),Z6424,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7154,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R (R (R Z4719 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4953,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1082,(R Z5665 u106 106),Z1082,Z1082⟩,⟨(R u56 Z2047 56),(R (R Z6494 u24 24) u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3204 126),Z7211,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z297,(R (R Z5234 u63 63) u127 127),Z297,Z297⟩,⟨Z1391,(R (R Z5792 u107 107) u117 117),Z1391,Z1391⟩,⟨(R u46 Z2299 46),(R Z6740 u68 68),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3593,(R Z7521 u24 24),Z3593,Z3593⟩⟩,⟨⟨(R u12 Z551 12),(R Z5366 u90 90),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u65 Z1703 65),(R Z6058 u24 24),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6858 u68 68),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3860,(R Z7760 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5498 u63 63) u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1873,Z6264,Z1873,Z1873⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z7039,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,(R (R Z4509 u63 63) u127 127)⟩⟩,⟨⟨⟨Z35,Z4991,Z35,Z35⟩,⟨Z1121,(R (R Z5707 u63 63) u127 127),Z1121,Z1121⟩,⟨(R u57 Z2086 57),(R Z6530 u24 24),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3335,(R Z7254 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5271 u106 106),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1497,(R Z5833 u117 117),Z1497,Z1497⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6759 u68 68),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3649,(R Z7590 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z623,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z623,Z623⟩,⟨(R Z1760 u106 106),Z6118,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2632,(R Z6886 u80 80),Z2632,Z2632⟩,⟨(R Z4088 u107 107),(R Z7813 u52 52),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5541 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1922 u117 117),(R Z6316 u80 80),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2953 121),(R (R Z7080 u52 52) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4570 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5019 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z5732,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2207,Z6600,Z2207,Z2207⟩,⟨Z3437,Z7338,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z415 65),(R Z5294 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1580,(R Z5960 u68 68),Z1580,Z1580⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6793 u68 68),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3716,(R (R Z7650 u28 28) u52 52),Z3716,Z3716⟩⟩,⟨⟨(R u46 Z656 46),Z5431,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1815 u107 107),(R Z6164 u52 52),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2661,Z6905,Z2661,Z2661⟩,(R (R Z4274 u90 90) u106 106)⟩,⟨⟨(R Z913 u84 84),(R Z5577 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1969,Z6380,Z1969,Z1969⟩,⟨(R u57 Z3022 57),(R Z7123 u24 24),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4648 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,(R Z5196 u90 90),Z247,Z247⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R (R Z5760 u63 63) u106 106) u107 107) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2254,Z6700,Z2254,Z2254⟩,⟨Z3522,(R (R Z7440 u24 24) u80 80),Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z5333 u90 90),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R Z1653 u80 80),(R Z6008 u68 68),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2503 u80 80) u110 110),(R (R (R Z6837 u24 24) u52 52) u68 68),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3803,(R Z7734 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u7 Z710 7),(R Z5471 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1846,Z6208,Z1846,Z1846⟩,⟨(R (R Z2741 u54 54) u61 61),Z6977,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4384 u106 106)⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R Z5631 u63 63) u127 127),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u7 Z1997 7),Z6440,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3114,(R Z7165 u52 52),Z3114,Z3114⟩,(R Z4921 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4958,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z5673 u107 107),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z2058,(R Z6502 u24 24),Z2058,Z2058⟩,⟨(R u126 Z3302 126),Z7222,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z5249 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5801 u63 63) u107 107) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2334,(R Z6744 u68 68),Z2334,Z2334⟩,⟨Z3611,(R Z7527 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z5374 u90 90) u106 106),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1723,Z6076,Z1723,Z1723⟩,⟨Z2589,(R Z6865 u68 68),Z2589,Z2589⟩,⟨Z3864,(R Z7765 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R u12 Z777 12),Z5510,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1888,Z6280,Z1888,Z1888⟩,⟨(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R Z7043 u28 28),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64)⟩,(R Z4519 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5002 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1126,(R Z5712 u106 106),Z1126,Z1126⟩,⟨(R u121 Z2126 121),(R Z6548 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3375,(R Z7270 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5276 u63 63) u106 106) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u126 Z1535 126),(R (R Z5846 u63 63) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6763 u68 68),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3656,(R Z7594 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z629,(R (R (R Z5396 u63 63) u90 90) u127 127),Z629,Z629⟩,⟨(R Z1764 u106 106),(R Z6128 u24 24),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2642,(R Z6890 u24 24),Z2642,Z2642⟩,⟨(R (R Z4119 u63 63) u127 127),Z7827,(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨(R u65 Z856 65),(R Z5546 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u46 Z1926 46),(R Z6332 u80 80),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2957 121),Z7090,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4590 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5024 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1242 57),Z5741,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,Z6632,Z2242,Z2242⟩,⟨Z3469,(R Z7354 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5306 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R Z5972 u68 68) u80 80),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u46 Z2458 46),(R (R Z6804 u52 52) u68 68),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3757,(R (R Z7690 u24 24) u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u46 Z667 46),Z5446,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1819,(R Z6176 u80 80),Z1819,Z1819⟩,⟨Z2665,Z6919,Z2665,Z2665⟩,(R Z4286 u90 90)⟩,⟨⟨Z917,Z5587,Z917,Z917⟩,⟨(R Z1975 u110 110),Z6400,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z3046 121),(R Z7132 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4671 u63 63) u127 127)⟩⟩,⟨⟨⟨Z270,(R Z5206 u90 90),Z270,Z270⟩,⟨Z1368,(R (R (R Z5767 u63 63) u106 106) u127 127),Z1368,Z1368⟩,⟨(R u12 Z2258 12),(R Z6715 u68 68),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3530,(R (R Z7448 u28 28) u80 80),Z3530,Z3530⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z5342 u90 90) u106 106),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R Z1658 u80 80),(R Z6020 u68 68),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2509 57),(R (R Z6841 u28 28) u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3823,(R Z7743 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u7 Z719 7),(R Z5475 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1852,Z6220,Z1852,Z1852⟩,⟨(R u126 Z2818 126),(R Z6988 u24 24),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4408 u117 117)⟩,⟨⟨Z1032,(R (R Z5642 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u71 Z2013 71),(R Z6450 u24 24),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3119,(R Z7188 u80 80),Z3119,Z3119⟩,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4969 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1108,(R Z5683 u117 117),Z1108,Z1108⟩,⟨Z2071,(R Z6510 u24 24),Z2071,Z2071⟩,⟨Z3318,(R Z7241 u24 24),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z319 71),(R Z5259 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1461,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1461,Z1461⟩,⟨(R Z2344 u110 110),(R Z6750 u68 68),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3617,(R Z7568 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R (R Z5378 u90 90) u106 106) u117 117),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1732,Z6100,Z1732,Z1732⟩,⟨Z2602,(R Z6875 u68 68),Z2602,Z2602⟩,⟨Z3881,(R Z7774 u52 52),Z3881,Z3881⟩⟩,⟨⟨(R u1 Z817 1),Z5521,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1897,(R Z6294 u80 80),Z1897,Z1897⟩,⟨(R u57 Z2945 57),(R Z7051 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4549 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5008 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1143 7),(R Z5718 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u46 Z2147 46),(R (R Z6564 u28 28) u52 52),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3384,Z7287,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5281 u107 107) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 Z1546 126),(R (R Z5856 u63 63) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2425 u63 63),(R (R Z6779 u68 68) u80 80),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3666,Z7614,Z3666,Z3666⟩⟩,⟨⟨Z646,(R Z5406 u90 90),Z646,Z646⟩,⟨Z1787,Z6138,Z1787,Z1787⟩,⟨Z2646,Z6894,Z2646,Z2646⟩,⟨(R Z4215 u106 106),(R Z7844 u52 52),(R Z4215 u106 106),(R Z4215 u106 106)⟩⟩,⟨⟨(R u20 Z875 20),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1951,(R (R Z6342 u52 52) u80 80),Z1951,Z1951⟩,⟨(R u121 Z2961 121),(R Z7096 u24 24),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5041 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2246 12),Z6652,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3503,(R (R Z7401 u28 28) u80 80),Z3503,Z3503⟩⟩,⟨⟨Z440,(R Z5314 u90 90),Z440,Z440⟩,⟨Z1606,(R Z5984 u68 68),Z1606,Z1606⟩,⟨(R u46 Z2465 46),(R Z6814 u68 68),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3778,(R (R Z7694 u24 24) u28 28),Z3778,Z3778⟩⟩,⟨⟨Z695,Z5457,Z695,Z695⟩,⟨Z1825,Z6188,Z1825,Z1825⟩,⟨Z2706,(R Z6933 u80 80),Z2706,Z2706⟩,Z4322⟩,⟨⟨Z958,(R (R Z5607 u63 63) u127 127),Z958,Z958⟩,⟨(R u7 Z1984 7),(R Z6410 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,Z7147,Z3071,Z3071⟩,(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨Z289,(R Z5213 u107 107),Z289,Z289⟩,⟨Z1374,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1374,Z1374⟩,⟨Z2285,(R Z6731 u68 68),Z2285,Z2285⟩,⟨Z3564,(R (R Z7472 u52 52) u80 80),Z3564,Z3564⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z5351 u63 63) u90 90) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u1 Z1672 1),Z6030,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),(R (R Z6845 u28 28) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3829,(R Z7747 u28 28),Z3829,Z3829⟩⟩,⟨⟨(R u7 Z725 7),Z5483,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1861,Z6232,Z1861,Z1861⟩,⟨(R u56 Z2828 56),(R (R Z6999 u28 28) u52 52),(R u56 Z2828 56),(R u56 Z2828 56)⟩,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨Z1047,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1047,Z1047⟩,⟨(R u71 Z2021 71),Z6464,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7195 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4939 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4947 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1074 u117 117),Z5661,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2041,Z6484,Z2041,Z2041⟩,⟨(R u126 Z3200 126),(R Z7204 u24 24),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z294,(R Z5225 u106 106),Z294,Z294⟩,⟨Z1384,(R (R Z5784 u106 106) u117 117),Z1384,Z1384⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z6737 u24 24) u68 68),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3572,(R Z7515 u24 24),Z3572,Z3572⟩⟩,⟨⟨(R u12 Z547 12),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u65 Z1698 65),Z6048,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,(R Z6852 u68 68),Z2560,Z2560⟩,⟨Z3854,(R (R Z7752 u28 28) u52 52),Z3854,Z3854⟩⟩,⟨⟨(R u71 Z749 71),(R Z5490 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1869 u68 68),(R Z6252 u24 24),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R Z2851 u63 63),Z7035,(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z4486⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4983,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1116,(R (R Z5697 u63 63) u127 127),Z1116,Z1116⟩,⟨(R Z2081 u120 120),(R Z6524 u24 24),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3326,(R Z7250 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5268 u106 106) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1487,(R (R Z5827 u63 63) u127 127),Z1487,Z1487⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6756 u68 68),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3642,(R Z7587 u24 24),Z3642,Z3642⟩⟩,⟨⟨Z615,(R (R Z5384 u90 90) u107 107),Z615,Z615⟩,⟨Z1754,(R Z6112 u80 80),Z1754,Z1754⟩,⟨Z2611,(R (R Z6883 u52 52) u68 68),Z2611,Z2611⟩,⟨Z4068,(R Z7801 u52 52),Z4068,Z4068⟩⟩,⟨⟨(R u65 Z843 65),Z5535,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1919,(R (R Z6308 u24 24) u80 80),Z1919,Z1919⟩,⟨(R u121 Z2950 121),(R (R Z7072 u28 28) u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4559 u106 106)⟩⟩,⟨⟨⟨Z88,(R Z5015 u106 106),Z88,Z88⟩,⟨Z1222,(R Z5728 u117 117),Z1222,Z1222⟩,⟨Z2196,Z6584,Z2196,Z2196⟩,⟨Z3425,(R Z7322 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z392 1),Z5290,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1577 u63 63),(R (R (R Z5871 u63 63) u117 117) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z6789 u68 68) u80 80),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3712,(R (R Z7641 u24 24) u52 52),Z3712,Z3712⟩⟩,⟨⟨Z652,Z5423,Z652,Z652⟩,⟨Z1797,Z6154,Z1797,Z1797⟩,⟨Z2656,(R Z6899 u52 52),Z2656,Z2656⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨Z909,Z5570,Z909,Z909⟩,⟨Z1962,(R Z6360 u24 24),Z1962,Z1962⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7104,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5193 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5756 u106 106) u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u12 Z2251 12),Z6680,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3515,(R Z7419 u80 80),Z3515,Z3515⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5321 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1641,(R Z5996 u68 68),Z1641,Z1641⟩,⟨Z2497,(R (R (R Z6829 u24 24) u28 28) u68 68),Z2497,Z2497⟩,⟨Z3787,(R Z7729 u24 24),Z3787,Z3787⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z5466 u106 106),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1836,Z6200,Z1836,Z1836⟩,⟨(R (R Z2718 u84 84) u120 120),Z6974,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z4379⟩,⟨⟨(R Z969 u87 87),(R (R (R Z5616 u63 63) u106 106) u127 127),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1993 7),Z6428,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3105,Z7155,Z3105,Z3105⟩,(R (R (R Z4720 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4955,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R Z5668 u106 106) u117 117),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u56 Z2049 56),(R (R Z6496 u24 24) u28 28),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3206 126),(R Z7213 u52 52),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z298,(R Z5237 u106 106),Z298,Z298⟩,⟨Z1393,(R Z5794 u107 107),Z1393,Z1393⟩,⟨(R u46 Z2304 46),(R Z6741 u68 68),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3608,(R Z7522 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u12 Z553 12),(R Z5371 u90 90),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u65 Z1704 65),(R Z6060 u24 24),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6859 u68 68),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3861,(R (R Z7761 u28 28) u52 52),Z3861,Z3861⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5502 u63 63) u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1876,Z6268,Z1876,Z1876⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z7040,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,(R (R Z4511 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4992 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1123,(R Z5709 u106 106),Z1123,Z1123⟩,⟨(R u57 Z2089 57),(R Z6532 u24 24),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3337,(R (R Z7255 u28 28) u52 52),Z3337,Z3337⟩⟩,⟨⟨Z334,(R Z5272 u106 106),Z334,Z334⟩,⟨Z1498,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1498,Z1498⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6760 u68 68),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3651,(R Z7591 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z625,(R Z5390 u90 90),Z625,Z625⟩,⟨Z1761,Z6120,Z1761,Z1761⟩,⟨(R Z2634 u52 52),Z6887,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z4092,Z7823,Z4092,Z4092⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5542 u106 106) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1923 u117 117),(R Z6320 u80 80),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2954 121),(R Z7084 u24 24),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4575 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5020 u63 63) u106 106) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5734 u117 117),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2209,Z6604,Z2209,Z2209⟩,⟨Z3443,Z7339,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5297 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1582,(R Z5962 u68 68),Z1582,Z1582⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z6795 u24 24) u68 68),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3733,Z7674,Z3733,Z3733⟩⟩,⟨⟨Z657,(R Z5433 u106 106),Z657,Z657⟩,⟨(R Z1816 u107 107),Z6168,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2662,Z6910,Z2662,Z2662⟩,(R (R Z4275 u90 90) u106 106)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5580 u63 63) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1971 u110 110),Z6384,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3032 57),(R Z7124 u24 24),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4650⟩⟩,⟨⟨⟨Z267,(R (R Z5198 u90 90) u106 106),Z267,Z267⟩,⟨Z1341,(R Z5761 u106 106),Z1341,Z1341⟩,⟨(R u12 Z2255 12),Z6708,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3524,(R (R (R Z7442 u24 24) u52 52) u80 80),Z3524,Z3524⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5338 u90 90),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1655 u80 80),(R Z6012 u68 68),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2504 u80 80) u110 110),(R (R Z6838 u24 24) u68 68),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3805,(R (R Z7739 u28 28) u52 52),Z3805,Z3805⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5472 u63 63) u106 106) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1847,Z6212,Z1847,Z1847⟩,⟨(R (R Z2744 u54 54) u61 61),Z6979,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4390⟩,⟨⟨(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),Z5636,(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52)⟩,⟨(R u71 Z2007 71),(R Z6442 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3115,(R Z7168 u52 52),Z3115,Z3115⟩,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4962 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1103,(R (R Z5676 u107 107) u117 117),Z1103,Z1103⟩,⟨Z2061,(R Z6504 u24 24),Z2061,Z2061⟩,⟨(R u126 Z3303 126),Z7223,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z312 7),(R Z5254 u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5802 u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2336,(R Z6745 u68 68),Z2336,Z2336⟩,⟨Z3613,(R (R Z7529 u28 28) u52 52),Z3613,Z3613⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z5375 u90 90) u106 106),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1724,Z6080,Z1724,Z1724⟩,⟨Z2590,(R Z6866 u68 68),Z2590,Z2590⟩,⟨Z3866,(R (R Z7768 u28 28) u52 52),Z3866,Z3866⟩⟩,⟨⟨Z782,(R Z5511 u106 106),Z782,Z782⟩,⟨Z1893,Z6284,Z1893,Z1893⟩,⟨(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),Z7046,(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64)⟩,Z4523⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5004,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1127,(R (R Z5713 u106 106) u117 117),Z1127,Z1127⟩,⟨(R u121 Z2128 121),(R Z6552 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3378,Z7283,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z339 7),(R Z5278 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u126 Z1536 126),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2401,(R (R Z6764 u68 68) u80 80),Z2401,Z2401⟩,⟨Z3661,(R (R Z7595 u28 28) u52 52),Z3661,Z3661⟩⟩,⟨⟨Z631,(R Z5401 u90 90),Z631,Z631⟩,⟨Z1765,(R Z6130 u28 28),Z1765,Z1765⟩,⟨Z2643,(R Z6891 u28 28),Z2643,Z2643⟩,⟨(R Z4191 u90 90),(R Z7828 u52 52),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩,⟨⟨Z859,(R Z5549 u106 106),Z859,Z859⟩,⟨Z1928,(R Z6334 u80 80),Z1928,Z1928⟩,⟨(R u121 Z2958 121),Z7091,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u57 Z1245 57),(R (R Z5742 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2243,Z6636,Z2243,Z2243⟩,⟨Z3472,(R Z7355 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z427 65),(R Z5308 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5974 u68 68),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2459,(R (R Z6808 u28 28) u68 68),Z2459,Z2459⟩,⟨Z3763,(R (R Z7691 u24 24) u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z5453 u63 63) u127 127),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1820,Z6178,Z1820,Z1820⟩,⟨Z2694,Z6920,Z2694,Z2694⟩,(R (R (R Z4309 u63 63) u90 90) u127 127)⟩,⟨⟨(R u20 Z922 20),(R (R Z5597 u63 63) u127 127),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1976 u110 110),Z6404,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z3048 121),(R Z7133 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4686⟩⟩,⟨⟨⟨Z284,(R (R (R Z5207 u63 63) u90 90) u127 127),Z284,Z284⟩,⟨Z1369,(R Z5768 u106 106),Z1369,Z1369⟩,⟨(R u12 Z2260 12),(R (R Z6716 u68 68) u80 80),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3531,(R (R Z7449 u28 28) u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u12 Z503 12),(R Z5346 u90 90),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1659,(R (R Z6022 u52 52) u68 68),Z1659,Z1659⟩,⟨(R u57 Z2512 57),(R (R Z6842 u28 28) u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3826,(R Z7744 u28 28),Z3826,Z3826⟩⟩,⟨⟨(R u7 Z720 7),(R Z5476 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1855,Z6224,Z1855,Z1855⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6990 u24 24) u52 52),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R (R Z4419 u63 63) u127 127)⟩,⟨⟨Z1038,(R Z5643 u117 117),Z1038,Z1038⟩,⟨(R u71 Z2016 71),(R Z6452 u24 24),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3120,(R Z7189 u80 80),Z3120,Z3120⟩,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4970 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1112,(R (R Z5686 u63 63) u127 127),Z1112,Z1112⟩,⟨Z2074,(R Z6512 u24 24),Z2074,Z2074⟩,⟨Z3319,(R Z7243 u24 24),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z320 71),Z5260,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5817,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2345 u110 110),(R Z6751 u68 68),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3619,(R (R Z7578 u24 24) u28 28),Z3619,Z3619⟩⟩,⟨⟨Z599,(R (R Z5380 u90 90) u106 106),Z599,Z599⟩,⟨Z1735,Z6102,Z1735,Z1735⟩,⟨Z2605,(R (R Z6876 u52 52) u68 68),Z2605,Z2605⟩,⟨Z4055,Z7778,Z4055,Z4055⟩⟩,⟨⟨(R u1 Z823 1),(R Z5522 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1898,(R Z6296 u80 80),Z1898,Z1898⟩,⟨(R u57 Z2946 57),Z7054,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5011 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1145 7),(R (R Z5721 u107 107) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z2149 46),(R Z6568 u28 28),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3385,(R Z7288 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1553,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1553,Z1553⟩,⟨(R Z2426 u63 63),(R (R Z6780 u68 68) u80 80),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3670,Z7627,Z3670,Z3670⟩⟩,⟨⟨Z647,(R (R (R Z5407 u63 63) u90 90) u127 127),Z647,Z647⟩,⟨Z1788,Z6140,Z1788,Z1788⟩,⟨Z2647,Z6895,Z2647,Z2647⟩,⟨(R Z4218 u107 107),(R Z7849 u52 52),(R Z4218 u107 107),(R Z4218 u107 107)⟩⟩,⟨⟨(R u20 Z877 20),Z5559,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1953,(R Z6348 u80 80),Z1953,Z1953⟩,⟨(R u121 Z2962 121),(R Z7097 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5046 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1277 121),(R (R Z5752 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2247,Z6656,Z2247,Z2247⟩,⟨Z3505,(R Z7407 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u12 Z452 12),(R Z5316 u90 90),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R Z5986 u24 24) u68 68),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2467 46),(R Z6815 u68 68),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3780,(R (R (R Z7695 u24 24) u28 28) u52 52),Z3780,Z3780⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5460 u117 117),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1827,(R Z6190 u24 24),Z1827,Z1827⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6957 u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z4330 u106 106)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z5609 u106 106),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u7 Z1986 7),(R Z6412 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7148,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨Z290,Z5214,Z290,Z290⟩,⟨Z1375,(R Z5774 u106 106),Z1375,Z1375⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6732 u68 68),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3566,(R Z7483 u80 80),Z3566,Z3566⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5352 u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1689 65),Z6032,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3830,(R Z7748 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R u71 Z742 71),(R Z5484 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1865,(R Z6236 u80 80),Z1865,Z1865⟩,⟨(R u56 Z2829 56),Z7009,(R u56 Z2829 56),(R u56 Z2829 56)⟩,Z4471⟩,⟨⟨Z1049,(R (R Z5652 u63 63) u127 127),Z1049,Z1049⟩,⟨(R u71 Z2022 71),Z6468,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7198 u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4941 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27557 ok27557)
