import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s27881 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954848893110747160) (lf 90117) (lf 90117)) (node (lf 57727112224777) (lf 123157785346106) (lf 57727112224777) (lf 57727112224777)) (node (lf 12544200349672429731860) (lf 134701985955872) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3514795) (lf 882806693175001126) (lf 3514795) (lf 3514795))) (node (node (lf 7379382255801213173892) (lf 1026915283510263852) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 106114751766673) (lf 16644636792) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287299617) (lf 1130511270421233712) (lf 53332287299617) (lf 53332287299617)) (lf 3424565)) (node (node (lf 1204243) (lf 1035922479140667432) (lf 1204243) (lf 1204243)) (node (lf 1017928978064244931) (lf 1117012562409242714) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 66527500738601) (lf 6124985639985762959368) (lf 66527500738601) (lf 66527500738601)) (lf 3359091)) (node (node (lf 2214846491) (lf 8265060173910305767468) (lf 2214846491) (lf 2214846491)) (node (lf 114912724082829) (lf 137998104789004) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224480056518695862450) (lf 675621310113693716) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1035930177937129530))) (node (node (node (lf 1138823) (lf 774702707247513624) (lf 1138823) (lf 1138823)) (node (lf 26941055131685) (lf 8043699256020504772672) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526963769429) (lf 1103475378200330276) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211535) (lf 1044957171689521246) (lf 3211535) (lf 3211535))) (node (node (lf 95118293082253) (lf 105563586117696) (lf 95118293082253) (lf 95118293082253)) (node (lf 136902151184537) (lf 8486511192379956658252) (lf 136902151184537) (lf 136902151184537)) (node (lf 7181459491) (lf 138002266783818) (lf 7181459491) (lf 7181459491)) (lf 3211591)) (node (node (lf 117108257235091) (lf 126457259802664) (lf 117108257235091) (lf 117108257235091)) (node (lf 117111478853765) (lf 15301689444) (lf 117111478853765) (lf 117111478853765)) (node (lf 61030076604459) (lf 738665110377365512) (lf 61030076604459) (lf 61030076604459)) (lf 3441021)) (node (node (lf 1335331) (lf 8412724198492798189612) (lf 1335331) (lf 1335331)) (node (lf 6375989319) (lf 1103512759985618956) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161192) (lf 828753600833699860) (lf 206716307161192) (lf 206716307161192)) (lf 126457260073062))) (node (node (node (lf 1409392645) (lf 8412634115505134338072) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488486564) (lf 8486529200181396406336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 104576584825608357357961242) (lf 1130534359360454692) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195163)) (node (node (lf 1187979) (lf 1026937273742819412) (lf 1187979) (lf 1187979)) (node (lf 12684992669) (lf 8265123246295321624660) (lf 12684992669) (lf 12684992669)) (node (lf 130307766132933) (lf 134703730999366) (lf 130307766132933) (lf 130307766132933)) (lf 3539285)) (node (node (lf 10671562903) (lf 1026943867054456872) (lf 10671562903) (lf 10671562903)) (node (lf 128106595131529) (lf 1130484879457419272) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 1044936277747367944) (lf 1957999) (lf 1957999)) (lf 105563585773575)) (node (node (lf 6778298403) (lf 7527136375461634375738) (lf 6778298403) (lf 6778298403)) (node (lf 123709085573321) (lf 1103472078725873686) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056379) (lf 101166210138138) (lf 2056379) (lf 2056379)) (lf 1026940570868416602))) (node (node (node (lf 73735) (lf 10201415704) (lf 73735) (lf 73735)) (node (lf 11879702699) (lf 1008922878186094676) (lf 11879702699) (lf 11879702699)) (node (lf 69825364451407) (lf 1130525563401519142) (lf 69825364451407) (lf 69825364451407)) (lf 3326247)) (node (node (lf 2214731789) (lf 15436316774) (lf 2214731789) (lf 2214731789)) (node (lf 141300197695665) (lf 14227947604) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108608643239) (lf 138002668650576) (lf 128108608643239) (lf 128108608643239)) (lf 3391845)) (node (node (lf 101715094446217) (lf 7822257251347178405932) (lf 101715094446217) (lf 101715094446217)) (node (lf 120410282221763) (lf 134699301781512) (lf 120410282221763) (lf 120410282221763)) (node (lf 1666398940256026706) (lf 7231790286609372577804) (lf 1666398940256026706) (lf 1666398940256026706)) (lf 9329164328)) (node (node (lf 6912598055) (lf 8265060181606887161914) (lf 6912598055) (lf 6912598055)) (node (lf 14295916691) (lf 137999849668634) (lf 14295916691) (lf 14295916691)) (node (lf 14093884496544902529118) (lf 747687704002871332) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 126452897923174)))) (node (node (node (node (lf 155659) (lf 85772108546072) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 1035930175990972474) (lf 1400875) (lf 1400875)) (node (lf 134154714497220) (lf 138001863180320) (lf 134154714497220) (lf 134154714497220)) (node (lf 3211529) (lf 101166210547750) (lf 3211529) (lf 3211529))) (node (node (lf 1138699) (lf 864793393506025530) (lf 1138699) (lf 1138699)) (node (lf 105564995960976) (lf 8265096220299510841420) (lf 105564995960976) (lf 105564995960976)) (node (lf 140752589668560) (lf 1130514568956166192) (lf 140752589668560) (lf 140752589668560)) (lf 3359031)) (node (node (lf 1812127763) (lf 981886979388424232) (lf 1812127763) (lf 1812127763)) (node (lf 11953868503918561476612) (lf 1117012562812010586) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 136904835915977) (lf 6124994647185017716744) (lf 136904835915977) (lf 136904835915977)) (lf 3375481)) (node (node (lf 2080595991) (lf 9150503889449974857772) (lf 2080595991) (lf 2080595991)) (node (lf 1062963875027697860) (lf 1130494775330652172) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023543) (lf 738671705165348884) (lf 2023543) (lf 2023543)) (lf 102263642112058))) (node (node (node (lf 1204363) (lf 7822284261949826400280) (lf 1204363) (lf 1204363)) (node (lf 11068532857727317475340) (lf 112163071557696) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1549304248956297300) (lf 134702523777060) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3326223)) (node (node (lf 112711552966797) (lf 119860190478426) (lf 112711552966797) (lf 112711552966797)) (node (lf 136352328261784) (lf 1008918475173527628) (lf 136352328261784) (lf 136352328261784)) (node (lf 15504007363) (lf 16845832280) (lf 15504007363) (lf 15504007363)) (lf 3342663)) (node (node (lf 117108257235077) (lf 1117004865827602472) (lf 117108257235077) (lf 117108257235077)) (node (lf 125907840311429) (lf 15301853284) (lf 125907840311429) (lf 125907840311429)) (node (lf 109412288176132714901618730) (lf 6494001586253917896712) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3359103)) (node (node (lf 6644129827) (lf 1008900882987483180) (lf 6644129827) (lf 6644129827)) (node (lf 14966989007) (lf 1103473178103300116) (lf 14966989007) (lf 14966989007)) (node (lf 136905775456441) (lf 747678907909849108) (lf 136905775456441) (lf 136905775456441)) (lf 1035940073541779532))) (node (node (node (lf 4630683653) (lf 8265096191712208519192) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488437388) (lf 1026926276613275712) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 137453853434066) (lf 134702523793446) (lf 137453853434066) (lf 137453853434066)) (lf 3178785)) (node (node (lf 1302667) (lf 116558702559316) (lf 1302667) (lf 1302667)) (node (lf 1040449) (lf 981901275455766612) (lf 1040449) (lf 1040449)) (node (lf 9003056068993060733092) (lf 16845045830) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359067)) (node (node (lf 13745439023113) (lf 125351439925288) (lf 13745439023113) (lf 13745439023113)) (node (lf 1044949476249731208) (lf 137997836353544) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 69826438324271) (lf 1044909887320539144) (lf 69826438324271) (lf 69826438324271)) (lf 1277963)) (node (node (lf 3020201989) (lf 864793390150582330) (lf 3020201989) (lf 3020201989)) (node (lf 941365585509941392) (lf 1130500273559961622) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105595) (lf 882795691481792544) (lf 2105595) (lf 2105595)) (lf 15033491552))) (node (node (node (lf 1122439) (lf 94568469332008) (lf 1122439) (lf 1122439)) (node (lf 16040452267) (lf 14631370842) (lf 16040452267) (lf 16040452267)) (node (lf 123710025195727) (lf 1130534359494672422) (lf 123710025195727) (lf 123710025195727)) (lf 3162411)) (node (node (lf 3288473609) (lf 136349911810154) (lf 3288473609) (lf 3288473609)) (node (lf 140750441873584) (lf 14228111444) (lf 140750441873584) (lf 140750441873584)) (node (lf 131407143526567) (lf 134705744511064) (lf 131407143526567) (lf 131407143526567)) (lf 3539301)) (node (node (lf 101165338624136) (lf 837764097147093036) (lf 101165338624136) (lf 101165338624136)) (node (lf 981896882577490058) (lf 1103496267042521096) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007251) (lf 666609716570521612) (lf 2007251) (lf 2007251)) (lf 94567060553772)) (node (node (lf 1035923583015338118) (lf 112162668904506) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698569923) (lf 138001863180314) (lf 14698569923) (lf 14698569923)) (node (lf 141303889002688) (lf 8560081973902582349860) (lf 141303889002688) (lf 141303889002688)) (lf 136348502524010)))) (node (node (node (node (lf 548883) (lf 7084324427007554584600) (lf 548883) (lf 548883)) (node (lf 90068884532267569981440010) (lf 102263037968442) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14967005335) (lf 138002265882656) (lf 14967005335) (lf 14967005335)) (node (lf 3326217) (lf 8781695105466144456742) (lf 3326217) (lf 3326217))) (node (node (lf 614411) (lf 102265051234362) (lf 614411) (lf 614411)) (node (lf 2523172) (lf 9150539935839179931724) (lf 2523172) (lf 2523172)) (node (lf 17181712592) (lf 1130525564072607792) (lf 17181712592) (lf 17181712592)) (lf 3277119)) (node (node (lf 12013723795) (lf 109964048203816) (lf 12013723795) (lf 12013723795)) (node (lf 117111478853827) (lf 9150621011627589025888) (lf 117111478853827) (lf 117111478853827)) (node (lf 128108541542600) (lf 74771488522248) (lf 128108541542600) (lf 128108541542600)) (lf 3473785)) (node (node (lf 778271) (lf 8412670155297269645356) (lf 778271) (lf 778271)) (node (lf 1695823) (lf 134699570216972) (lf 1695823) (lf 1695823)) (node (lf 8523800679) (lf 6125057704176870785044) (lf 8523800679) (lf 8523800679)) (lf 1008911876090232839))) (node (node (node (lf 1597587) (lf 918844285347528728) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 954868682575216704) (lf 95119232770189) (lf 95119232770189)) (node (lf 52233044189259) (lf 137999715713060) (lf 52233044189259) (lf 52233044189259)) (lf 3277077)) (node (node (lf 7527046286980976582794) (lf 981896879422521420) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 137451571470506) (lf 126457528238156) (lf 137451571470506) (lf 137451571470506)) (node (lf 57731139018789) (lf 138004682702958) (lf 57731139018789) (lf 57731139018789)) (lf 3178833)) (node (node (lf 954848893111279762) (lf 116555346772008) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 8412670172895966150788) (lf 15436071014) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315742765) (lf 747672310840082440) (lf 7315742765) (lf 7315742765)) (lf 9060024331)) (node (node (lf 12013838499) (lf 1026915281496997932) (lf 12013838499) (lf 12013838499)) (node (lf 16040845519) (lf 134700107087892) (lf 16040845519) (lf 16040845519)) (node (lf 1121531563521933496) (lf 101165136347158) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 1008922874092453972))) (node (node (node (lf 11074084997) (lf 8412697165899917639704) (lf 11074084997) (lf 11074084997)) (node (lf 401455) (lf 136352327729216) (lf 401455) (lf 401455)) (node (lf 6510321755) (lf 134701315047462) (lf 6510321755) (lf 6510321755)) (lf 3326241)) (node (node (lf 1433735) (lf 1117012564825276506) (lf 1433735) (lf 1433735)) (node (lf 8523309103) (lf 9150593983432754987092) (lf 8523309103) (lf 8523309103)) (node (lf 61029942616135) (lf 138004682096710) (lf 61029942616135) (lf 61029942616135)) (lf 3211615)) (node (node (lf 48929945346057) (lf 15435874344) (lf 48929945346057) (lf 48929945346057)) (node (lf 50032947060803) (lf 1130494775062216712) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407076245678) (lf 5534689831825006821388) (lf 131407076245678) (lf 131407076245678)) (lf 105562444922920)) (node (node (lf 125905692565637) (lf 954873084648259642) (lf 125905692565637) (lf 125905692565637)) (node (lf 6107603027) (lf 1130517865746268182) (lf 6107603027) (lf 6107603027)) (node (lf 2105581) (lf 882798990016725024) (lf 2105581) (lf 2105581)) (lf 15301927012))) (node (node (node (lf 22541666230281) (lf 123155772080168) (lf 22541666230281) (lf 22541666230281)) (node (lf 35737416622121) (lf 123158725116000) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967070927) (lf 1130514568553513002) (lf 14967070927) (lf 14967070927)) (lf 3522861)) (node (node (lf 5436219409) (lf 136349911859320) (lf 5436219409) (lf 5436219409)) (node (lf 5033730115) (lf 123159932829786) (lf 5033730115) (lf 5033730115)) (node (lf 1071984270166999206) (lf 1130534363252768862) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3309929)) (node (node (lf 85232590957989897410068490) (lf 105564659515436) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 44535388921869) (lf 1130525561388253192) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023635) (lf 747674506507796492) (lf 2023635) (lf 2023635)) (lf 11543085067)) (node (node (lf 26940786663461) (lf 9150539925943575281722) (lf 26940786663461) (lf 26940786663461)) (node (lf 51132995625029) (lf 16845045786) (lf 51132995625029) (lf 51132995625029)) (node (lf 3227907) (lf 7453367401470543560740) (lf 3227907) (lf 3227907)) (lf 16643981323)))) (node (node (node (node (lf 1138821) (lf 8264916047727113371672) (lf 1138821) (lf 1138821)) (node (lf 837765199746654346) (lf 954873085050912832) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 135254830104726) (lf 134705744511008) (lf 135254830104726) (lf 135254830104726)) (node (lf 3260685) (lf 130854232637510) (lf 3260685) (lf 3260685))) (node (node (lf 1155085) (lf 918839887569453120) (lf 1155085) (lf 1155085)) (node (lf 319511) (lf 981896876067078220) (lf 319511) (lf 319511)) (node (lf 6778806339) (lf 1130534360165761072) (lf 6778806339) (lf 6778806339)) (lf 3195205)) (node (node (lf 5704425491) (lf 1035933474257109032) (lf 5704425491) (lf 5704425491)) (node (lf 125908377182403) (lf 123153758896224) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030211084331) (lf 1044909887320227848) (lf 61030211084331) (lf 61030211084331)) (lf 3219847)) (node (node (lf 10625756967207516225560) (lf 8265123224305089069100) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 7449747535) (lf 1130517865075179532) (lf 7449747535) (lf 7449747535)) (node (lf 2040055) (lf 7453223277486374420500) (lf 2040055) (lf 2040055)) (lf 12885426187))) (node (node (node (lf 872488965) (lf 13423018008) (lf 872488965) (lf 872488965)) (node (lf 130304007577741) (lf 981890280339488832) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232909905947) (lf 1130517866685792292) (lf 52232909905947) (lf 52232909905947)) (lf 3227927)) (node (node (lf 647185) (lf 13691486284) (lf 647185) (lf 647185)) (node (lf 12685107373) (lf 112158642618444) (lf 12685107373) (lf 12685107373)) (node (lf 13134568224772871192612) (lf 1130525565414785092) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3375445)) (node (node (lf 1237015) (lf 1008926169741606952) (lf 1237015) (lf 1237015)) (node (lf 1468229558850871302) (lf 16644030584) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 15906676941) (lf 828759097586614280) (lf 15906676941) (lf 15906676941)) (lf 83571944275992)) (node (node (lf 15235080355) (lf 94566456573996) (lf 15235080355) (lf 15235080355)) (node (lf 1513254010252525584) (lf 1130531059751780372) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1007723) (lf 101165136805910) (lf 1007723) (lf 1007723)) (lf 116557293109332))) (node (node (node (lf 13221601413) (lf 123155503644696) (lf 13221601413) (lf 13221601413)) (node (lf 7449468971) (lf 981896882375311436) (lf 7449468971) (lf 7449468971)) (node (lf 6510321741) (lf 1103496269055787046) (lf 6510321741) (lf 6510321741)) (lf 3211559)) (node (node (lf 1695919) (lf 1117015863360159840) (lf 1695919) (lf 1695919)) (node (lf 11732696719620588290078) (lf 9150611997831264501844) (lf 11732696719620588290078) (lf 11732696719620588290078)) (node (lf 108203214782563847118798918) (lf 1130525565817438282) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440993)) (node (node (lf 48930482233353) (lf 16643981352) (lf 48930482233353) (lf 48930482233353)) (node (lf 99739700883462732043010058) (lf 134702523547656) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007735) (lf 6124985642184786214924) (lf 1007735) (lf 1007735)) (lf 9329000488)) (node (node (lf 125355399856260) (lf 13423296570) (lf 125355399856260) (lf 125355399856260)) (node (lf 12470404363979179180050) (lf 1130531059885998102) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 1941693) (lf 12348751904) (lf 1941693) (lf 1941693)) (lf 126453166194790))) (node (node (node (lf 9740061028098951421958) (lf 136349911810088) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11215841098488869093392) (lf 126457259835494) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332690018385) (lf 1130534359763107882) (lf 53332690018385) (lf 53332690018385)) (lf 3260721)) (node (node (lf 11879456905) (lf 954857684640038952) (lf 11879456905) (lf 11879456905)) (node (lf 14161584323) (lf 125358956118106) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 630578719320277000) (lf 1908841) (lf 1908841)) (lf 3457387)) (node (node (lf 12617752716) (lf 13423181868) (lf 12617752716) (lf 12617752716)) (node (lf 100344827939109294114947140) (lf 1103463281961631756) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056371) (lf 828753600296828940) (lf 2056371) (lf 2056371)) (lf 864793392365174842)) (node (node (lf 57727649128487) (lf 981886980462428218) (lf 57727649128487) (lf 57727649128487)) (node (lf 51133264076821) (lf 134701180551200) (lf 51133264076821) (lf 51133264076821)) (node (lf 3318163) (lf 8191120071929467584550) (lf 3318163) (lf 3318163)) (lf 1138814))))) (node (node (node (node (node (lf 155653) (lf 1026906487148806168) (lf 155653) (lf 155653)) (node (lf 57727649128457) (lf 1008908579568877626) (lf 57727649128457) (lf 57727649128457)) (node (lf 12544200348022960848916) (lf 138000520839200) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3547567) (lf 101166210400294) (lf 3547567) (lf 3547567))) (node (node (lf 900799099506311300) (lf 94568469839916) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 864788446912544912) (lf 1638526) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12986944728738600517712) (lf 134701986136112) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3473717)) (node (node (lf 1543675923) (lf 11543085096) (lf 1543675923) (lf 1543675923)) (node (lf 1613893) (lf 119855224012890) (lf 1613893) (lf 1613893)) (node (lf 1621353597059760168) (lf 6493920521460625080328) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3391859)) (node (node (lf 2214846487) (lf 8412634126500250615852) (lf 2214846487) (lf 2214846487)) (node (lf 112713566560397) (lf 1103472078054785036) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040053) (lf 6051207677487115059220) (lf 2040053) (lf 2040053)) (lf 1035930178205564986))) (node (node (node (lf 1204359) (lf 900822190256504856) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 8265060184905422045248) (lf 26941055131661) (lf 26941055131661)) (node (lf 53332287332377) (lf 1130496975964553252) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244303) (lf 1071984267011932264) (lf 3244303) (lf 3244303))) (node (node (lf 112710479126669) (lf 12886179904) (lf 112710479126669) (lf 112710479126669)) (node (lf 12886417560) (lf 1008918473831350348) (lf 12886417560) (lf 12886417560)) (node (lf 15504023779) (lf 134704134553680) (lf 15504023779) (lf 15504023779)) (lf 3227975)) (node (node (lf 117108525670547) (lf 13422641192) (lf 117108525670547) (lf 117108525670547)) (node (lf 125907571875973) (lf 1117018059967381604) (lf 125907571875973) (lf 125907571875973)) (node (lf 109412288176133265261609034) (lf 738665111585325064) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3473789)) (node (node (lf 2617548835) (lf 8486511174787770613804) (lf 2617548835) (lf 2617548835)) (node (lf 7449731143) (lf 1130534357749841932) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161176) (lf 7231871355800711905300) (lf 206716307161176) (lf 206716307161176)) (lf 1638535))) (node (node (node (lf 2483134469) (lf 112160387203096) (lf 2483134469) (lf 2483134469)) (node (lf 8707655931444491223180) (lf 1026926275271098432) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 104576584825608357357895706) (lf 1130496976098770982) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3244315)) (node (node (lf 1302673) (lf 1035944472997576788) (lf 1302673) (lf 1302673)) (node (lf 532539) (lf 8412697198885266473044) (lf 532539) (lf 532539)) (node (lf 128108474179749) (lf 138002265882694) (lf 128108474179749) (lf 128108474179749)) (lf 3178841)) (node (node (lf 711652314142883974) (lf 1035951066443415592) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 128107132035209) (lf 1130485978969063432) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826438324327) (lf 882780298453483528) (lf 69826438324327) (lf 69826438324327)) (lf 125354795688036)) (node (node (lf 3020234789) (lf 7822284280641524072506) (lf 3020234789) (lf 3020234789)) (node (lf 123709085556937) (lf 1130493676490096662) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007725) (lf 91264163037210) (lf 1007725) (lf 1007725)) (lf 1026940571136852058))) (node (node (node (lf 188423) (lf 83571340296216) (lf 188423) (lf 188423)) (node (lf 11879702695) (lf 116561655185492) (lf 11879702695) (lf 11879702695)) (node (lf 12913153249393756454942) (lf 1103509463195516966) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3408169)) (node (node (lf 3288473613) (lf 1117019161895043174) (lf 3288473613) (lf 3288473613)) (node (lf 106115490054320) (lf 1117009263874359380) (lf 106115490054320) (lf 106115490054320)) (node (lf 135805726957799) (lf 1130525566220091472) (lf 135805726957799) (lf 135805726957799)) (lf 3424613)) (node (node (lf 84122707067016) (lf 8043618180232095678508) (lf 84122707067016) (lf 84122707067016)) (node (lf 8043708269824413548682) (lf 137997836664840) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023669) (lf 666609715362562060) (lf 2023669) (lf 2023669)) (lf 1008900883591462956)) (node (node (lf 88859811084653856798556166) (lf 8412634134196832010298) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1794259) (lf 138000118136858) (lf 1794259) (lf 1794259)) (node (lf 17249018081) (lf 8560036937906308562980) (lf 17249018081) (lf 17249018081)) (lf 126452293746699)))) (node (node (node (node (lf 286731) (lf 774702701744554008) (lf 286731) (lf 286731)) (node (lf 90067113590792198824411146) (lf 126456320278586) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 134154714497172) (lf 16442245152) (lf 134154714497172) (lf 134154714497172)) (node (lf 3227913) (lf 999900283486847014) (lf 3227913) (lf 3227913))) (node (node (lf 106507) (lf 109963646304314) (lf 106507) (lf 106507)) (node (lf 105564995944592) (lf 8412670172889455689804) (lf 105564995944592) (lf 105564995944592)) (node (lf 15101313232) (lf 1103496269726875696) (lf 15101313232) (lf 15101313232)) (lf 3408183)) (node (node (lf 10134659219) (lf 102261695397928) (lf 10134659219) (lf 10134659219)) (node (lf 11953940561512599404548) (lf 8486529217773582450784) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136904835899593) (lf 828744803935240200) (lf 136904835899593) (lf 136904835899593)) (lf 3408249)) (node (node (lf 253979) (lf 918828890439909420) (lf 253979) (lf 253979)) (node (lf 1062963875027697804) (lf 1130496974353940492) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523817079) (lf 738671705165398036) (lf 8523817079) (lf 8523817079)) (lf 102263910547514))) (node (node (node (lf 1335435) (lf 8043645190834743672856) (lf 1335435) (lf 1335435)) (node (lf 97318390292645) (lf 8043735284817523802176) (lf 97318390292645) (lf 97318390292645)) (node (lf 1549291054346960920) (lf 138001058660388) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3178773)) (node (node (lf 6346382602072256233604) (lf 123158725361760) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1531963) (lf 1026932872340865100) (lf 1531963) (lf 1531963)) (node (lf 15504007331) (lf 138003608961118) (lf 15504007331) (lf 15504007331)) (lf 3195211)) (node (node (lf 117108525670533) (lf 112158642372648) (lf 117108525670533) (lf 117108525670533)) (node (lf 125908377182341) (lf 1117018060370149476) (lf 125908377182341) (lf 125908377182341)) (node (lf 1941613) (lf 828753600028393480) (lf 1941613) (lf 1941613)) (lf 3383707)) (node (node (lf 10699552938607316860963) (lf 1026915280154820652) (lf 10699552938607316860963) (lf 10699552938607316860963)) (node (lf 16040730831) (lf 1103478675661520916) (lf 16040730831) (lf 16040730831)) (node (lf 141303956185273) (lf 8560172037099036901396) (lf 141303956185273) (lf 141303956185273)) (lf 13690830859))) (node (node (node (lf 4630814725) (lf 8412670144302153367576) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 126456722931776) (lf 1433647) (lf 1433647)) (node (lf 137453853434058) (lf 138001058676774) (lf 137453853434058) (lf 137453853434058)) (lf 3211553)) (node (node (lf 1433739) (lf 1008926173768187994) (lf 1433739) (lf 1433739)) (node (lf 8523358239) (lf 8412724220483030745172) (lf 8523358239) (lf 8523358239)) (node (lf 9003074083391570215076) (lf 138003608223814) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391835)) (node (node (lf 48929945346069) (lf 15301640232) (lf 48929945346069) (lf 48929945346069)) (node (lf 127556839309448) (lf 1103472077786349576) (lf 127556839309448) (lf 127556839309448)) (node (lf 13503584176538181550126) (lf 1071931485487415304) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1278091)) (node (node (lf 6778363941) (lf 105565599039546) (lf 6778363941) (lf 6778363941)) (node (lf 1008921229322190992) (lf 134702523662358) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056429) (lf 1044925280483049504) (lf 2056429) (lf 2056429)) (lf 15033524320))) (node (node (node (lf 1237127) (lf 105563585773608) (lf 1237127) (lf 1237127)) (node (lf 16040452263) (lf 1117012567778066522) (lf 16040452263) (lf 16040452263)) (node (lf 123710025195679) (lf 1103478677137915946) (lf 123710025195679) (lf 123710025195679)) (lf 3195179)) (node (node (lf 5435957257) (lf 10470015082) (lf 5435957257) (lf 5435957257)) (node (lf 1153027620096901296) (lf 1117009264277127252) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 135805726941351) (lf 134706147213400) (lf 135805726941351) (lf 135805726941351)) (lf 3359079)) (node (node (lf 10404224882845061103626) (lf 7822284272944942678060) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 981897982089117834) (lf 1130517864806744072) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007219) (lf 8191020978444014092300) (lf 2007219) (lf 2007219)) (lf 94565113888779)) (node (node (lf 126455045701766) (lf 918836587021303866) (lf 126455045701766) (lf 126455045701766)) (node (lf 14698569875) (lf 16844898330) (lf 14698569875) (lf 14698569875)) (node (lf 3162371) (lf 999900283352629284) (lf 3162371) (lf 3162371)) (lf 136348770959466)))) (node (node (node (node (lf 548899) (lf 900814493674995736) (lf 548899) (lf 548899)) (node (lf 102816082665643) (lf 136351925076026) (lf 102816082665643) (lf 102816082665643)) (node (lf 16577716375) (lf 138002668584992) (lf 16577716375) (lf 16577716375)) (node (lf 3178765) (lf 101166881636400) (lf 3178765) (lf 3178765))) (node (node (lf 1155211) (lf 12483526714) (lf 1155211) (lf 1155211)) (node (lf 2523156) (lf 954875279644983372) (lf 2523156) (lf 2523156)) (node (lf 1859683) (lf 1103509463866605616) (lf 1859683) (lf 1859683)) (lf 3350935)) (node (node (lf 14161207443) (lf 954868679756480552) (lf 14161207443) (lf 14161207443)) (node (lf 125907571876035) (lf 1035951068054077536) (lf 125907571876035) (lf 125907571876035)) (node (lf 136355080093896) (lf 101164196823048) (lf 136355080093896) (lf 136355080093896)) (lf 3506553)) (node (node (lf 14966579351) (lf 954857686116761644) (lf 14966579351) (lf 14966579351)) (node (lf 5436465227) (lf 137998105100300) (lf 5436465227) (lf 5436465227)) (node (lf 1040503) (lf 6493992585651732906004) (lf 1040503) (lf 1040503)) (lf 1026926277485690944))) (node (node (node (lf 1597603) (lf 981894680130830360) (lf 1597603) (lf 1597603)) (node (lf 130303739125901) (lf 8265123235300205346880) (lf 130303739125901) (lf 130303739125901)) (node (lf 52233044189211) (lf 1103492970386636836) (lf 52233044189211) (lf 52233044189211)) (lf 3326229)) (node (node (lf 7527046286980775231620) (lf 1008918477186793548) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1126003273486450858) (lf 1035940072937799756) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 13134568226422340206660) (lf 138001863196740) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3244369)) (node (node (lf 954846693886673028) (lf 14227767336) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1468216364241534982) (lf 16643981418) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 7315693645) (lf 8560036922513145774088) (lf 7315693645) (lf 7315693645)) (lf 774702708119928856)) (node (node (lf 15235063971) (lf 126455380754476) (lf 15235063971) (lf 15235063971)) (node (lf 1071978771065200842) (lf 1130517865612050452) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1153058410180968632) (lf 82469277925398) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 1026937272333533268))) (node (node (node (lf 13221568645) (lf 119856968712216) (lf 13221568645) (lf 13221568645)) (node (lf 7449485359) (lf 12885934144) (lf 7449485359) (lf 7449485359)) (node (lf 6241869909) (lf 137999849930790) (lf 6241869909) (lf 6241869909)) (lf 3359011)) (node (node (lf 1695879) (lf 1026943870812586080) (lf 1695879) (lf 1695879)) (node (lf 8523309087) (lf 1008922873220038740) (lf 8523309087) (lf 8523309087)) (node (lf 61029942616103) (lf 1130517869235929162) (lf 61029942616103) (lf 61029942616103)) (lf 3277151)) (node (node (lf 18143619751945) (lf 868392) (lf 18143619751945) (lf 18143619751945)) (node (lf 58829979623499) (lf 1130496974085505032) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040706222) (lf 666609712409772044) (lf 16040706222) (lf 16040706222)) (lf 13422878760)) (node (node (lf 94569074278532) (lf 981894682412531770) (lf 94569074278532) (lf 94569074278532)) (node (lf 5704933443) (lf 137998776336406) (lf 5704933443) (lf 5704933443)) (node (lf 2105533) (lf 1044928579017981984) (lf 2105533) (lf 2105533)) (lf 15301640203))) (node (node (node (lf 79790579942186610048679940) (lf 125354795368488) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 35737416605737) (lf 125357748207716) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967070879) (lf 1130517867088445482) (lf 14967070879) (lf 14967070879)) (lf 3178801)) (node (node (lf 9731940489) (lf 837764092583575592) (lf 9731940489) (lf 9731940489)) (node (lf 5570601027) (lf 9150593986731289870426) (lf 5570601027) (lf 5570601027)) (node (lf 1108013067185963174) (lf 1103512766159634536) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3359083)) (node (node (lf 103914386137229) (lf 981894681473007660) (lf 103914386137229) (lf 103914386137229)) (node (lf 51132458688581) (lf 1103509461182251016) (lf 51132458688581) (lf 51132458688581)) (node (lf 2023603) (lf 882782497342226444) (lf 2023603) (lf 2023603)) (lf 11543863340)) (node (node (lf 22542605918217) (lf 954865384040333370) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132995624981) (lf 138003608223770) (lf 51132995624981) (lf 51132995624981)) (node (lf 3252619) (lf 8560172045895129923620) (lf 3252619) (lf 3252619)) (lf 16644137080)))) (node (node (node (node (lf 1204357) (lf 8412490000317058220056) (lf 1204357) (lf 1204357)) (node (lf 837764100167843978) (lf 13423345728) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16510501014) (lf 138004682096672) (lf 16510501014) (lf 16510501014)) (node (lf 3293453) (lf 111063023157322) (lf 3293453) (lf 3293453))) (node (node (lf 9887652990688889487364) (lf 954868684588482624) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 974887) (lf 119860458373196) (lf 974887) (lf 974887)) (node (lf 6778806307) (lf 134703329247300) (lf 6778806307) (lf 6778806307)) (lf 3227973)) (node (node (lf 5704458261) (lf 105560230330408) (lf 5704458261) (lf 5704458261)) (node (lf 117111747322053) (lf 136354475212896) (lf 117111747322053) (lf 117111747322053)) (node (lf 59930565173323) (lf 6125057697579801018376) (lf 59930565173323) (lf 59930565173323)) (lf 3375485)) (node (node (lf 10625756967207516225552) (lf 981879283881033772) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5302214727) (lf 134699570364428) (lf 5302214727) (lf 5302214727)) (node (lf 2023655) (lf 7674584206371291693076) (lf 2023655) (lf 2023655)) (lf 12886040640))) (node (node (node (lf 1409359877) (lf 109961364357144) (lf 1409359877) (lf 1409359877)) (node (lf 103915460010125) (lf 8412724209487914467392) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232909840411) (lf 134701180977188) (lf 52232909840411) (lf 52232909840411)) (lf 3277079)) (node (node (lf 647199) (lf 1117004868243882060) (lf 647199) (lf 647199)) (node (lf 12685107357) (lf 136353133035596) (lf 12685107357) (lf 12685107357)) (node (lf 13134568226422339960868) (lf 1130531062973005892) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3391829)) (node (node (lf 2080579607) (lf 119853881704488) (lf 2080579607) (lf 2080579607)) (node (lf 12027736546106338197510) (lf 134705744666728) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676909) (lf 792708307113869320) (lf 15906676909) (lf 15906676909)) (lf 83572212711448)) (node (node (lf 12013887651) (lf 136350985551916) (lf 12013887651) (lf 12013887651)) (node (lf 1513262256791076880) (lf 1130534358286712852) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1007707) (lf 8560172038198548529174) (lf 1007707) (lf 1007707)) (lf 116557561544788))) (node (node (node (lf 11074183301) (lf 1026904285038542872) (lf 11074183301) (lf 11074183301)) (node (lf 385063) (lf 1008918480139583564) (lf 385063) (lf 385063)) (node (lf 6241820749) (lf 1130517866820010022) (lf 6241820749) (lf 6241820749)) (lf 3227943)) (node (node (lf 7600842271574581133446) (lf 1035953269090599012) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1581121) (lf 1026937271729553492) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798886) (lf 1103509465611436106) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490145)) (node (node (lf 84122774184073) (lf 1032232) (lf 84122774184073) (lf 84122774184073)) (node (lf 99740291179273090748661770) (lf 138001058430984) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 6272559594774731063308) (lf 974947) (lf 974947)) (lf 1105960)) (node (node (lf 125355869642884) (lf 1117002671233892410) (lf 125355869642884) (lf 125355869642884)) (node (lf 1745107) (lf 1130534358420930582) (lf 1745107) (lf 1745107)) (node (lf 1153058959936815292) (lf 1044942872669356064) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 15436144742))) (node (node (node (lf 110511187370117) (lf 837764099160358956) (lf 110511187370117) (lf 110511187370117)) (node (lf 11215908654132681342992) (lf 15436677222) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332690018337) (lf 134702523875376) (lf 53332690018337) (lf 53332690018337)) (lf 3309873)) (node (node (lf 14026940553) (lf 981879282806915112) (lf 14026940553) (lf 14026940553)) (node (lf 15235326147) (lf 126458467762266) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755045) (lf 5534689829625983565832) (lf 66527500755045) (lf 66527500755045)) (lf 3244399)) (node (node (lf 103364630315148) (lf 109962706534444) (lf 103364630315148) (lf 103364630315148)) (node (lf 100344827939109294114897932) (lf 1130484879725854732) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1859795) (lf 882782497476739084) (lf 1859795) (lf 1859795)) (lf 981886982408585274)) (node (node (lf 57727112241161) (lf 119859250413626) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933972254741) (lf 137999715434528) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326211) (lf 828759099599880230) (lf 3326211) (lf 3326211)) (lf 136348502573176))))) (node (node (node (node (node (lf 286725) (lf 1035913686403563544) (lf 286725) (lf 286725)) (node (lf 10920940892388331929636) (lf 125356808634426) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12544200349672429617172) (lf 16443179040) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3383707) (lf 909828290939273254) (lf 3383707) (lf 3383707))) (node (node (lf 900803497552822404) (lf 11544002604) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105564995961004) (lf 136352864649336) (lf 105564995961004) (lf 105564995961004)) (node (lf 12986944728738600517664) (lf 138000521019440) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3506485)) (node (node (lf 1812111379) (lf 1116987273641295912) (lf 1812111379) (lf 1812111379)) (node (lf 55531042086981) (lf 136354072559706) (lf 55531042086981) (lf 55531042086981)) (node (lf 136904835916005) (lf 666607517547266056) (lf 136904835916005) (lf 136904835916005)) (lf 3424627)) (node (node (lf 270367) (lf 918828889097732140) (lf 270367) (lf 270367)) (node (lf 114912724033677) (lf 1130493675819008012) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007269) (lf 6124994653782087483412) (lf 2007269) (lf 2007269)) (lf 12483387450))) (node (node (node (lf 1335431) (lf 7527109335172172431384) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 8412634137495366893632) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426865689) (lf 1103478676735262756) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260687) (lf 8781650089261079969866) (lf 3260687) (lf 3260687))) (node (node (lf 95118293049477) (lf 105563586281536) (lf 95118293049477) (lf 95118293049477)) (node (lf 16644571321) (lf 123158993305676) (lf 16644571321) (lf 16644571321)) (node (lf 15369789635) (lf 138002669437008) (lf 15369789635) (lf 15369789635)) (lf 3260743)) (node (node (lf 86321931657349) (lf 1638440) (lf 86321931657349) (lf 86321931657349)) (node (lf 125908377247941) (lf 125352782151780) (lf 125908377247941) (lf 125908377247941)) (node (lf 109412288176133265261609002) (lf 8560027915313891016712) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3506557)) (node (node (lf 2885984291) (lf 1008900881645305900) (lf 2885984291) (lf 2885984291)) (node (lf 7449862223) (lf 1103472078591655956) (lf 7449862223) (lf 7449862223)) (node (lf 206716307046488) (lf 747678906701889556) (lf 206716307046488) (lf 206716307046488)) (lf 136352864723064))) (node (node (node (lf 4630618117) (lf 9150503878454858579992) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488486540) (lf 125357211287616) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 104576584816600607743361050) (lf 1103478676869480486) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3277083)) (node (node (lf 1433745) (lf 116558702395476) (lf 1433745) (lf 1433745)) (node (lf 8523358267) (lf 981901274113589332) (lf 8523358267) (lf 8523358267)) (node (lf 9003074085041039229124) (lf 138002668585030) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277145)) (node (node (lf 1253401) (lf 15033172008) (lf 1253401) (lf 1253401)) (node (lf 127557309112516) (lf 137997836304392) (lf 127557309112516) (lf 127557309112516)) (node (lf 61030076833839) (lf 7453367386077380771848) (lf 61030076833839) (lf 61030076833839)) (lf 126454307315814)) (node (node (lf 55528357437477) (lf 8043645209526441345082) (lf 55528357437477) (lf 55528357437477)) (node (lf 123709085524113) (lf 1130494776001740822) (lf 123709085524113) (lf 123709085524113)) (node (lf 893021) (lf 909818389160312858) (lf 893021) (lf 893021)) (lf 119855827992666))) (node (node (node (lf 319495) (lf 136349643374616) (lf 319495) (lf 319495)) (node (lf 16040468655) (lf 14228717652) (lf 16040468655) (lf 16040468655)) (node (lf 12913288357382577569822) (lf 1130531060959739942) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3457321)) (node (node (lf 5435957261) (lf 126454307209318) (lf 5435957261) (lf 5435957261)) (node (lf 140750441906360) (lf 116556689129556) (lf 140750441906360) (lf 140750441906360)) (node (lf 131407277777063) (lf 1103509466014089296) (lf 131407277777063) (lf 131407277777063)) (lf 3457381)) (node (node (lf 101165338640532) (lf 837764095804915756) (lf 101165338640532) (lf 101165338640532)) (node (lf 927853687049044106) (lf 1103492968507588616) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056437) (lf 7453151215494289850380) (lf 2056437) (lf 2056437)) (lf 1008900883859898412)) (node (node (lf 127005338427555) (lf 8486421110491804434490) (lf 127005338427555) (lf 127005338427555)) (node (lf 1728707) (lf 138000520839194) (lf 1728707) (lf 1728707)) (node (lf 17249018049) (lf 828759099465662500) (lf 17249018049) (lf 17249018049)) (lf 126453166358630)))) (node (node (node (node (lf 548875) (lf 1026904284635398168) (lf 548875) (lf 548875)) (node (lf 90068884478223274941366282) (lf 1035930177333149754) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1098995421161226388) (lf 16844898336) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260681) (lf 1044936279760633894) (lf 3260681) (lf 3260681))) (node (node (lf 221195) (lf 918836589034569786) (lf 221195) (lf 221195)) (node (lf 12550824099) (lf 954875278302806092) (lf 12550824099) (lf 12550824099)) (node (lf 17181712606) (lf 1130517867491098672) (lf 17181712606) (lf 17181712606)) (lf 3522871)) (node (node (lf 12013707411) (lf 12482723880) (lf 12013707411) (lf 12013707411)) (node (lf 11953940565910645915652) (lf 125359358771296) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117020816129425608) (lf 7453160220494521352200) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424633)) (node (node (lf 6375596059) (lf 8043735273822407524396) (lf 6375596059) (lf 6375596059)) (node (lf 1062962225558880396) (lf 1103478675124649996) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121147495) (lf 747678904554356756) (lf 8121147495) (lf 8121147495)) (lf 109964048203783))) (node (node (node (lf 1597579) (lf 8265006119719660945432) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 8265096213702441074752) (lf 97318390292621) (lf 97318390292621)) (node (lf 1549304248956297240) (lf 1103489671851704356) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3195157)) (node (node (lf 7526974222789667537028) (lf 1638556) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3959775259) (lf 125358016593996) (lf 3959775259) (lf 3959775259)) (node (lf 1035953273856082082) (lf 134705745166440) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3342667)) (node (node (lf 702645114753925252) (lf 1008922871206674472) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7822338331541218279556) (lf 15435907174) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315742821) (lf 747672309632122888) (lf 7315742821) (lf 7315742821)) (lf 3408255)) (node (node (lf 11208532131) (lf 125355869110316) (lf 11208532131) (lf 11208532131)) (node (lf 14966972619) (lf 134702523645972) (lf 14966972619) (lf 14966972619)) (node (lf 1153058410315284712) (lf 8781695095570539806740) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 13691347020))) (node (node (node (lf 9463472261) (lf 954846691000483864) (lf 9463472261) (lf 9463472261)) (node (lf 3288719403) (lf 12885770304) (lf 3288719403) (lf 3288719403)) (node (lf 137453652033738) (lf 1103489671985922086) (lf 137453652033738) (lf 137453652033738)) (lf 3244321)) (node (node (lf 1695883) (lf 1026940572277702746) (lf 1695883) (lf 1695883)) (node (lf 483375) (lf 8486511196778003169364) (lf 483375) (lf 483375)) (node (lf 9003074085041038983332) (lf 134705744511046) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3440987)) (node (node (lf 18143619768329) (lf 1117018059967332392) (lf 18143619768329) (lf 18143619768329)) (node (lf 127557309112456) (lf 1130493675550572552) (lf 127557309112456) (lf 127557309112456)) (node (lf 16040902862) (lf 8560199052099731406856) (lf 16040902862) (lf 16040902862)) (lf 136349911965816)) (node (node (lf 88255274378863047984037892) (lf 9150449853951027707962) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1008921229322158224) (lf 137998776188950) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056381) (lf 101166210138144) (lf 2056381) (lf 2056381)) (lf 1035953267681312868))) (node (node (node (lf 1368199) (lf 112160655638568) (lf 1368199) (lf 1368199)) (node (lf 1071953480082866342) (lf 119860190232666) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 15101321423) (lf 1130500274902138922) (lf 15101321423) (lf 15101321423)) (lf 3244331)) (node (node (lf 3288604689) (lf 16644276344) (lf 3288604689) (lf 3288604689)) (node (lf 1597507) (lf 8412724223781565628506) (lf 1597507) (lf 1597507)) (node (lf 1108016365787996386) (lf 138004682096728) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3408231)) (node (node (lf 10404368998033136959498) (lf 8265006130714777223212) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1679437) (lf 134699301928968) (lf 1679437) (lf 1679437)) (node (lf 2056439) (lf 8559955859918876213260) (lf 2056439) (lf 2056439)) (lf 11543085063)) (node (node (lf 126455515504774) (lf 8265096210403906191418) (lf 126455515504774) (lf 126455515504774)) (node (lf 1744981) (lf 138002265882650) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 1044936279626416164) (lf 3187075) (lf 3187075)) (lf 9060728938)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822194189957278826520) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102815948431523) (lf 12483280954) (lf 102815948431523) (lf 102815948431523)) (node (lf 16510599378) (lf 16845045792) (lf 16510599378) (lf 16510599378)) (node (lf 3195149) (lf 999900284157935664) (lf 3195149) (lf 3195149))) (node (node (lf 1400971) (lf 102265051398202) (lf 1400971) (lf 1400971)) (node (lf 20669825044) (lf 8265123241897275113548) (lf 20669825044) (lf 20669825044)) (node (lf 6913040483) (lf 1130531061630828592) (lf 6913040483) (lf 6913040483)) (lf 3547567)) (node (node (lf 945853788350218387) (lf 1008911876090232872) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 117111747289283) (lf 15033253984) (lf 117111747289283) (lf 117111747289283)) (node (lf 136355080077512) (lf 882780298318970888) (lf 136355080077512) (lf 136355080077512)) (lf 3539321)) (node (node (lf 10625612834976808763408) (lf 116559775957036) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 5436465223) (lf 1103492968776024076) (lf 5436465223) (lf 5436465223)) (node (lf 974951) (lf 7231862348601457147924) (lf 974951) (lf 974951)) (lf 1035933476740448320))) (node (node (node (lf 7158066364012550996100) (lf 1026930676404617240) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 8412697187890150195264) (lf 97318390243469) (lf 97318390243469)) (node (lf 51133398278219) (lf 1130514568150859812) (lf 51133398278219) (lf 51133398278219)) (lf 3162391)) (node (node (lf 253969) (lf 1026932875696308300) (lf 253969) (lf 253969)) (node (lf 137451504287914) (lf 13691076684) (lf 137451504287914) (lf 137451504287914)) (node (lf 13134568226422340206628) (lf 1130517868833275972) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3260753)) (node (node (lf 954848892909928580) (lf 1117009263874179112) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12027736546106338197510) (lf 1032298) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315693613) (lf 8781397851398063046664) (lf 7315693613) (lf 7315693613)) (lf 864774695634010119)) (node (node (lf 11476983971) (lf 11543593004) (lf 11476983971) (lf 11476983971)) (node (lf 1712209) (lf 137998642118676) (lf 1712209) (lf 1712209)) (node (lf 2056315) (lf 828753600967917590) (lf 2056315) (lf 2056315)) (lf 1026937272601968724))) (node (node (node (lf 10000375941) (lf 981868290106933272) (lf 10000375941) (lf 10000375941)) (node (lf 3154468903) (lf 1116998269160849472) (lf 3154468903) (lf 3154468903)) (node (lf 6241869901) (lf 1103492970520854566) (lf 6241869901) (lf 6241869901)) (lf 3227941)) (node (node (lf 1433759) (lf 1035951070067343456) (lf 1433759) (lf 1433759)) (node (lf 1040431) (lf 1026937270387376212) (lf 1040431) (lf 1040431)) (node (lf 57731273252903) (lf 134703731114058) (lf 57731273252903) (lf 57731273252903)) (lf 3318163)) (node (node (lf 48930482233365) (lf 136347495776296) (lf 48930482233365) (lf 48930482233365)) (node (lf 58829979639883) (lf 1103478674856214536) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407076245678) (lf 666609712812425228) (lf 131407076245678) (lf 131407076245678)) (lf 116557292929064)) (node (node (lf 125355869642914) (lf 1008916280176803898) (lf 125355869642914) (lf 125355869642914)) (node (lf 5704933395) (lf 1130525562327777302) (lf 5704933395) (lf 5704933395)) (node (lf 2007277) (lf 882802288551657504) (lf 2007277) (lf 2007277)) (lf 15301959780))) (node (node (node (lf 9739988966106397196292) (lf 10469851176) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 35737416572945) (lf 15302459492) (lf 35737416572945) (lf 35737416572945)) (node (lf 1008928926708908190) (lf 1130525563669954602) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3211569)) (node (node (lf 11879456909) (lf 864785690750451752) (lf 11879456909) (lf 11879456909)) (node (lf 5033746499) (lf 1008926171754922074) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365787996326) (lf 1130534363923857512) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3391851)) (node (node (lf 10537304204) (lf 1008916279237279788) (lf 10537304204) (lf 10537304204)) (node (lf 42336231399437) (lf 1103512759717183496) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056419) (lf 1044912086343483404) (lf 2056419) (lf 2056419)) (lf 1116987274648551468)) (node (node (lf 57727112241189) (lf 8265123232001670463546) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734814781461) (lf 138004279394330) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260675) (lf 828755801064947750) (lf 3260675) (lf 3260675)) (lf 1106046)))) (node (node (node (node (lf 1335429) (lf 774702705905336344) (lf 1335429) (lf 1335429)) (node (lf 837765199679471754) (lf 109964048711744) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16510599318) (lf 1103473179177041956) (lf 16510599318) (lf 16510599318)) (node (lf 3326221) (lf 1071967774337515594) (lf 3326221) (lf 3326221))) (node (node (lf 9887797105876965343236) (lf 981890282352754752) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 974871) (lf 981896877409255500) (lf 974871) (lf 974871)) (node (lf 7181492323) (lf 16443179078) (lf 7181492323) (lf 7181492323)) (lf 3342661)) (node (node (lf 5704425477) (lf 12885426216) (lf 5704425477) (lf 5704425477)) (node (lf 125907840344261) (lf 15033417824) (lf 125907840344261) (lf 125907840344261)) (node (lf 61030076801099) (lf 6493992579054663139336) (lf 61030076801099) (lf 61030076801099)) (lf 3391869)) (node (node (lf 87046201075363972919787536) (lf 119858310889516) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 6375989323) (lf 1130525561656688652) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 738671708655091732) (lf 2039929) (lf 2039929)) (lf 1116998270033264704))) (node (node (node (lf 2483101701) (lf 7822338305145354944536) (lf 2483101701) (lf 2483101701)) (node (lf 130303739076749) (lf 1008911876761583680) (lf 130303739076749) (lf 130303739076749)) (node (lf 50033349713947) (lf 1130525563267301412) (lf 50033349713947) (lf 50033349713947)) (lf 3326231)) (node (node (lf 647215) (lf 112160656048204) (lf 647215) (lf 647215)) (node (lf 12953559213) (lf 13691240524) (lf 12953559213) (lf 12953559213)) (node (lf 128108474425509) (lf 1103512763743715396) (lf 128108474425509) (lf 128108474425509)) (lf 3424597)) (node (node (lf 10256524826167014998022) (lf 14630469672) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 128107132035269) (lf 1103458883646619656) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906480301) (lf 8560081958509419560968) (lf 15906480301) (lf 15906480301)) (lf 10201653272)) (node (node (lf 15235113123) (lf 11543756844) (lf 15235113123) (lf 15235113123)) (node (lf 1513262256791060496) (lf 137998775828502) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 1007675) (lf 882795691481792538) (lf 1007675) (lf 1007675)) (lf 116557293273172))) (node (node (node (lf 13221666949) (lf 125354526933016) (lf 13221666949) (lf 13221666949)) (node (lf 7449468967) (lf 13691846732) (lf 7449468967) (lf 7449468967)) (node (lf 1826911) (lf 134701315194918) (lf 1826911) (lf 1826911)) (lf 3260711)) (node (node (lf 1187857) (lf 15302099044) (lf 1187857) (lf 1187857)) (node (lf 4362477601) (lf 126458065109076) (lf 4362477601) (lf 4362477601)) (node (lf 108203214755541699262988326) (lf 1103512764146368586) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3514795)) (node (node (lf 101715094462613) (lf 7084387488397454164012) (lf 101715094462613) (lf 101715094462613)) (node (lf 99740291233317385788735498) (lf 1103489669972656136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974931) (lf 6493920523659648335884) (lf 974931) (lf 974931)) (lf 1138728)) (node (node (lf 1368103) (lf 109963646058554) (lf 1368103) (lf 1368103)) (node (lf 14698586323) (lf 16844587034) (lf 14698586323) (lf 14698586323)) (node (lf 8523800687) (lf 6494001601647080685604) (lf 8523800687) (lf 8523800687)) (lf 15435874315))) (node (node (node (lf 110511187435657) (lf 864785696924631084) (lf 110511187435657) (lf 110511187435657)) (node (lf 11215908654132681310224) (lf 1638506) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53332689952801) (lf 138001058758704) (lf 53332689952801) (lf 53332689952801)) (lf 3375413)) (node (node (lf 14027202705) (lf 1008900880973791272) (lf 14027202705) (lf 14027202705)) (node (lf 14161633475) (lf 1035947769519194202) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498665) (lf 666607513789169672) (lf 57731273498665) (lf 57731273498665)) (lf 3285391)) (node (node (lf 103364630315148) (lf 7822338316140471222316) (lf 103364630315148) (lf 103364630315148)) (node (lf 114912724082885) (lf 1130485979237498892) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859763) (lf 7453367388276404027404) (lf 1859763) (lf 1859763)) (lf 981886982677020730)) (node (node (lf 26940786647049) (lf 981886981804605498) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132995510293) (lf 137999849668640) (lf 51132995510293) (lf 51132995510293)) (node (lf 3350935) (lf 792724799788285990) (lf 3350935) (lf 3350935)) (lf 85772107841560))))) (node (node (node (node (node (lf 548869) (lf 10470227992) (lf 548869) (lf 548869)) (node (lf 10920940888539839889416) (lf 9150611983537613340730) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 117112149942421) (lf 16845832224) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178761) (lf 936849888703545382) (lf 3178761) (lf 3178761))) (node (node (lf 900803498022609030) (lf 1116987276057837612) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 97318457409680) (lf 8043735291414593568844) (lf 97318457409680) (lf 97318457409680)) (node (lf 141302345490641) (lf 1103492971191943216) (lf 141302345490641) (lf 141302345490641)) (lf 3522869)) (node (node (lf 5570207763) (lf 94566456066088) (lf 5570207763) (lf 5570207763)) (node (lf 55531042021381) (lf 14630764634) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108608659657) (lf 675614713043927048) (lf 128108608659657) (lf 128108608659657)) (lf 3252619)) (node (node (lf 6375612447) (lf 112161729380396) (lf 6375612447) (lf 6375612447)) (node (lf 130306155323533) (lf 1103473177566429196) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007253) (lf 675621313871790100) (lf 2007253) (lf 2007253)) (lf 1116994971498381370))) (node (node (node (lf 1597575) (lf 8043618169236979400728) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 8486421113790339317824) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526963769369) (lf 1130500274499485732) (lf 66526963769369) (lf 66526963769369)) (lf 3293455)) (node (node (lf 112710479093893) (lf 112163609083980) (lf 112710479093893) (lf 112710479093893)) (node (lf 16644513944) (lf 9150593979034708475980) (lf 16644513944) (lf 16644513944)) (node (lf 15369789603) (lf 16443179096) (lf 15369789603) (lf 15369789603)) (lf 3293511)) (node (node (lf 117108525703317) (lf 13690830888) (lf 117108525703317) (lf 117108525703317)) (node (lf 117111747289221) (lf 136354743648356) (lf 117111747289221) (lf 117111747289221)) (node (lf 109412288167125515646877738) (lf 6272640657369000624136) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3539325)) (node (node (lf 2886000675) (lf 123156845821996) (lf 2886000675) (lf 2886000675)) (node (lf 14027448523) (lf 1130493676355878932) (lf 14027448523) (lf 14027448523)) (node (lf 141303956300009) (lf 7674593213570546450452) (lf 141303956300009) (lf 141303956300009)) (lf 1026932874287022156))) (node (node (node (lf 2483200005) (lf 8043735262827291246616) (lf 2483200005) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 9150611986836148224064) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122610245066955) (lf 1130500274633703462) (lf 122610245066955) (lf 122610245066955)) (lf 3293467)) (node (node (lf 1695889) (lf 14228357204) (lf 1695889) (lf 1695889)) (node (lf 532527) (lf 119860995244116) (lf 532527) (lf 532527)) (node (lf 9003074085041039229092) (lf 16442392646) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3342681)) (node (node (lf 18143619768341) (lf 123153758814248) (lf 18143619768341) (lf 18143619768341)) (node (lf 114362699776136) (lf 134699301470216) (lf 114362699776136) (lf 114362699776136)) (node (lf 69826438324303) (lf 8560172030501967134728) (lf 69826438324303) (lf 69826438324303)) (lf 1277959)) (node (node (lf 6778331173) (lf 8265006138411358617658) (lf 6778331173) (lf 6778331173)) (node (lf 8265082710607389065360) (lf 1130496975025029142) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 208915397443676) (lf 999890383049900058) (lf 208915397443676) (lf 208915397443676)) (lf 14630871130))) (node (node (node (lf 581639) (lf 10201579544) (lf 581639) (lf 581639)) (node (lf 11745452199) (lf 116561655349332) (lf 11745452199) (lf 11745452199)) (node (lf 15101321435) (lf 1103512761730449446) (lf 15101321435) (lf 15101321435)) (lf 3522857)) (node (node (lf 2214731785) (lf 1278058) (lf 2214731785) (lf 2214731785)) (node (lf 140750441906352) (lf 136353669906516) (lf 140750441906352) (lf 140750441906352)) (node (lf 135805324288167) (lf 1130534362313244752) (lf 135805324288167) (lf 135805324288167)) (lf 3506533)) (node (node (lf 101165338640520) (lf 102266124582956) (lf 101165338640520) (lf 101165338640520)) (node (lf 981897982156300426) (lf 1130514566271811592) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007267) (lf 7674512144379207122956) (lf 2007267) (lf 2007267)) (lf 94565113888775)) (node (node (lf 95668720124038) (lf 918836585679126586) (lf 95668720124038) (lf 95668720124038)) (node (lf 1728659) (lf 16845832218) (lf 1728659) (lf 1728659)) (node (lf 17248821441) (lf 792723700276658212) (lf 17248821441) (lf 17248821441)) (lf 1138794)))) (node (node (node (node (lf 286739) (lf 10200875032) (lf 286739) (lf 286739)) (node (lf 90068884532267570048622602) (lf 12483117114) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 134154714382484) (lf 134703730999328) (lf 134154714382484) (lf 134154714382484)) (node (lf 3293449) (lf 1071957877524906022) (lf 3293449) (lf 3293449))) (node (node (lf 352267) (lf 981886983817871418) (lf 352267) (lf 352267)) (node (lf 12550824083) (lf 116561923440716) (lf 12550824083) (lf 12550824083)) (node (lf 140752589668560) (lf 134701986283568) (lf 140752589668560) (lf 140752589668560)) (lf 3244351)) (node (node (lf 14161191059) (lf 102263037575208) (lf 14161191059) (lf 14161191059)) (node (lf 112713432342723) (lf 126458870415456) (lf 112713432342723) (lf 112713432342723)) (node (lf 136355080093924) (lf 675614716802023432) (lf 136355080093924) (lf 136355080093924)) (lf 3449251)) (node (node (lf 253975) (lf 8265096202707324796972) (lf 253975) (lf 253975)) (node (lf 1062963875027648652) (lf 1130500272888872972) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 991351) (lf 81369766297620) (lf 991351) (lf 991351)) (lf 981890281211904064))) (node (node (node (lf 1335443) (lf 105563317338136) (lf 1335443) (lf 1335443)) (node (lf 130304007577771) (lf 116561118134336) (lf 130304007577771) (lf 130304007577771)) (node (lf 1794139) (lf 134701180829732) (lf 1794139) (lf 1794139)) (lf 3227925)) (node (node (lf 7527046280383705464964) (lf 954875281658249292) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 137451571470514) (lf 9150611993433217990732) (lf 137451571470514) (lf 137451571470514)) (node (lf 1876069) (lf 134706147819630) (lf 1876069) (lf 1876069)) (lf 3490125)) (node (node (lf 7822122132367603810436) (lf 1026937269984591912) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8412670170696942895236) (lf 136354877866086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742797) (lf 7453232278088559411208) (lf 7315742797) (lf 7315742797)) (lf 3441023)) (node (node (lf 11476967587) (lf 9150611975841031946284) (lf 11476967587) (lf 11476967587)) (node (lf 16040714443) (lf 138001058529300) (lf 16040714443) (lf 16040714443)) (node (lf 1153058410315284664) (lf 999881586956779542) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1117004866834595916))) (node (node (node (lf 10000343173) (lf 116558433779736) (lf 10000343173) (lf 10000343173)) (node (lf 3288719399) (lf 105561572851776) (lf 3288719399) (lf 3288719399)) (node (lf 1126021967331868874) (lf 1130511269750145062) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3277089)) (node (node (lf 1302663) (lf 14631010394) (lf 1302663) (lf 1302663)) (node (lf 1040443) (lf 123159530176596) (lf 1040443) (lf 1040443)) (node (lf 1892455) (lf 138004279394374) (lf 1892455) (lf 1892455)) (lf 3490139)) (node (node (lf 48930482233367) (lf 125352782102568) (lf 48930482233367) (lf 48930482233367)) (node (lf 1663051) (lf 1103473177297993736) (lf 1663051) (lf 1663051)) (node (lf 16040902830) (lf 8781695088973470040072) (lf 16040902830) (lf 16040902830)) (lf 10470088830)) (node (node (lf 125905692565667) (lf 864793391492759610) (lf 125905692565667) (lf 125905692565667)) (node (lf 1728595) (lf 1130514567211335702) (lf 1728595) (lf 1728595)) (node (lf 2105589) (lf 91265370996768) (lf 2105589) (lf 2105589)) (lf 1035953267949748324))) (node (node (node (lf 1122313) (lf 116558702215208) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 15034024032) (lf 1450033) (lf 1450033)) (node (lf 15101321375) (lf 138000118366250) (lf 15101321375) (lf 15101321375)) (lf 3309867)) (node (node (lf 5436088337) (lf 1278078) (lf 5436088337) (lf 5436088337)) (node (lf 4765294659) (lf 1008926170412744794) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394278) (lf 1130531064717836382) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457383)) (node (node (lf 10404369013426501148682) (lf 864785693569187884) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 44535388921925) (lf 137997836812296) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023651) (lf 8781316788803793485836) (lf 2023651) (lf 2023651)) (lf 11543830572)) (node (node (lf 1035923583015338118) (lf 116560715481146) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933972369429) (lf 138002668584986) (lf 48933972369429) (lf 48933972369429)) (node (lf 3195139) (lf 882795691616272420) (lf 3195139) (lf 3195139)) (lf 16644104312)))) (node (node (node (node (lf 1106053) (lf 8043555118842196099096) (lf 1106053) (lf 1106053)) (node (lf 783720904639398026) (lf 1116994970625966138) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14899888278) (lf 138003608223776) (lf 14899888278) (lf 14899888278)) (node (lf 3244301) (lf 1044936280431722544) (lf 3244301) (lf 3244301))) (node (node (lf 1663115) (lf 109964048957504) (lf 1663115) (lf 1663115)) (node (lf 20669825044) (lf 8412697194487219961932) (lf 20669825044) (lf 20669825044)) (node (lf 7181475939) (lf 1103512762401538096) (lf 7181475939) (lf 7181475939)) (lf 3178821)) (node (node (lf 1220629) (lf 1026926274868150312) (lf 1220629) (lf 1220629)) (node (lf 125907840311491) (lf 1117015860944126048) (lf 125907840311491) (lf 125907840311491)) (node (lf 61030211084363) (lf 74772696530952) (lf 61030211084363) (lf 61030211084363)) (lf 3187075)) (node (node (lf 10625756950164884619280) (lf 954857687458938924) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 6376005711) (lf 1130514566540247052) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 738671707447132180) (lf 16712130791) (lf 16712130791)) (lf 12886007872))) (node (node (node (lf 1089541) (lf 109961364193304) (lf 1089541) (lf 1089541)) (node (lf 130304007577765) (lf 119859653066816) (lf 130304007577765) (lf 130304007577765)) (node (lf 51133398212635) (lf 1103496268921569316) (lf 51133398212635) (lf 51133398212635)) (lf 3211543)) (node (node (lf 385041) (lf 1035940074951065676) (lf 385041) (lf 385041)) (node (lf 12953559227) (lf 1117004865827848268) (lf 12953559227) (lf 12953559227)) (node (lf 13134550210374361710628) (lf 134703328460868) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3277139)) (node (node (lf 954848893111279748) (lf 116556688949288) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1468229558381068294) (lf 136347898544234) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 7315497005) (lf 765686708141637640) (lf 7315497005) (lf 7315497005)) (lf 1026904287253135384)) (node (node (lf 12013854883) (lf 1116987273641803820) (lf 12013854883) (lf 12013854883)) (node (lf 12396644407632502292496) (lf 1103509461987557396) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1040507) (lf 747680007421476886) (lf 1040507) (lf 1040507)) (lf 1035944471588290644))) (node (node (node (lf 11074117765) (lf 8412724187497681911832) (lf 11074117765) (lf 11074117765)) (node (lf 385067) (lf 954875284611039308) (lf 385067) (lf 385067)) (node (lf 6510321749) (lf 1130514568285077542) (lf 6510321749) (lf 6510321749)) (lf 3162407)) (node (node (lf 1695903) (lf 15033663584) (lf 1695903) (lf 1695903)) (node (lf 1040415) (lf 125358553464916) (lf 1040415) (lf 1040415)) (node (lf 61029808136231) (lf 138002265997386) (lf 61029808136231) (lf 61029808136231)) (lf 3408225)) (node (node (lf 48929945329673) (lf 8456585256) (lf 48929945329673) (lf 48929945329673)) (node (lf 58829979607107) (lf 1130500272620437512) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407076245678) (lf 6051198665889813790732) (lf 131407076245678) (lf 131407076245678)) (lf 126453166161960)) (node (node (lf 1026915284114751620) (lf 1035937877941076026) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107586579) (lf 1103509462121775126) (lf 6107586579) (lf 6107586579)) (node (lf 2007229) (lf 1044931877552914464) (lf 2007229) (lf 2007229)) (lf 1117018060974129252))) (node (node (node (lf 9740061023700435124228) (lf 1277992) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 91880723694654925561987088) (lf 1117018065336205412) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1843297) (lf 1103509463463952426) (lf 1843297) (lf 1843297)) (lf 3244337)) (node (node (lf 14026940557) (lf 109962705862696) (lf 14026940557) (lf 14026940557)) (node (lf 13624713411) (lf 1026940568922259546) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846502) (lf 5460866824533992112136) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3441003)) (node (node (lf 12617752724) (lf 109962706370604) (lf 12617752724) (lf 12617752724)) (node (lf 44535388872717) (lf 1130534357481406472) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056403) (lf 8560027917512914272268) (lf 2056403) (lf 2056403)) (lf 864793387331960839)) (node (node (lf 26940786663433) (lf 8486484160886587736122) (lf 26940786663433) (lf 26940786663433)) (node (lf 51133264076869) (lf 138004682096666) (lf 51133264076869) (lf 51133264076869)) (node (lf 3293443) (lf 7453250308979743342630) (lf 3293443) (lf 3293443)) (lf 1032203)))) (node (node (node (node (lf 1597573) (lf 94568200896536) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 7822338327135587500096) (lf 1417261) (lf 1417261)) (node (lf 135254830104726) (lf 1130494776941264932) (lf 135254830104726) (lf 135254830104726)) (node (lf 3162383) (lf 130854232637528) (lf 3162383) (lf 3162383))) (node (node (lf 81000834017446539126980612) (lf 1008911880117026880) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 170432221462550) (lf 8412724216084984234060) (lf 170432221462550) (lf 170432221462550)) (node (lf 7181459523) (lf 16845832262) (lf 7181459523) (lf 7181459523)) (lf 3162439)) (node (node (lf 10182981044251920580612) (lf 125357748158504) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 125908377215173) (lf 126459138850916) (lf 125908377215173) (lf 125908377215173)) (node (lf 61030076801067) (lf 828752500516749320) (lf 61030076801067) (lf 61030076801067)) (lf 3416479)) (node (node (lf 10625756967207516176400) (lf 981879285223211052) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 7449731147) (lf 1103509461450686476) (lf 7449731147) (lf 7449731147)) (node (lf 1693419988264484952) (lf 6494001592850987663380) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 105561572507659))) (node (node (node (lf 4630585349) (lf 8265060162915189489688) (lf 4630585349) (lf 4630585349)) (node (lf 6936768500368374268044) (lf 123158187999296) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 104576584825608357357961290) (lf 1103509463061299236) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3162395)) (node (node (lf 81605370723245044590002182) (lf 1008922875233304660) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953559197) (lf 1117004866230616140) (lf 12953559197) (lf 12953559197)) (node (lf 125909316706469) (lf 1130534361507938372) (lf 125909316706469) (lf 125909316706469)) (lf 3490133)) (node (node (lf 10268893331) (lf 119855223881768) (lf 10268893331) (lf 10268893331)) (node (lf 114912455598217) (lf 1130480481410842632) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307430383788) (lf 101164197281800) (lf 130307430383788) (lf 130307430383788)) (lf 10470121512)) (node (node (lf 1351717) (lf 900825491073138746) (lf 1351717) (lf 1351717)) (node (lf 114912858317001) (lf 137998775877654) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056411) (lf 765703198936973338) (lf 2056411) (lf 2056411)) (lf 1008926172627337306))) (node (node (node (lf 13221798021) (lf 126454038577176) (lf 13221798021) (lf 13221798021)) (node (lf 909359) (lf 981901280421822548) (lf 909359) (lf 909359)) (node (lf 69825498701915) (lf 137999850078246) (lf 69825498701915) (lf 69825498701915)) (lf 3309863)) (node (node (lf 1140957193) (lf 1117018062383415396) (lf 1140957193) (lf 1140957193)) (node (lf 106115557171377) (lf 9150621005030519259220) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777123) (lf 1130534361910591562) (lf 131407277777123) (lf 131407277777123)) (lf 3375461)) (node (node (lf 101715094462601) (lf 7527109346167288709164) (lf 101715094462601) (lf 101715094462601)) (node (lf 120410416455883) (lf 1130511267736879112) (lf 120410416455883) (lf 120410416455883)) (node (lf 811091) (lf 828743704692031500) (lf 811091) (lf 811091)) (lf 136348770959400)) (node (node (lf 6912548903) (lf 7822338323837052616762) (lf 6912548903) (lf 6912548903)) (node (lf 14295916739) (lf 137999715434522) (lf 14295916739) (lf 14295916739)) (node (lf 8523735135) (lf 828753601907441700) (lf 8523735135) (lf 8523735135)) (lf 15436177510))) (node (node (node (lf 684626317392527492) (lf 918828892453175340) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 106114751783085) (lf 136352864600170) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332555800609) (lf 1103489672657010736) (lf 53332555800609) (lf 53332555800609)) (lf 3391797)) (node (node (lf 936845489248239752) (lf 1026915279751708712) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 15235375299) (lf 14630600794) (lf 15235375299) (lf 15235375299)) (node (lf 66527500754985) (lf 6051198663690790535176) (lf 66527500754985) (lf 66527500754985)) (lf 3482023)) (node (node (lf 1302559) (lf 8043699245025388494892) (lf 1302559) (lf 1302559)) (node (lf 130306155323595) (lf 137998104739852) (lf 130306155323595) (lf 130306155323595)) (node (lf 1728691) (lf 8560172032700990390284) (lf 1728691) (lf 1728691)) (lf 1008908577555300359)) (node (node (lf 57727649128485) (lf 8412724206189379584058) (lf 57727649128485) (lf 57727649128485)) (node (lf 12544200349672429731908) (lf 138000118136864) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3449251) (lf 8560081975002093977638) (lf 3449251) (lf 3449251)) (lf 109961633005592))))))
set_option maxRecDepth 524288 in
private def p27881 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x74a7bac7191ee7188405f441d817e0eec20e861e9ee30ab46364f6f812a23aa7b6c5c1012a08ac10d4f6b9e5606527b4c2ad02d53d9e03080df013601d47b2cf290c2d3d8e156820a9ea701b47a94f61811e082a5e9cbd3017d3d7e130821c91d717044754f5d8c72193230ec6930c393d2e13182889e27024c07a82351e2523ae0da826704391fb62e687ed02ee3d2c16788ea9eb719bc00a86d50bed3d6613181e69e37168475bc5c70e161c7c38e4c158d06199637f866496df15b42bb841490c72dbc4314bf19d6e066a5e9c6fd0c492dbe5b78bbf02b22d0a5b7c151029e2d22431cbd3182a05345b747ed9cb63d242e685c905ce396c7a4886317e22d147ac8bbd022e3d2c3f68be705423c6a3f6c2cf0fd93c6e7a58953059e0a7414c8b3717c20a4c7a9868717be1a541008f1a97e317342e4816105c9218e7a58e5b1e9217342e48f5b177a218c5f88b4500d2013c03f80f905cd2fc60a88bf090c70b3c4314f5b80d6042c0a180d501ae064c5f98f5b1eba154c5fb4f5d97ba177c58c847b17e13d6e2e4848c9eb317342e4815d05c93d5e1328f429eab154c5ed460187a2109422986009ea7098c74b4e7b9cf612127a8c58b0b413d3e24884748d971c7c365470d8e1e1c327a6c627017d1aee38f86ba9cb70b6c52782c91cb53d262e08f489e9717045074f499392293e16182cf149d3d1e77a8f45899e1532725ce4b0b8d3d0e1d585528c5b18b438c86089e832f8c2908bec9e7f0f4471d4e519ca22d1279ec3b10aa53cee1d580da9e73035c2a946698e2e19a278dc7150b41308e6118f1b17153cde079807e9e6b0e8c1cc83911e463b6a799c5bf06ce3c8c1b6803901393cc6383865a9e5f07c40fb8b4c9847089c1118c229e5b057c03f4f2b8c9a3ca6383860a8bdb02fc21d861f18c217b423a86491d353c9e031813c9e4b03c405f4ccf89a6135c6674f238b7e025c1b38b9307023312790c0ed01d22d2278fc2911e3b3a2c2d04f1b84422e1278ccc5709ae330a33ac675013d185638c86149e2f2f8478ac4d717d538ee2b085c71c761c02755c4b50ac23aac36f4f1380ae02aa788c6591e1f1c643354f0d80ca3bd2785c181017e0274784c61f0e2e184a783c093009a02aa782c5cd009a013c0bd4f03807217e403b81e30c0e004c2f6869f06693aa61d38ea89db70e7c1d18cc28bfb1aa405f85fd0c5117e632b865f0bda17e430386a71db53c0631180be8be702fc30f86230bda17cc30386a31db73b6c03b4eff85de3bf605f83350c463bee38386a29df3197c36a86a69def01940338c529deb069c0f14ef3990a3bc626b8eee9d53024c2df8ea89ddf0bd419d4eed89ae0cd2775c3a319093ba642f88670a862182773c0511cbd3b9607883991db93b8e04d82770ceb185438c86749dc3025c1d380da8c731c1c31c4edf94a629342a18a4a9dbb02fc313827b0cf717e433d4edb800e0cd276cc08d011e2f8a76bc05703a518d638b86349d4302fc75086069dab01b40f346458dfa1912769c4cf06753b4675f86489d9f013403f8ecd82be106a765c50703b13b2638b86569d8f01a403f4ec58e321902761c2491d8306bc10e4e5586da16fc1c1838119a232fc6738067072a0bbc75e8cf1075a11d423b8e549d7f1c5c34f4ebd872a019c0c68ebb817e188c2f986a306653ae632481969d6f02fc75acea10c913ace05f86231d6317cc31c813c9d5f192c756c7190c593aae39587009d530e041b34e65812e3992753c5f90cbd3a9639686f58e3e1bd20edc65f017e17e431341d583aa00740ed4ea384ee02fc3398ea18e2e187a74fc0f104ee19cc2f6861f017e0e546684e9d88ea3a6e23b819a9d330e8466844198aee106274bc1ad03cd021603480849d2b172c2ba856500a2014c2654e93803e00cc0e9472980a6393a302c7290c0a1c6e38d85c69d2315dc2b6841a8d1b161c18d84088c07180c3464e8f8b0e16ba0dbc1b703721602051c2bf01453a362c185090b59180620086bf0b4618043894e8b8e1619fe38f867e9d1306cc01a46898e561a22743c58707b6049c2054e6985261a062e38e690d011c1638285608d7b1c3c35e46c98e561b22742c5c1055e0ac414682169d071c3c34040a3814605e2740c267042d39fe29c8325071139f62418e7b8e1a1c3c36c41b1836206bc73a4e7980d203e403f4e77955a2aec27d8ab08b67178c2d942b38b820ae41594e758b820aca739c0c3018e11d22d8c5990b6139c615e85da9cdf1a9431dc6fd0c7539b606680d3006939ae2e386e31cd31c3c39041b3836206cc2c04e67812e2dc4732c3ad06d5398e2cc85ac9cc3165c2d84e5f80d20d0c0414e5d8b0616ca72dc5c11421396603480f90105395e03483410105395619983b70d3e107638b86b0883315b420c4417883a15c420b4487890e176a729c3a9079a030c23a4e5196ce10ec5b84363812e0bdc1b14e4f80d203ec19f80829c9b01a407d833f01010d8e1be83a706c5392e39085ff8bfe1a041484e498b1e109c2d14e478a7a15dc2b48e458582176a721c2bf0bb5390622a85bb06a614bc71fc43f1c7b171c3648e3b8e561c6a71cc5a1096a38de38586e18e3e1b8271ac53d0bb538ce2dd845506a61112718c3c1078a036a717c7091c5b1cac3944e2b8b1e168a1f0c3df07c200d2714c53112a5389e0da826703dd) (q (ReplayFast.packedGroup 6 0x3e7416181948a3f147c63a4edb84ae3e4a75ec0d7019216fc1b58033059a3a6606a80cf03cd396e7cf82cd1ede05fc03083a307422fdc63c8cf103260ab460d8e5b17b533b623e841c992b3ca43594c27984e035c06a8c951dd6154c64c4c95984e3254642435784ae0ab4008801302e20d5c1084c95859a3dbc76c8c2718da095c0bf8061017e188c38386a301ae03242df8ced192a3a6419a82ed05ea3e0a74cc0d701aa133c2688f9499db309c5f282cd1ede31b4156817f01ae035406780c900c23e3c64c8c0319da32440c98bc91cb705347ce4ced9ede31b415685bf0b82177c4fe843b19120dac01981e6984f035c06a8553184d313e10185f380c217ca613cc4f059a3dbc1288c271db205fc03085cd0b92170460d8fab017e188c5ee8bff05ce1c1c15689cf13921a8c2908cec989f309c60d8061059a309c7b782511db205fc06b80c90b7e396c5ff85211f5602fc31187070d4633b46278bed06d62fac74bc2ed066533b67d580d7019201842df854318220dac60682ed0669313e1568c27059a3dbc2e685cb0b823a5c5fd8241044225a214ec29d1c75309e2e485cd05ce280e2e082dd14a60b3c4e5495d9db633441cd8cde921f187c05f479f85ba0ab44ae42cd81ae03542a982cc88730ab423e89c6859b0b34219c25f04b631a2166c90f059a05fc06a80c900c217042198c6917ee306c6788e99011a02fc30f87170c0e10e463c821d035e31047d0815919d910e65fb808d02fe018474c80bf0c421c6432080d7019216fc156816b02de0044001843b19be0d9c668836d1e162e8c7548ebd19cd10ce48782cd086631845f9843918ea0ab43cf83a319951e7e21c8c75034e2fcc046817f01ae032403085bf017e188431187190e0e19ac35182110a4233641b58ccb05da3bb221ccbf3011a05fc06b80d5019201842df85c1043a00cc0d081af06d630f466c81f3073e076c26b8cca8867243c0bf80610b9a16fc2e483a514060b9c219879f011a02fc31187070d4610e46138bfd18ae311c2ef8f54984f035462781f703e6309a7aac2dd087628e2627c17f0b92173417385df189e3d54608843b1f493ea610f8278989f177c7aa82dd189e3e927aac08d074a16fc51c8fa9189f10ec644479f8b92173417383a502fe2f845ee8be50bbe07dc16e879f1f5110ce50183a502fe023c2198be117ba2f940fb82dd1f51280e1d2890f02fe035c06480610b7e280c3f68be1189e3b647a080bf06d6188c78b8beb05da1c1c78ac6a30669313e0bf80d5019201842e0821d1efa3db40d08b7f17be022c0f98f1503b5280e1d2890f02fe018404680bf0c461c1c35184330872189437e86d30c3e1c5c30980d5019217042ef8a03087631c410c8f7d043e3e6c5cb4a0382fe119228fc5df0876119228cc5bf18e2177c21d8afc8873035c06a80c900c216fc2e0836b00660bb410e8c431dda31ba219c3a5121e05fc030808d017e188c38386a30c3e1c5c30980d7019216fc2ba856d08660d9c1b584f706da0bb421c82f7076a3aa428f85191e65147e0468c4f171200fc04e451980c23bb221cc0c901ae16fc1d2817f00c2023405f843306d60bb431187070d4610e45fe8eed181910e616685c9091e032406b83a502fe018404680bf0866187c38b86130b82177c1568a0d140611f479984d718b510ce2df85b50b82177c15689fd142210ec21c84330a3e146462b829b1c751a3e2df85c10d1d243e16680d50b7e170407380e901be03ac5ee8c171836300c5c08c131efa3aa45ff868f98220ab4290843b13f1076e0ed81e28c3700440b642cd859a064c5e2861b03be064c1668bc50c3607dc5e48f9f177a07cc5e18f6d178e0ab42e08a0b0aea15b427b461b8c36170416186278592243a30dc2cd03262f14313825b01ae0354030861b03c6133c2ab8bdb09ae2f32313c0d5019217040d081a7043a2f1a30dc2cd03262f145df80e704b6195c38b86730c3609f47c3461b83260b345df80e7177a02345e2825b02fe018432f86d50c4e02fc32d87070d1e19b430d80d701aa3eb45e381a7055a0b6410885471ea93eb60c98bbd011a2efc07380d50192170410c8f7d043e3e6c5be4fab874630327d4c25d00c203a405f861f0e2e19cc13e47038e3e1c0c2b042cd85320b327d3c1a7055a087c10542cd859a2ff27d2c5bf0b820b0c16489fc9f4716fc2e08a39059e27127d0c06103e600f403942cd85320b327cfc0d701aa154a30ccf290ced0b3630c8b8917c23e7c0a680e702fe035406480610b8206547ce864f059a0ab437e8c430cf2087410c8f7d035e087c6238c1f03fa09da30ccbe1011a3e7c0a680e702fe035406480610b8206547ce864f055a1bf462186190432087c7cd4f9d821202347ce4f9f853205340bf806117c2023408482c31f3b05ac758ceb10c853e6e01c809a9f33133c2ab4f9798f23db46204f958aae32627c9c25f18f13b4e16e827c83df3b4c0f74e9781aa033c74b4f9188fa0eea7c7c0d701aa13942ab4f8d874a3a6275ac0bf1d6a06727c5c0c301aa0a227c4c39d017d3e1e14c8bc89d83396c4e4466f8daa19ba613c5c1184e31b404a8ec09f0b3e145fb4f6d835e3db27c2c2ad18f13e0e1b58c888d371c1c34d4f81835e09127bfc6930d513df604985c1045a08627bdc2650aa53c2678480be9ef3015c1188f77835e) (ReplayFast.packedGroup 6 0x2dbc5c28c271986086c5c282ad0b820d545074fb18b9a17242e08c85181a0b9c7d0c2dd1391309e2df80b7072211d423b818b00c20e6c1ca895d19a63d0c6088cd704ca09ac0ac8c8918ae07dc16e807917f73cac0ce4b858436095c0c5808d00c202fc31087190c8219ac3558b8517f606a46614bfb970a2dbc5fd8cd119de309a65fc2630aa5309e5b78bfb0436095c046818b18a6069c6688c270a9a018426781db03ee3212613c26517f6154c6684bfb876233425c2c21b04ae02340c58061017e188c38386a30c421c64156833311d71904046801102d5083e06380d9050d06a61568257031602342da85c1087a10dc1ab852106b608441078a110a6e06a42ee8e3a912f0ec4677467587520ec4673421b83162dbc04685bf0b822e1404b83ad06ce0dac1b6803305ee2fec44b88eb1812087410d8261043e309c6688c53190a32cc1cc81f7007e3c8c33a8fd0984f0e8c1ca8cbf059a3ec401f8f65013d225e04b85bf075a02dc23a83670b9a172463783a3072a31e46398ea9184e0f0c0bc826517fe0b9c63682dd112d2fee2df83ad012e0dac17b82ed004e00cc03085c117f623ac604821d0866098405f861f0c461c5c38386070d463ec47e28fa118a52fee2df83ad012e0dac176806118de3f1435187070c4602fc1258c271db52e165b78bfb12ba3f2412f818b011a018405f86230e0e1a8c5c28f6f18e23f1c6374b859f92097c0c58fcb170a3f340c5808d18a6097c03080bf1f9e03447d0c0950c3e1c5c3398607016e170464281f71fa2087c10d802f035e30c414c8fa1179a05140a14fd184be09e27e7c0950b82086410f861f0e2e19cc12f8c8503ee09e27e6c25f011a062c03080bf0c461c1c32d86a31f9a315c78c8c8903ee078c009833a9f9b02340308cb9817e188c38386a319713bb617a8061017e188c38386a31dd92e1604a808d00c202fc2e082611eda3df410c821d043e06845c2861f0e2e184c0468c31172600f404d4b85811a018405f861f0e2e184c5c2803d1f36026c5c44f9b80c2135c0f981da970b187c38b8613011a3e6c5c24fcb84be02340c58061017e188c38386a318e2310c63780611de13f265b78bfb19be257463c809511d610cc0c5808d00c202fc31187070d4633447e3c2f51f8b01841994f998c3e1c5c3038c79012a23ac63480b70b823e5c1308fa1043a0514012802f0532050c5ed4bfb87622fec677c26b0aa52fee6278f9519de3e646618c6f07262fec6624f9987360e546388bfb19a53e56128825b188d33be62783b10316023403080bf0c461c1c351865b19de31bc7ca82691f313e5603085c118a631bc642809504d208740fb81a103c533be030835119730bd41994c4f87623dea16cc2d9011a062c1568c4e85b3037c07582d8989f33c412c8ccb0746018405f86230e0e1a8c7e28f951922313c50ac5c1142a150c5074c4f80c202fc31187070d46188438c866b0be60cd462781fd00260bbc6778c3d041632e40d684c300be087c0eb4f9599e2332c1d1825900c202fc30f87170c461c1c3518fc500da1ac405b82631cb6338c7e38f951f1d3f1e04b85bf05da0da41b683b89f8b33c466583a300c2318426b83389f8713445044fc198c233c42ba856d0b82332c7dfc4f71f7b135c5044f7d84c23df27ddc51d1c753ede04b80611f6d3ee605f861f0e2e1ac431187070d46025c7dbc5bf07720db419982ed06d1396e04b85bf1cb53ed617b8fb381ea0e3a72dc3a701fa396c1b54fb180c231a464c8cbf03ee00fc03b4faf8072027a7d6c0c70511283666f85750ada170427b8f1914193e4e074839b189d3bbe1c980611ddd3e3e03083349ed302fc31187070d460cd47adc4cf0a9d079e0f380be9eab1ac41dc4b97972e091476bc2230f3d3af603083389d6300441994e5b804e036a613c3af0aa530262e0809504d2087401985bf075e0daa5fdc3ab0d1f09a42a9435180c217046088c7101ce02544758269043a315c0d7825b186a02fc0f9803d03cf188c7948076816f035406b81e701be03ac05b8b7f17de3aa42a98f8e85b32e747548ce2859b2e8c7548ce6816f079c07380df170203ac6098ea918220b347b78bff1f3e306c29085bf0b8202dc15682f113f230241a8838513cd02de0f380e701be2e040758c131d5230441668f6f17fe3e7c60d852101d2300c05b8ed90d1e0ab460b8193177e042416c8bfb035a08d476b42d980c200f40d28f5b0421079e0f382d917d51a46156817085b31a4416c46298c5202fa5eacbd508762f3a348c19303ce0b347b78ed902fe01846068bcd0d2204240a68eb08d232f3463781091ed1147e38385f085b30b340f3851f1ede31bc76c817f00c20ab412b80bf0c421c64320866b1f3e05ac007820b043e332c1668f6f1db205fc03080bf0c4a1bf434881e7184e030c06a8cd10bbe3e4c16c451f81ae03542a98f8d199511962ef8464827b01840a6813c83cf0b347b78ed91cb605fc0308f9f1db602fc31286fd0da6187c38b86491d7a3e3c0f38c7918e22ffc7aa851e83cf3e7c75e8f8f059a3dbc76c8e5b02fe018476d80bf0c421c6433582ad03ce082c10f8fac83cf0b3406a80cf0342079a7d6cc271f3b030c06a82869f2b133c0f64f9385b60a0a7c7c2cd1ede3e0e3f68f4117ed0d76290835c9eab0b347b78be302fe01840c98bc7029a))) (q (q (ReplayFast.packedGroup 6 0x30c67d28fa295fb0b747d149fb9dd632624f3c3910d1d0b6616c89d3804e1aae2e685c91f4a0b9c7d1435d8bbe135c57e435180ee181c38b869f06650b6605b835104c60b641c8835d0d56154c7c68c3119951aae1ae839104c60e6c30d8e5b1ef6257230dcf3319a50d761c8839507263ccc66142d983160b6430d835104c63dbc01382cd0aa6279a166c2cd18de0d7466586918b7e170415685df13f90d7666883ab19890b661a882631ede023403082d90aa61a4216cc61b06a23dbc046806113a627ec76d80bf0c421c64355861b13f60d447b78027011a332416c83a9075a19d41ae8cd293f70ec41d58ce293a711745b7461b8316186a3dfc47d0f7d186e30d835113a633bc4f3cf6f004e02dc2df85c119a23ccc63782ad13f2148466149d38c360d447b7808d00c2274c348cedb017e188c38386a30c421c643208351004e023405b80611e660ccc4f380110d210b66013808d19e231d416c835d19b1274e65f835085a311741688cec86bb0bd41ae461b86a23dbc30d80270b7e170463782ad13f5186e0c583511ede186c76d89d299933dbc63a83ad13cf188c38386a31ede3f1c63849d386a2023403080bf0c461c1c351826300da07b426783388c370d447b78027011a01840c5861b18de0ab412b816f817e188438c864102dd0b461da85c908fa123c168461b875e0ec41a88f6f011a01844e9861b017e095c5ff49d3876a0d447b78027011a01842e4848f0c3602fc168847d04ae31d2168c5bf0b8227d41688af48c370d441318f5b0c461c1c35186210e32190472a8f8e86a30d44013861b0722279c7bd89d3186316fc1c880b708ea009c2e6895d198a025c1b38ea9078605e445449d38b7e0e4405b8475004e17041d1895d19ce025c1b38e5b078609847c289d293cf279c7c68cf1074630c24f3c3911ef5186e5b783511d62062c0468061016e3dec21980bf0c461c1c351861b13ce187c38b86490b7e11d423b8c0d19923c8e0ac81968c37018430d8cd09d63009c2df85750ada0ea41d88675059a316c27b84d715f5184e35087190d550d461a88391072a0e647bd8cd086a30d441da80b70b7e17243098f4e9967025413080da8d53025c1b3461383160d44046806107620eb421980bf0c461c1c351861318a63f1c62b4613811a062c03080bf0c421c64355866b0c82187c38b860707620eb40138613198632cc35483588c2702340c58061017e188c38386a30c421c6432080270c260ab475881708c2702340c58061017e188c38386a31f323f2c26b8f6d0be63bbc0f98c3486a3184c1a880271ef630c62df8ccb19a2177c5834b9380c202fc30f87170c0e01dc00281da8c270d4403080270c26009c2df85c11996314c66885df13fa0ab46378f6d186207cc49f461383160e4406c80cd011a17041d78cc318a6096c05f861f0c421c5c38c86130c8219ac3558cb306b2001c1ab8c6f1efa08645c9821f013d32ce12d80c7019a02341b6836f06e232cc5c98f7d00b231bc7d380ae8d53062c0468061000e0d5c03b8c6f03e63db4618435186a23dec2198395011a01840c580bf0c461c1c351861a8c3b310c7be8b888c370ccc19c82ed05ea282c78c8cde86a30e54046806103160d4421980bf0c461c1c35186210e3219040c58395004e0234030861b06650d461d7818b01b203341ca808d00c2170479180bf04ae096c1a88c4305ea3df410c83331712087c35483710c3a3eba791c0610c42188c38c87070c821a8c1998e558316009c046801105ea05c41568350996b02fc30f86230e2e1c1c30386a300ea001c1994c2789ae21ea5d9c6a70daa197c7a281e2970b03d444549e7874601844f382ed05ea282c78c8338941716fc4f5c09706d5279e1d18fc490f7170450540b98b9602641b8838b0b82279c4f5854313c9009e01380e701723032166c3a9198902e601380e701be03ac5c0809301d2300c30582ad01ba02dc03785bf0aea15b42e080b911163dec43d82cd09ee3aa41b38c5b0706135c1a389d6911701b413180da81732dbc1d680b890f715d42b685c11ef613dc6088c1b17fa14847de421b99a6339c290821a8c172ffc7be8b808bd72e647be8c72877b31e47be8ba28173009c07580df01d202e45b78061075219d46698c8d17320bd47be8c7303521c6435083328353190433586ab0351086e2ba856d0b823efc62d402796de02dc2e685cb0b82086c10482ad170a0eb46138027077a3ccc64285eb1e4633bc7d88099044633442a3824512d117ae1cc8cef19a10ef604b85bf16de0eb41b582f7196602dc23a847706ce0db410485cd0b96170462985eb1ef632141de8f230132088c122817910f50ef60fb803f00c201dc30587070d660ef22f5c3ad0b9a170466883991e4602640bc8892804f309c5b78b85075a086c156825707460e544458cef012e16fc1d6836b05ee0bb40188027016e11d41b382ad0b823dec2f583c313b117ae04680b700c2316c6468cb5034e07dc01f80770c0e1c5c2f58015020a04245d98bd102860574652488b812e16fc5b783ad016e11d41b3808d0b9a170472a8ce7078605e44454f33812e16fc1b582f7004e0d9c2e582631cb63ecc06d4c27970a025c2df8b6f075a0dac05b847506ce0db4176821b04ae02340c58061017e187c38b86b10c461c1c3518fc50c2611dc1db8f32970b) (ReplayFast.packedGroup 6 0x27960b78cc904c2154a4ebc2f500860dc4072809f002a147e28f861691d7009c4758b6693a7009400e8f2c91d7009c5a88b6b169a2cfc12d804306e203942fecf09013d05be0b785fd03163e0a2fec18b189e17f2444c43b17aa0a64630416f82de3a423f6c2c911111efe2e08299179a2f6c32f8fbc8ef7009c5a88299168518c621e84370bba147428b8e3a82df18c43df8f8302de1dea169ccf10b920b4a3bdc7ed0ada15d427b82ad0ef6315c6618c2719bd1dee156856d0aea13dc07c806b0b7e17242e083b308ea1244484877b0a4228246678c5309a231923bdc56d0aea13dc2df85c118d2334467a84d513ee28244eb8353078627921d9c2ad0b820ecc2908a110bbe3f021d9c56d0aea13dc07c85c919a233c421d89d312120b4e24783b319cd0b362908a0e82df18c43df87ed072201ac1698ed9059a0ea477b816f18ae330c3bd8cdf055a135c05f86210c461c6438388eb1e2905be3df8ed900d618c43f682cd07520b4c77b83910b7e1704156821b173227e42908c1b01de05ba10dc21b19892e66156856d0aea13dc77b83910b822e6429081a914121c6431080bf01de2ff426b8c0c97330e440358c691836069c07780bf0c421c64320866b04220d4c0b58003020a3c2c5dd8ba300aa056c79b4b939eea06a21d9c5bf0b820ab434889f508fa306a166c0c70aea15b427b83b3076a24241668cd919be0ab42ef8a0c859b0b3467882ad0a423f02166c56d0aea13dc21d82cd13a716fc2e082ad0d2227dc63484d519e924261a185111d2a020a3f6c0270aea15b42e08b5116ce2ddc156852109ee3ef45b147bf99923dea3bdccd301de304232bc027169203bc5b5451998f215d42b68c6f09ee2e6428c463198e218c463c839f188601940138b5301f22f8c03582d31db217342df85750ada2ffc3bd8657017e03840778b8b18e6024c02687bf068613bc667851918ea11d41e180ad02ee1f8e0ad807e8f7f013407c806b01051dee5ff8c7118f20e7c621806505a615d42b68657017e03bc6398c6f07522e6463a84f70a31195e63c839f1886019431187070d4631bc17a8b99066918c67ab8c7304ca009c5a980f917c631c403585bf0b922ffc6648c4f01b6123c63a843b0f7d0b4e12b89d2853710ec65540b78dfa18c2013c0b7004e0a6c1698f6f06ce0d4432b818517b9195e0138beb004e01845f28ed917ee03a41d180bf0c3e188c38b87070d621a8c32b8e971415195e0138bf707462f9407483a71f6e2fba1a8c3af19dd0b4e14d80b7004e018416980b5017617f41d68a0b05da0bdc5f48be517d62f8401f81f706a10b4e0138beb016e0a6c7ca82d3004e01845fb8be517c23c5c1d180e903ee2e4c2fc800b03c50b4e0138061075e302450582f717d22f945f08be3007e03a40fb80770c0e1c5c32b8f468537242414d82d31ede3ac234fc2dd0329197e5f98bda8bd73224636852119310b4e05b829b086615b42ba84f712ba009c5fb8bed17c2135c2f5887b05a62cc22f5c091004e2f940748eec85370a6c484436b81ee05f214dc29b004e2fb467782f5073602dc0138be504a22f840fb855304d22f8c0d3806117660cca1b3c25704a231b214dc0b7004e0ec42fe83ab0ef60e440308be517da2fac1288091197102de2f580b70b7e172c3f1829b1ede098c72d8eb1076a025c1b3836b1f6a222a14dc9090bd610cc3f1802700c216fc2e08edb012e0d9c1b5836d00660bb417b8be917ee2f8478b803f07460cec34f86a10d4e1c5c38c86d50d2e17bc32f830b06123d7c01387ed0a5a125c03085b51db22f8c0d38ef5002a07ec0f9829b07aa3aaa76dc5eb08662574013806117ee2f845f68eb109ae0bd47b6833b17be1a9c0d181f30daa197c0f14eb1804e3e0a3f1c7e31d6203642f58f6f1cb7009c3f680b717de2fdc72d8f409d63009c3f18edb1d622faa76dc02707522fba758c7e301b2009c05b8eb11cb62fba758c0270bfa17ac219839101b2033401387ed0b822fdc5f08bed1e8202447b68f7d043a2f7c5bf81a101be3e6a3f1c7e3121139565ed8ced853231a23f1c5eb0fc52fce2908bc6979f186c62b4b9998f2135c62147e381d60e4401387ed00c22fdc12f87e31ede3b647a083ad0bfa3ee23f1c02717ee097c07583910fda2f8426b8b991e820eb43f14b99804e01847b68f7d17be2dfc0f98f028fc7009c5fb8be109ae15b42ba84f704be03ac1c880610bfa2fcc2ef87e3017e188c38386a31d7917ae13285531eae009c48485eb17dd24260138bea8bd7009c1d78bed12123dbc01383b10bfa0e447ab877b04ca2f8c12b85ea9213009c1d7890917d9274e12d8c429213009c1d885fd07223d5c3bd826517c2096c2f5477b81ce03ac609461b85322f3a305cebf0c0d17f60c88bf28bd73d6c16cc061012217f4777402785b203a40738c030c160ab405b802705b203a406f80eb0ef617ac06e861b0b8216fc3be888b07522dba30dc5c10b7e009c30582ad0ef615d42b684f713ee24243bd85bf004e17044fc89fd0a86077c634460b85b203a40738c0305b2037c073860a8bd716fc2ba856d0b82323467385eb055a1a444fc89fd19c614842a18cd313ee0eb430d84f68ef71dec1d58f7b13a51dee16c80eb01be03a406e8027016e16fc2e08c8d173217ac13282ad01261dec06d8cc987622dba65fc2dd1389)) (q (ReplayFast.packedGroup 6 0x82e04a85cd0b9617047618218835317242e680b905ce05bc7ca818b011a15d42b6826d03422dbc1ae80690416024c07980db07220ea477b84f704ea0ab410d861d0c421c64320866b077a003c0d38171035231a21dec5c10422148460d82dd139509d663c8bff05ba3b7a105c0b902de17242e682e70342172c2e0824502f2177413a8b6f0b92173405c82e71f2a16fc10583a908ea11dc4eb420b817205bc2e485cd05ce06840bc85dd055a172c12288e516de16fc7a781a700ca0ab47ca818b011a0e4410587190c420ef410d420b855a023433581a90416088c5d145dd8b9a172c1228f950b7e16d463c8c4317fe019416e89d3113a21f445288a108a210f429885dd1f750d7601385c116ee2d4c5a48521055a3e820d0c5c10bd63dc4760416f82de17041348095043a06bc10c821f01723e540c5808d0342315c6448c35182201940f882dd01da279c75141a1817205bc1348f390b96173404a82690b82086410e81af049206840178025043e3e540c5808d004e279c1ae83b101b603cc2f68b5686bb17242e682e71f2a062c04685bf0a3e17b407980db0756123c77b862718b62ff41ae8c608c4f17242e682e70c4e22246184627811a062c7ca85190c461c1c32d8f5b03c607c40a1815f185517b60138b5116923c84797806505ba3a8a28fc0270b7e17242e08b5718063244079843b01b60eac2478c8d08fa28cc4fa82c515e905be7cf816e84eb2ff476b8b8882df02e40b78c71055a009c5b38069191217342df85c905ce304416e827501e601342f683b108ea124404185750ada0d0c28f45ed8b7e17044e289cf0b92336422f848d138d09d66388c890b9a172c2e08b9682df05bc1d580b91f2a062c04685cd0b7e17242e082e704ea310c6238bfd055a0b740768777139227141aa85ec84eb17242e680b905ce05bc1d58f950b7e170403286ab08ea11dc4eb80f713ca0ab455989f9009a30c44e08a4f141a282413a8626941317045044a0d80ca062c04680bf0c42188c38c87070c8219ac3518a0d1819270603485c105ba27241a989c10786020a4fcc0270b7e17045a482dd139227e44e24ab3817205bc3558f950b92173417383ab0b7e11d423b89d7004e2d5c034804d18fa0a643df8bc8949f17041aa8ec0941b0d5c19949e58b7e0eac23a84770b9217341738f950b8231b45ff82dd01da30c44f28a09939227e61a989c1078626fa4f2c18b011a066c32786fd0c4a02fc1aa8a4e93af01942e6817913a60ab42e087ed1129274e0c5808d0b7e31b45c58bff01c60b744b1c19b11422274327835517a5257631280be8d5717242e680b905ce1a44034877b009a1aac21d88890f7e32aa484c43b18611efe0af8f368ef717342e585c1048a05e43bd82ad0f7e239421d8c171dae2e72472c5bf0b8227144b182dd04462e023dfc5bf0b82324421d888e8ef716fc6368bff18ea0b7421d889c8d23009c2df85c116a62d5c5a48e51055a32fa30ec3931e49147e279854c82df16fc2e4816f16dd14661de8c8d1826338c0768f88877b0e4c05f80f101de300a1d9c5c9091e16fc6368bff18ea31cc1aec2dd087611f4519416f87623d3a05cc5c102de032406a817f01722fb45f0809100ca096c7cf8f8317ee3db47be8219043a0e7c5ef8b7f043e0074021835d0bfa03845ee435d804e2d141ba837117d2393c5f742d38a423b0214dc43b0d220b4a05cc16f0172315c30d80d71ef6337c78c856d0aea13dc2e6819319b2177c50682ad18e223947be8178817302e40b780d71ef610cc2b6857509ee257477b808d02fe030c06a80cf0192170414d8e5506ba08247b68f7d0432087410f81a10766314c5e28bfd0c3a307c17a81090086038400a851f01350ece013829916862f345df8bc316fa242426b80e117b207d40ed435d8ada15d427b85c10ef624243df8c531886319415685211f850a6e0b780d71ef6035406780c90b9a17242e0819306ba0ecc28c821d11d60b9414d8c30817315b40b780d71ef615d427b80b918ae337c78c861b19a617240c98c11091e336423e85df162502e60b780d71ef610cc2b6857509ee257477b808d02fe16fc2e083bd017202647be8e550f7e187462d8bfd055a14840778b9313f11efe14c87bf055a2f1a05cc56d0aea13dc2e685cb071605e472a89d718b62e241b880b9059e22f21dec16f01ae3dec219895d1dee023406a80cf019217342e485c103260d741d985191eda087447582e5186210ec61e8ce3182e3df41de8b9c8a33146463a43bd86e203940218f0a82df0ef45f0816f05322ef20b7c3bd004e2d142e0816f012a098410e8be711d703e44e943bd831602344f284330b8205bc04a8261043a00944758a0913ee2f3c7be80951eda09842e08219043e0874046856d0aea13dc4ae8ef7034208241de89d70c3a316c60f837101ca010c7858bfc93af172c1c5829917a22df45e683710172135c1678ab2877b02345ed8ce7077a3e5c668810913ad2826046818b0ada15dc20f88eb8ada27942ba84f712ba3bdc2e0816f012a098410e802f004a086410f8f7d1eda08242e685cb16de27dc1c588eb01f2274c06d814302b611b40bd8cb11412187462f8c5b17fa120445983711941282664f8c07194a32a426b848111a927de07e83a901b50d762b6857509ee009c2df8b5116ee2d8c728835d16e1) (ReplayFast.packedGroup 6 0x17ec00a45f78bee00522fac5f5002917c62f880148bdf17bc00a451f81ce018428f477781e60134763474180da3d62356c5971d191aae2cc8e8e8d47025474045b38b0616ca348c5831cc102ce04980b2815f024c05744c78b0a131a1b2c09706c90da604b836883d701b40f541e980da07a20f6c06d03d9087604a821c842f025410b42af8b820aba2d6c5830b59102e2c3840a889316fc224444b8b7e112a226c5bf0899050e0358142810301a4040408780d2021a056c093015902ae04980aa8163024c05844c58b0a1312266c585099913262c284c889971614265440f8b0e103a204c587081110362c3840c810701a404145af8b0616ba15ac5c105690ac62e082b0889f16fc2274675869e01fa0f7c09503dd19ae0288e588cbf03ec773465b80da389a320c02716ed18fe0138b708c63009c5b54627804e2d9a312c02716c5188e0138b5e8c43009c5ab461f804e2d4a30ec02716a1186e0138b4c8bdb009c5a445eb804e2d022efc027167d17760138b448b6b14e42ed451f9ed601ca28cc5e90bb5145e29e8240891f094407682dd04ed10f62f382bd1c690ba623a83e308990b8e17485d305c50ece34986ac8727014473c435d809e1f8a1abc7170c7d0cd604580e3044e010c04d42cd80620cc20f7c5c11ebd02fe0138b5a8173071c71c407f81723dbc03f8bed1f062fac1cd82f5059a3dbc76c8bdd030a2fac0338be304ae2f9407680bf0c461c1c35182dd0b921734173826b00da0cd40d681ee866b2f941358f6f17c617342e58bdf0482088447a854f03fe13945fa42cd80fe2fb405c8f6f1f062fac17a839b04d62f8c12b8ed91eae2fbc5ee8067030a03bc7b4426d835a086e1358ed48417098c14341a180660cc20b7c4e50a9d01fe2e485cd03420b9c05c8f6f0b8201fc6448c1118e20b7410d407f817206842e485cd05ce0d740b7807f04160ab419a826d06ba0ab419a80fb1ede01b42e685650aea15b42e585771e6e393c0418343098a09d41208f0702ee0a6e0ad841a84eb06b40ec426d8b9a3dbc2e58245055a03ec03685650aea170472780830686131413682cd0b9a172c12285c11932306c611879e84db06b40eb420b8b9217341738f6f06ce31e47b78c6d17fe0b741058c75075203b41cf818b1db216fc2b6857718de019c05f861f0e2e192474d843708e9082e2df843b04d901fe05c81a10b921734173835d1ede05bc14d82ad066a09d403f85bf0b92030c0638f4e80ff3dbc2e485cd05ce0a6c036856d0aee01fc20d815f041632c214dc5bf0b6a31b463c8bff05ba294c5268631146d09d61d9829b055a324460b82dd04e905be05c826b1e8605ba19ac5bf0b9617040268f0500a60e34447889106a62232168c141083505be05c826b034217242e682e703163dbc1b38ed900da33bc06680d707621dec1d9816f0a3e146431086230e321c1c320866b0d460d5c2a78f6f02de062c2678393066a332c6628c0d087603c4168435d9ede009c5ab8691112e0d720d0c1a1004e2d9c21e80b8886f064c20d41a1817210dc0d0843d81f2098c7b7806d0b9a15b42e485cb0aee0a2414382e51ea63b3c12341a1804e2ddc0138f6f034110de5b780b904c63cf21c9c39b072633120b7c5c9091e17040338c6f1996331460682ad08fa1dfa05cc16f01722f942e685c905ce280c5ee43bd80a639321aac5931c750b4e1348556853b01a4028808284330b3c529420b8b820ab416941a9887a10dc71d41a18b822d4c15682cc82df05bc05c8f950352068462b8c891822019416e80ed077a33640c9861a834306a406a80c90b92173405c82e702de17045b781930342086410582310bbe087c6188437087a3e540c5808d0b6a177416e80ed1e920d542f5851d0a2e17b414e8bc48bdb019476e45eb98d2310403281f11d4517767c38c46834317242e682e7034217742efcbfd05322efa2eec2dd1e92197c67685210532310a13ac5bf0b8227144e4843b0a4233c20d4c5c90b9a02e4173816f1f2a062c04685bf0352315c6448cdf1822019416e80ed04ea0ef466c85dd0132177c23a8e9b0c9e1bf43128f35017d177e1c885de8bbb322460880ed011a17342df81790416036445288a108ea151c23b8bf0877b30440c5808d1f1a02fc30f87170c92066c23d8cd684eb322460882dd0b92173417385c118e2086e15689ca835317242e680b905ce05bc0d4821b04ea0ef42ee8c07004e2d2402680690ada15dc3df841a8bbb3e5416e85dd18d215d42b684f71dbd177607682dd031602342df80650bba0e7c05f861f0e2e192474e85df80ca02542e080d90752086410f82311dca3a8c0f88c388bbb019407682dd031602342df85dd08ea3a6c32786fd0c4a02fc1cd8cd08bbb019404a85c101b219d410c821f04623a7c0f88c40877b3e540c5808d0b9a16fc0bc820b01b211d423b83bd17fa306c7d58b8100ca038c05f86230e0e1a8c7788c0c877b062c04682dd01da1d042df896284eb17242e680b905ce05bc1de8275121231821dec5c90b9a0b9c4848c1684eb17242e682e704ea062c04680ed00ca3e541cf80bf0c461c1c35185c90b9a0b9c484839f00ca3bc4665427599e210ec57e426d8bbe28e210dcf95188e300c4fd8c99043615b42bb841b004e2d5c02680690f7e31f210dc065031602345c780e1017e188c38386a31de5)))) (q (q (q (ReplayFast.packedGroup 6 0x1a40b14e5b80da07a401580da9cb31c2c37084b29caf170415b85da9cab179c7384e51809e0212727c6870529393624b84b29c6b148c75285e09c4f162c2cf4daf8bb205e40bb8055015d339e2518ce697a3131c262805f17a110fe228845f087d33d6189832300690b3600d82cc99e317943794cef894613ca676c31f0695339e28384c499c7165424e8e3a99bf032c66cc02b1da9335e1e1849099a71c2c668c67f0525333e14986870e2a168a665c53b0b0a176a664c4b5198b1b943414cc38b36106a65fc5a319631c2c655c67f05211d2e650874a9953125c25a4ca5812e01fa650c2bf1871327e1a9852299330d4c21f4c91884632261e8840098fb11642fd4c7986a6149a360c2930d0e1b0263ac3dd089930f661e874a98e70a2411f44df89be1602638c6530dca12ca637c6f10a4931b61228c69819603041444b5b87362d6a301c5a10c061c52632c3cd0715110622f844098c3025c627c3e308991bf601c80751eca1bf261ec785005203240a18093187a313c2e9817898bf0afc0bc4c4f989e316e15f82e498af024c629c5d902f1313e161879a988719fc620c117052530f6049815d02e930e604981788b5f16642d74bc997920ffa61ac5990bca16ba3c5c2c90f1530c61318c229857016405741bd837606f42c04c27811e09347a64c23835a07a260fcbd5058202b260dc0fd07950e7e1cf82f5182f135c19d4c1389ae0ce2608c0f5045a02ba606ce370b41301e035841686e3125c25c436f86e20dbc6b04b499d6e38aa1d9cb49066500561d9801497ff178c2cc82a30b5d2d4e5a9833897fb016c099488980922222316c3fb0c5a01d25fac1030212354a316c62d023d2fce0318eb297e3017c26181d883130624392864302d502ce26585390a7602ca5f7c3a309a20cea2a3c525041239d2145c0f5015d0a1614580c50509118623085470bc12fa6054817c97cf125425a4be58d8e1b7a09bc5e50bb504c609b801b02612f7e28586f297bb10242bd84c497b70f743464bd987ba10225eac0f7015d2f4e02c838317a30bdc1964bcf8b5a15bc2634bcd8d0e0a425e4c6bf0e012f1e1ee840a96ef14b45bb4bc5863e103a5e1c57b098e131402f82f906592efe1ed840a977b0c942654bbb9d060a4a5d9c30308112e8e2538034973b162c2d146d98e16168a36bc6d70db21aec38684010aba168a5ccc12b08192e5e25384a500692e4e2108401022e05f25c7c3e308912e2e15c85da888b114c2224b89824e102a5c0c6f10ca515662e385590b452dfe75b859e96fb06bc10b4b778122023c5b74b719d6e168a366c6cd0e1a168a5b7c4970a4d11161e88444801701943538efb1d4e3c0400581e296d702441cf869496cf01640564b63831e062c0c88dae96bf080c5adc2f516af0cec5a9c60b00ed2d462c281d8969b00fc19d8b498c1601d25a2c265075615425a1c47108952d0629e838c967f031c06285529383026c4e08196962703e40298e568a3f0b740c2851e95fb0f8c233844e956703940228377013d293e07e8286947300f403b44ad895a1602519c0d5028528361ed84088eff08e43bf4a098dc61b3421f4a039e2608d40bb82bf051527e61e8843e93eb11dc1e649e781fa0a22340c68105290b7e16f85da93cb3d9404e49d78216057409649d38326050a3f1c04f0fc50e4e0af8392939f099414149cb84b23c024e4c3db0d19271e24083b6938b0bbc19949c18c2a192a4b1c1e300260cea25ec4bd0b01243e07d8e5e921318d412148f58902065a472c1b303b1228631d85f4847708f411d85da913b1a5431486071efe01dc0038332912319847bf8336911f1a5475c488d8d2a3d520e6c4b1039922261fd811e836306c40e947e382c23b1a05bc0b70be91efe2b0867c8f3f0bbc19d477f870e02ba3bdc10b0285090e0c481091e4d08fe12185d9047d1cae73584b88e4f03dc1c280ae8e4b18e479342fb85f60be42c047238d1219f2390c04f1d8d1c760718043044e1c7238fcef906751c760458ee28bfb022c2fe41db80ca076a38cc0e11e151c5e0488f9285b30e6c16c45f980ce17e2387c08f1ec51c1e1cb8f9088cb094476943a5874a1192382c08b1ecd16c62c185b0827b060c09e46ff872a3e3a37ec08b1f5d1be62df8e6680ef018403b407380c201ca03ac06100e901e603080788a5316e429445278b72149a292c5b90a49148e2dc8522888716ec221443f8b7610fa0b5c08d02d5027e045809e841b023c106416d811a05b20b8c08d02e10cde03383368137022c04d435b81220d6a199c06706650cee033833a8673019c19c41e380ca078a1acc09106b10276045809c8423023c10845e18b6e1782222c5bb088911062dd84408de7160c731435d80d60d72371c70f0e091b7638786e28d6f1c7c35b45f18e0e17c232ac7070ca918be383862e8d2b1c5c48746878d2a1a1a338c6950ce1199e34a86668db71b7436d46cf8dba1b3a35fc6dd0d7d1abe36e86ae8de31bfc37c46ef8dfe1bba372c6ff0dc91586395856083571cac0d546eb8e561bca363c72b0dd51a4e34986c68d3b1a4c34e46d58daa1bc21ecc6fd07b11b4e37e86d28d8b1bf4362464f8dfa193a2f7c7190bdd1a6638c86988b8f1c9c2e347018e4a171a35bc71d0b8d194e39185c68bf71c842e345618e0215821ecc6b707b106ae32981aa802b) (ReplayFast.packedGroup 6 0x251a80dc303022e405a80cc1c31281405e7278370913f0c0c08b840c9133227c22c8898a02b045c2054a939592115454950138a5e14b45455011931a11444c74e7d839624ba713ce7d1c4d30362968c0d1c993a965558ea52005403e229845b152d39ae7358e4ca01b114c75b500b892e16e471d50098a6a401e0e58e4a9ce31704738500588a6116c54e50038a8616442f046d98e061b6254ac45308b6115c54a500188a6115c57a4fd183963f427ffc5630ace13b2497c1c3125d2fde07c8bf68dab1b543534fe19fc21b9a7fec1c7120d3fee00e87409263070c4984ff98b2a15825d1c4cd098e0ca45d14ff7838e23e27fac2bb08923fce2bf82ae9fe315f41574fef892e16e42c982910d0619f4372856107e20dc27f6c1cb196332c47154cbf839632fa1fec5a30e161b8433f837107fa0a5a7f5c985166d3f662c68fd89fd3072c1484fe787f60dc27f2c1cb052d22fe29688be955712742a18522930b16dc3404983930614d42998984930726ac29b8aaa917f14c42978982915f3f944578459117d3f9622d84571165393e72786e889130e9c2444fe38a5e14b454f4aaf8a5e14b45574fe18d7e1012745ce8b0b3d3f7e0df82909fbb0fac2244fdb874e0d927ecc4fb0b413f5e2998e589fab0d14029834c9fa732c47a84fd18b72125c2968e6b09693f3e2cd8580971717045c54fcd812e0f84204840b05ee048c01a4b9993d60e9c1c74835884e20d2193c32717313f2e15e81369f93098410e4fc782360a4a7e2c5830bc6176a300c11b0c012dbe2968b6e97271c2c35d8b929f87166c20a4fc18b3613da7d7c5b9093a16343818fae9f7f100c35f86e69f7b0a4c7458f509ef70ebc1348f7a9f7727ac17f82f709893dee10e803313d51b362c584210d9a3e62397cf7b0e5d3ee62108a6e9f6f15ec2b7841499cf0c746734fb5837e0c0c2654fb38b6e3dc27d8c4f909d93ebe38585a09c7b16dc71e4fa78a0a128c7d34e3d9c7a3e627d5c59908293e9e2cb84ec9f4b19f41484fa38a8629ea7d0c543161d3e6e2a18adc9f330f4421f4f97806a0a3c1f385809f2b03c44464f93892e02e628080b89f2314b451d4f8f803e07627c6c5630bb53e261408248826f160c09b4f87863a132a7c2ccd31c553e0e1948f7d83a2132a7bdc70d1ea13dd6194838e9ee31adc3858f509edf06d4133821c9edb06bc0ec4f238a5a2b5a75bc5b70b162dc22d2ceb70b493c0e2dc8b7096bf0e6c5af49c181c22702501c0f514053a560758f329cb313ec72c4c9181d63a5260fc0f104f9304e0738f2285b303ac16c4c0980863c0a5fbc2631d2d2fb62298c90968706345a14beb8746304a0c4c10903112f8e020809a8e1f095c387470781de1c1a232c0ed08c90e960c883a48e0b00e4382488180be22021b8c52d06e1082e07c820a97c303dc60f477f81ee1dfa37cc0270df11f76046809117da2fac0478be31ede2f846048bf70aea15b43ee4f6b8bc616ba733c04d1ccd3d8e1508c349eb33d647b180ae9ed31aa41b283dd1ecf0bdc2064f63803a007c10b80d906c93d7e26b80049eb715fc73a4f59818a031c10b803306c93d561d8826901b51f7626b84f70fb93d3e0d68ed49e9313f40e2853517cd3d1e13181ec9e8b00bc00d81d8996b32d4000800d07653d060d681ea9e7b0bbc19b45f98442123a169c3af05a5001600285f89e733ce4590853315693ce6297852d15593cde42e8843060a213a79ac0f905113cce24083ba9e5f01341a18e66825f013c085815b025d220611584c3035e075a439c3dd0891039607283990bf90bee2c082fb095712ac01a46a3836a1a8a434c8690386071c440486990d2072c439454f8b3613b22a6c54d01b2153a20ec25101e21072796c377008a03941ca82ef138a1a8477d86990d660c2421183b69e4b0bbc1ca8ab30c2e3bec19944b38a6612ca72cc58d092a39642d04e8189ae3a021ffc45307a20ffa717c5e11c5e168a790c117177d309e7b0866f184d3c662f184909e2f060c0818f269e2b0df41b18bc706593c3631786429e1715ec2064f0980da3c1e2cd84f29e07089c04f42df85c20b7a77cc5e709193bd60d381da9de709547864e9180d63a42778c14f0306067233acf1d0525189e33a86269913114c64440098d4a3bec31d8f0100123c9a776c6830cca081a775c4970a5a12d2773c4a3098d3b962bd856f083534f669e8d328e33023438c4ee3837e0a5a76fc495096513d633f829689e313d42b784f09b0f05346c34edb8b1617821acc2f506b13b660e38290800b004c0028b569daf0aec0bb475383be1d4a3dbc7b70ea93b3e3038ebf06653b0e0ec8ec18a76176a5a6c2ef16993ae6035841a8f7f1efc1484d3b83e207cc69d4eb3998a0a4223fc47f0d6d3a8e06980cf00d63a8a6c2c5991d613426036806b00d23acc68481571b093ace036806902a2052c6804eb180d63aae1ed841a8f6f077c3db4ea388360f8c23a4e9f8aa613d269fcc0701a6033c03584750b320f8c20d4d0b9a7e053c6854d3d83e234f25f4c2c117d13a760fb81f31bc93a6e0368cee9d2f3b1c00e8ed49d2b18343528333000e01d22fcc5f903c53a3e15c82ae9d0309740f140bd867602f40f14e79809a03cc0404e718576176a5a1c43b02e10d7e1af8b429ccf03cc0414e638912301c7184e619006046c4604e5f80d6)) (q (ReplayFast.packedGroup 6 0x295c0c48937134506262dd87010d9e0f44719808d0bf63a0c38d8689055618040c48e3b052239a414f84a10392019424f4a57893a158249bcff10a0e166c27984150d463d6a498c5bb0bf63a0c14880470e021b3c71d84a1093d178652b85e108623e642dd851d12620d4c52f89970bf63a0c14881c3126d24c62dd89930bf63a0c498829094bf0aec21f4a5788622a3a24fc5bb1c821b8c719818d093e041453045e188622b3a28eca9514bd06a605181a8892716e45a444458a56163c24941a988620aec52b8a9514de2f3415d8fb51ece29ac38d8e2d0e021b3c22281a9150a3dd453f41a9956e2afc21f859308be06a428e85e09f6b2f3421090450a56262c555858b09270f442d1870b0cfe1aec381829107fe124c7da504588424112530c16b0c8a17d252bca611f32295c5335045979a2d227cccf990a6e14bc4c94f99951a14c44be4f7586a63e62222c441088a2afc1a98b369c7b0f447194a878b7616e45774a5f94be11642288a8694bf2a2422a8ac094af295c52f903b14c52f4e52b845914c11b361a986cc979b16e471e49a5979a1562220c3d1088126064d2852f0a6226024d2caa30a6e269258bc2bb1fe214e4262831720890d7e57085311329028e15d8ff10a72028c18e84cb0362029c02d817a8147414c05182bb1fe214e42188b1107c60d7c22683cd162e06c42658bd302f12c5e29c80a71ee92c4629c82bb1fe22ae40d884cb062e412c55cc539003e029c1948ab895e72e645888af319c62c5a82ac1c31c95414e2f48a72a0a317042c08ea32085412e15d82af0562413c146904a95e72bcc1e88ad098cb024c04b80c1019a3192827c021209141368218e74a097411406882169c4b117c2a183531c49412615782b1012a410a823c0950561411615d82af20870a341478034a057024c0bd4e7f85760ac47ac81789cdb11445824b998b7616e458045598e2a156255ccb99071920ce08f8eaf032d10c621883dd10e611341d6840910630c94293c2f706c910c6815852710662ae415d8a0d063e39b42188e7f127220c455d8a6b20770d4c21f4831863e20c273fc939207629fa736c32b06320f6c2cc8d3f0816048c72980351cda032423a4e538b0a170414684a70b012ae673f89c91ca5262e55c852f0a62262a55cc9b90a6e2ae2817cb350a6226f2419c8332057283418f8a8290773a1c41d4833941a0c944198939a05e14bc29889869067283449c8833208641148158b04a08b0aec21f8353064a40ac55d5043941a0c7c53e503d988205f2419ca0d063e0c9449c903b106320c454d883308b23ada429ce8710a520ce2138e871065151e24e85430a8d20c622882bb087e0d4c75b84271d0e20c281dc58b0b6e2a642fd870d0b4620de2138e87106d40a6599853113753d9e7b3852f0a6226227b3c9b70a6e2ada555d02f0a5e2a6a49ccb1d086310c457844c18522070c49c4431941a2c5421882bb064a2ef42db85c1154a40dc58d835308aa04dc2f2865309821bc45558b0f0b2e16b2771cff1098910c65de8431063e29ba5dec531134d10c6771858b0a723d9c2db870b0e121bd435b8e2d0862128c5de44319f422c3c76d843115553b8e2db8ee308aa2a92771c5c71f66102434384f90af6103c26481171dc53d9e2d084f917b9149e15d80970a4e0eb423a80d51d09339e13584f2961314e46734a738b0a14e47384527a056149c4de85271ece21cc539899d057626ec1a7843f207614bc4c34527a056149a21fc451087d149e5398f670a6221cc15d85b90a4e2c242fd870d1672392474388669613114454e903d1611149e29882bb0b720d3c81486530b8e17ec37886870e1a2aac21f8b0515f640ec7a884a305220da427c81bf05ee132221fc5b90e361b2432986f1087e157c293904184120ac2814c2bb08b21144582903b15353d9e4d3887314e614c481485b90b8e1a1c15d8f670a720c947f88fdf099540f62c78539064a3fc426284cb09f206fc78f502990e640f4814503f8366074a81ec2bb0b822bc458e8455154a14e409b8b1b20773fc45de502990e60aec81590289ecf0a4c1b4811705fa3d9a814c5850b8217a42ed8539205140de58e82c9147d26160e589849c7b16dc2dd8b0294e738f45398b1515c22e3c22b9036a073045c0bb5037a05a2c844da8aff039616ec725495592aa40ce0e182909c7b239c5c78a73162a40cc81b902f1c7940de15d85850b8214e42ed90350bca2cca81acb350592293271ec34f158a2b8457f8e3d166940ce539903316292b1622b8451158940ce1a78ae115fe1b3459a42fb8b8200d414682fa94e721cc539502f956a14dc4da4a7394e60f6c817503185ee0da2817cfab166540ae1ed8faa94e740ac506830305ee0da418d83db1f8629ca816cb210a6a26d2815d02720530da417e82f70811409e1928a0ca04b01540554bbd864a14e45de84c5037e13e47e94a9988b2114454c5023824e103a72cc9b90a6a2c9253ccbb3097129ce5398a7912ee14d472c50218396408254bc45908a22a5a47ec1cb038e23f257ac45f200524160e581c712092a7657a845108b22a7257acaa908aa2bd2576ca9f08aa2bb247dc1cb11f5310e2d1840d18861c2a73dce7b0b4540862fd889f9d061b7414a889f0971407e2048303181940762fd8e83202a0a4a483c58f0172241a4a3c9a90386) (ReplayFast.packedGroup 6 0x289422b893b200d289629a852d136d250e051893784522c9a47dc53503963f947f389a490a30f4435e4817884e213a3e2c1a7049a309a396c22915cd1c6e27d850112851b662298f3e8d7b163c36c43fd87fa0fdc1fc90168ce30dc41fd82968ca714d429689928c0b167c71b8ca8845308a40518b0d04522c5411489a7045224dc0e5860515ea2b3a302c1cb15e214b42dc84531c9517fe8008ad2887f0aec157432985760d84053904285f73e8458e4229814608a47b1843f0bfe216c30282fb15ee0ca456a45ff887e028c1148f630bca160c51a8a4305f6295c2ff42fb8bca160c0518d851cae0bec29f45ff8b7217ec35e85ff15ae130442e45ff90a22a1c561443f845217942c180a314862f34338843f146a17fc2288ac515321f1417d45ff9ec617ec74186bd144a194c2ff8bbf022e2eea329c4c10e5917fe7f48992887f10fc2288a5f11f62bd221fc4970a5a3d8c2f286530bf617fc21f83d106a910fe296843e8bff3a0c38d85ff03963f1c40b471b8e362632338ca43179a028c11486711cb22c0c37589b88ce3179429686711b0a194c17d8a9c8ce314b433885fb0bfe2b260e58ffc948708a4302cf6305762e3c1f18473055e0a3c0a1860491f7071c47d4a358a5639c2512cfe913351c6e0e585fe8ce3115c2288ac885f7160c738859913920f6c50683270b5a2efc18a85110246315c17d46058b32106a114c0a3126e08a430286710e36214e1648b288e370aec5218a49144a40ec51a46718ce20b2411480a30c0a24dc38d4671814608a433886050576294c514903b149919c649b82290146181433846538b3228342d683030ca519c65e688528ca713e4535452583962bd2114c0a304522ca41648a448453028c15d8ab90b3224dc5e6871b10a60b24114443fa00e2652114c451149a25c40e58fd1092e14942e38653087e13e429086710dca0d3c2d6822906e2174404c83030719214e4ce8aff03962bcc4298a5f1c952bce57a8a5f15e62b1a57aca0d20362efa38dcbcd160e26f4375c451200d1496228871b0dd641042924af382361a0255cd02d0a6214b44d64ab588ae4042555c1c7130524de15d8937057631841f1844d1a7e0d841578af3208529ae2dc8e6a814f0494053817a94bf115c5544a5788ae11445614a278b7616e44cd49839d6632a24bbc653092e31ba4a4c1df09b524c60ae8176917f0c6c811481d83862522396cfe910391b0680389768c0b22fc4c145e182ee05e402a813288630f9418041b1874e1aa20d4cead0d41028e05181b119e2028c0d885e514e606a4218850b0a0a17845c7845d0c0a29f422c89390b721adc3968a83200629ea302c939156a16e455e8a8f1562400c22b86048bc310c42f28a730a3a142c28282bb12722f3435b872d0bc229f4534903b1505178655a8abd15362bd455845a780b205ea194c11b0d822fb20e4cb19133906c60518431057606c42d38d3f06520abc2bf8573089a025c52f81c88b4f06c405184310b4e24c428e84a3179a24e42e3868714d617822d3d035179a06a421885a70a3a289c5748b0712720f446718b30944f2f3449c84310a3a1adc39682bb144e295a54accf50989295e1648a36944f10fc22f835320060b2451345a78362169a4a3d039080124c605185971d360ca22d3cab90a720aec54a41b18576169c4988b8f1fe20abc2bf844d075a0d9400f82f70362295c26549318b4e24e44a385b9035210c4155851d0b8e1a1c555808d126226f4819895a926324e458b85b90b8e1a1c7348b11130e26743b6859307a224c2588c2911632070c1e8845f1c82249a555c5b912721c043678aab16222ba2555c5b90e021b3c2e38687162e2aac2208b19a06624f258bc2c9145d2c4655e8e3d160d169e051850b0576161429c8a7318ca169c5888ff51fe22bcc0d884cb062e0f8c8284af3814e05e2555c45708822672554c451158d251e051850b14f906a60518431206e1794539898103522b4c5548b1908b616e42e38687128e0a420d4c5b7014640dc2f28a7313022aac2e386870352269a555c0a3206e17945398aaa8bc33f7c26341c99fe207242f04aab886225564aa8ace952b3b8c18b904a865314e415d8ee3063a0ca46328b16950f046c7344a6b8ba21bca52fc5d10b59295e15d81791b5e024c0628e8493330ac415785410d4615cc27b4989951e116457085b90d6e1cb43858ae91ea23b6c27c85410a9e3e6a4aac45b154924ee2db85b9166d06261d683648147062405182bb126f0abc2bf8e7f089924a681c8e688c03116454745e197a22f0c226455d8946153a260c11b17d907261578ee3051a0a3c67a41a98522070c4a24189814606a40c481c91609086e10d854e83932e647b384310a3a1c0435781c907a213042ae85e10c020d4c720847906f20fec73446019ece17ec7418989206624a22f0c4310a3a2e640e4855d07a23d9c15d8aa71c82117449b8af28abb3d9c2fd8e8312aa26da260c1c9086214745cc8f670e021afc1e88401093f045c76b41c988622b9a0c4c0a3031210c428e8aab0392127c21084931556266c2ac86870522070c49d44a18aba2dc224fc431158d072654389990bf63a0c2604189814606a42f08189084216ec218851d03922d22222c4a3099107262dd844483132c544c083d10b7610c428e82bb0e362a94720845d0b1e))) (q (q (ReplayFast.packedGroup 6 0x2a4a053c0a3014e179c24882bb087e15ac1468e70814f028c053829712f2029c05182970a4a29f2068c3db203d029e1478ab9014e11844da85b9092e2654068858b0db22672068c99f0b1e1b62053c28f02d60d540538ae1179a2ae41ef8afe814f0d54053853f093629a2053c2bb0146110461c83c3055e3a140bb80a70afe15cc0689043061e0a6c1a344418882148a29fca190592299a291cae1084a2182220c0a3064e11042128523059220ba291c42510aa126e2298670888328bc1ffc2c915d10a3e1478b39059229421efc453200d0d5615d82af0afe113404b8e8501a20ffa147c28f07be028a147c28f15720d544b782c913710d5605185e3064e16642d680b9088226741e88453092e16e41aa428f81460a3c1efce8717fd0a5e5ed83de851f028c2f18ab902d616642d680b9051e29f405185e30b3216b427c81cb19521ba4343829707f20fec535428f88822b820b5c16b087e15fc2b9828f0816049c24cc41b13a61052249c34d1faa3b1a242c70b0cfe3c8414943df86360f0c34683df092217441c48e6509150ff624b852285571404492416b82d62ae42308bcd055612141fe8b35201a2bfa242c9bd0b1612121fec1cb134a114c1fe858b160d0aae0518ac715d22b844ca858b1d6e125c0e586050b46115427c870b151e299437083c3055612e2242c99d08a62dc2230c3270145110e5638455151d1006280891c82d710fc0b580a3064e2e6451282bb15ce2c1422983d10e021afc4a343ff851e15fc15d844d065217820b5c0a3057617047e2853f01460aec2e08fc50a560c9c0b58bcd01721004570416b81460c9c15d85c11f8a14ac24b85b90bc615cc2d680b908820ffc22983d102d60d561aa897a87ff0ffc4ce444189f2260c0e58ff688032bfc22986c082d7114c0b543ff839616e45218a6c864f119c5c743158bce1242155c30306890a361c381788453165c2f18e8c8173178c66b40a3817208a40518b0c845302e411480a3051a2c8c1558421084e2b54743885a8557028c11480b9051a2c8c4d5881d19610a3605c80a3051a10fc2bf831508b20aac21383271d0e102441a831b10810c9e22c84570afe295c3da87b31516212c194844c85570c54228843f0afe0a3405c80a308020ffc54b87c30f820c9c2c782aa88030c5422b80b901462b5a155c2ab20850c5621f85730afe0a3405c80a308023a1c18a8427106a2efc2048eb10e6e04ac18890428803028c55c828d0172124c2108ad687af0f6c80e4315814602e414683150b162ae478143158b7226c42988b4885570c54621428d814624dc05cc0b9162a02e421f828f051a15fc155840b0812045c095830307ae1d8c3b28035062225d2155c72d017217fc39680b9087e15f42bf82bb0892113422e834f0802072c15584970a5a163c71c83fd09f62b4c56689991c69100621f857f089a0d3c2b9844908ba1cb424b852d017215f415d89a90b1e38d454e8ea51ea215047d889a2855714b40b5c5b9200d02e621f828f051a15fc11480b902d60aac2058409024e04ac2008837084e0c4439c873b208510063f587e9006a0c4453f42ab82d602e421f82ab07fe10042288fed1335100621f816b05560ffc0518ab90ab21a1c14881cb144e2d221ffc57f0576112422683ad154629e2155c0b9045228944db893b055602e411489b703961fa451287eb02d610fc147828d0afe0aec224844d08e229e408b812b1fd600d422c8361156d0aae3758b0082d702e421f857f0e5a05ac2138421109a194c3dd8ae50f72264c2db9007158a11642268329151905ae39680b90b1e0aac2308443179a12144cd89b90ed61d9c4c983d10d7a168c24c849b0e161aec36583ff08021104183811902d512165e69008888710fc05c872d18c2110a230c457197e264a221c57f089a0a3c15d8fed0ed20ac42f0817906523d620b5c18b14c102e621f828f051a15f42b9857f0eea262405c8e8702d6109c758840b0812045c095830307ae1ccc44f881287af072c80b416b8f7e05ac228845912fe27244b9416b920e125c2c585b905561af42d1870b0e121c4c36586f51c5a1b6c5bb899d08be0f5c2308edb090a120c2a4818501de1dcc3b7876d1ee63b140b58443069e0d4c52f8986920f125c29689068f7f125c29685b9204211444a1858b0f7d02e64c48775092e14b454384211552265c2c580b911f12aa629685b91552401a543c9890eea3fb455a8a8694bf0c9c01a83150601262621f828d0ae615fc15d8b8f089a11c44c48a7902563ac47e64989887e15fc2268b8f08e6117463087750a5a0a3c2be857315e610847518a5f06522622579c2bb02ee2a8e08b8f84953b1c2c37a904116dd2a1e2968492913f0c4401a47758eea1cb421f857f045226ec24b852d0b72072c44f8e6d0bf51dd6396843f051a15fc11482bb10e611342388a79022e04ac54387751f992a1e0e582950d061b945d9837094f310340bd83831ed123ee22a8aa28dbb045c73444b59d6612d2255c59b0b0212a425546718a5a16e40e585fb1d061b7433845ff8bfe14b424b858b017216e447e8a43125917fe29685b915a626a42ff85fb1d061b7447d4a5f8286106a4a1cbcd133e163c3dfc497039614d43df83cf03960a4434186e514f11cb6396894294873fbc7254a358a8213c2396c229163608a44dd872d0452) (ReplayFast.packedGroup 6 0x175c39b47cf8ac615a475c47378e6e30f21b5ca8706d629ac2128877101e247c27c85850b061f3c4d5491f8b0a0aac48f4a6b86d6160c4ac47cf822e159c2b185d70ad2106c20a84ed09e60504535436b950e160c3e7850106d6046c432436b8a0229dc1b58a8c95270ec420a4a8d89f216142b385630b0615a43f789ab069a106c20a84ed09e601f40a083b104d626a21b5c4f90a02045c2c285670ac6175c2c185690fde26ac3f9841b082a13b427988ed02820ea4135836b01b529de2c18a808f9f13e408b85850ace158c2eb85830ad21f3c53b88df083610540c98aa309da13cc535c3b104d62a4c0be80f701e60d323e7ca87084213fc2c28a750ad2158c20a841b032613e42c28567151a2a741d487cf14d62a8e2c2858313551f3e03585850ace158c54980db09e61f3a54ec3c516192a4e03589a8951b16142e7849116192a1e2c28587150e2b5c2c185870a022b9a543c58712652a162e783c5092129fe0e38fd2929316544a44a79982a1782363c59503be40cc26d86c70cf929b62c38e44888f0bf422389ea896b072c25a42b3842a0aca535cce709d9299e0e384b494c314ec2634a5f94ae34f46924a5794ae07dc0f98de894af378c0fe8dfe94ab0184074824d12b91c7616e82510e39290e019802b004a007415d904c84ef26640fe8276946716fc2ed48338206060c41947b5809a1ed2515c05717a9289e33882f700fd28961ed8bbf081201744eb4a21977e01742044a198a72133250bc5d702ed28461d18f5e9417037c03b4629830a03bc31449fd84d208723b5c76b15d5274e4e98ded1c2e07c470649d393a607fc0fa8dfa93a737940fc8dde93a3135426b8dac8e3f35846ac8d630746068c177871e939b119c35449ab939a26ac4ac49cd939a252c27d8950939b13fc2808b1e936f014481f49ab964e13f459749a999b2036a4ccc03d133119e601e80748337066c3278678934b342c0ac814d1b71268e01c809a933f1154467499b8a0221da241c183029a120a30cc1b509ca07a213bc61904ed13862708580933307f403949938c1a1b14215498985ea0e6c19d4983807201d24bfc0c301ae0f22293c3a70a4d25ee0d181e292eb01440ec81d30a76131247ac0ef11e925ce0da82671da9251e3d781ed022628ca0edc04f0265002e005833b001a004c0ed406380c6019414f48a1853e205403188a0928709ac0f6448988d21224227455b856e113417b9048896b3c7c2ad84b48bc7178c3794819827e106a17fc57b0892113417f8188902b0a7c0c78f268da31b4440c842110291b462138425131d118e231816d1d8a1b4249bc3e708351fee73284148fc3178c2d647d792a61f2629789268f7b2abc5918533156d079e03081e68f5f06dc0f547a980760414073816d0f6601d23d3c3a113891e961ca89c48f43025413380da8f130e6c17a83328f0304140c0816c8eab11ec0c38c128c5b00ec3164753830a120a3a7c0e900ed1b5e073835483c3078426d40d381a61e5c2b982c905861d3c21f87888b470e8c0d1871e8907039c0ca84059e5601d2069c405090616643e487fb0b6e034c06787a51392301c5df87af08ea045c22c8bd9063e1f5c2998e68890710142cd85710f92034c06784830fc21e842db89c9180e1ea423a845917b20c7c3e685332039120e20287a301a6033c4e48c07177e11d408b8bd906060c7c24187a719a63f62241cfd70fa110162cd85730f92250c4a384050fc20b3c3c082b7055d101639e8c0708ba0b6c2c4806b00d2058c08b875508ae108436b85a3126e120c38583b50d76101418183470ea51d563de875509fe3ef24aac457084239ea4a3c7c9128601ac0348023002e051421381330e4d250e2cc87ee926f01b403580691b6e34c46e780e7030606543268f290c7201d40018f26920f0514153489f8a763c2c265485b863e2f6242ac395192121361298c1e9083051c78b43fd8a5a0ff241bc53d1f0520d62968e4c903b038c604481381c22f8a253c53b094d1ce62db87388e7716dc39d472582961c92004c06300111c7e26b871f1d010ece01f8074827b0534648863b027a004400183b28fd70a0413f80da8fd311542fd47c380ba0cb2109c21305611f06599852f15751efe0508f888f77014c042438d8126025c1c641158ae215cc08a47b98576413a3dac0f3015d1296252831909891d963b28a2108b628aa3d9cec50c111dd627585808ee70afc0be476d97a6115c22d8a5a894f129c0e784c68c03180452a476b95be150c57147698aea13123b3c12702e91d962298455143d1d8e233848c8e7716f42dc8a108e7316ec2de89fc8e6f025473a47338ba605f2397c0970e5d0ba6174844a8e5f0bdc01a472d93aa10844e8436986d2129417b84ca8e4f1b6c6c78d871a091bae49681df15991b6e3608d0f02a636ca360c1470292345a106c521041919c6505807e8c0b3a8c60346018586285a1f5c3eb089206242264549859215222ffc03b00e90f7e1ef8d1f1d3a377a2f0c1c30409149602c872687bf14941ef45598b1638ba2a4c2cf139914fe2978a228a4b07f40f88d2a8a470f8401a812308151186542846114cd126e054838a88c3108453844419c260b746ec43df9bf63a7469c435580ce32d2087c05d02650436086810f0b010c3e4aa84570c010a3e0508178851b1cbc76d416ba00a)) (q (ReplayFast.packedGroup 6 0x16cc6e28dc31ae20e7406f8257197116ce3a587788ae702546fc87791b8d155e0fd8203040237722a9cefb0f110e2e26a8d4a858b1d2c634874b058a1e7404a82c30f0e0ac415d874c858b0e2c16285530fbe032c0668557005607a42b988e28aa7033406585531f4d15ce26a878a858b15cc39f85b3058a1fe22d9c4f90f0a025415888d90bb2174c2d9473f8e961e6a2d9c0190056074c5e745738e961e743af858509f20b6c2b982c30f0d15ce01080c9019a030406589a9194a025415a88d9054a15fc2b989b713a515c606080210192033406589a90aa613c21c5c75707161fca227cd57096235821c5cca5019a032c06480210182024c27c89a90ae223ec1c58597089e1f8c0ba87450e8613f439f438b89f223ec04b80930fc224c41c585ac8ae3033406480970b321f84174444f812e15c42278597012613e42d98e5d07171e0c2e8838b071a0cfc63247838a9a1f7c3d680970ff21f2c3f38e250f8d1d5e47c87570f1613543f287d90f0623c416487948f17032c066855512691de6156878b0ef124d6065802b03d2025c6978095132634d426887d88f0730f4065802b03d2033404a8557126a264c26a87e5059e1e0a4c9cd270a4234d249ac0cb005607a404b8d0d053234ba498c0cd01963a7a47cc8f90fe524b677d833a91fb3dfc31448fb819a03242f1847491f313e42cb80cd0196337c74f48f1812a1f5246cc09505720ac23eac2b705611d5e3ab84cf019600ac76a8d2d0032236404a8d3703ea1f547888ef28fab025469b81a71a22024c67c82250e1d1d5e3ab87d509fa1d72471cd4b09a634b23abc7570196006401581e91a5a07d446cc1d91a41235629c8ba291833bb414a48718a721312419c52d15551ff62808a668f630ae4824476b953223ec57747538a760cac7be4737848e03d405646038b9e124223fc30510690dae27d885e82d303ac0748c8a82c7163c78f411d822e285c08e411f91fa40644d0411d8ffa045c08f816302d211fc1b5811d0ed6180c46081c710e1180e2c18477084223040e38878823b045c0b181410e6e160c0b482a5023a01ac09c81450c061084655868b0ea6164c47847538b0621e416d85850ace158c2eb85cf0ad20a7c0ee81df05ce1d4c3d888e28c07045c0b181691066180c3b588709067160c3b588d88c07045c0b181410b0605a415282db0e6e04740358139028a16142b385630bae173c2b4858f0c060a7c0ee81df05ce1dac3a988d50f6307547e08a930fd51dae2e785d70b060a9417381410e6e01ac2c285670922123407e846d13ee1fac44582651f821ec449888688ea72d2c3a98bf88dd701d4795819e8d2707dc508447f8ffa045c08f816302d20dac34986eb08fe160c2c389350b0a2b640e381410e6e0a9403585690ac610542c18587126a159c2b585d70b9e0b9c41989f11cea25cc7e0876b15be077c63348338b0a0ec413287eb13ee075461b848117f111fe3fe8117023e058c39b858302d20a941b586930dd601ac09c85850ace158c2eb85cf0b0e15a42c785a10e161c2433f8689053e0774173829102821054419847f11f21fac1d483b11e463f04531850f069923e641985850b0e24b447c447f8b9e175c17381dd0ace158c2c3847f131e13dc1d887eb1329263e2c285830a1d20ce2c285871cf911fe59d847f18311ec62c285830fd607542878c3e8dd701ac09c85850ace158c2eb85cf0b06161c2b487b115a22b2c0a08415054a163c301829f03ba1bac7e082e707621fac25a898e90130b9c152469388ee16142c186930a2a047c3fe814506d630645b9803b01ce264c03a46938ffa045c08f81630e6e160c0b482a50b9e123424883a9032611dc0a2836b150a29ac21586c50c1a1a4c60c8b730076039c03a46938b0a159c2eb85cf0b06143c173888b0c6f09947e0411f8ffa0dac2b1856915d61ff408f83fb0ac615a431b83411d9a326a08fc7fd0ac615a45638833023e20243fe836b09022b8c0af8cad19460d0c31bc5850b06145208fc7fd028a0dac5668ae5187e30a40af8bc10206210431b863d1d5a1a4c5798e671706010408f4af3868610ac2408c3695cb1ff41b585630ad22b94575cecd19592b96575865f15c92bae2c2805103b206bc0ea85d70baa399c335824495cb1ff40a2834115c6057c64d8ca3193a12041ca842b138a3afc3614ae38ac615a420d4acd8ac615a4563cecd180920ce1b585cf08ee124456388331832197c5fc483381f61ff40a28acd053a399c0418c29170600dc0af80e110662f02563c5cf092211dc3fe836b0b0a160c0238ac7159a399c28a8145195a2e7c0af80e110662f5a566c7fd028a0dac1a1842b195a1b0c0af863510822f5a563c5850b0630641a18514925b071c4c847fd8b061ff40aa82a7180920262c285871596071c49647fd8ffa160c43247fd958e0dac56687fd14fe2022566c117142d2b1e08b85850bae161c0bb8e60958b182c3c444b58a6a12d253bc5cf14ee036a55bc1a3049e078a328c6930ca12ad61c1833091bf0e145b348c18b0a160c46088de955f16142c188de955312546384a9d81d60eca546c5cf150f11bc24649f18b06161c57582cf13e129de2368e6294d71f3c2e7848d092211bc71848598842109442c48d391ae108446348c18b0a161c460842111a5247e2b18569082a0ea41a647378ad6) (ReplayFast.packedGroup 6 0x358c30c8d5501da03ec048839b1abe2b7c6a881830d011e3e11088f68cd70324125825311f2357231ec1f503f2355c3358d5c837303bc6aa40c98192358a067c03f1ac103260648d67072a354c046817f037235640328d5501de096c7808efb01ae035419c8beb099e15546b740c9837235640618ad119ee35543c78d6d019e357406481f51abe355c14e83931ad223546a886a50c762a4a064cd551ad2032431e897f1aa22a4e0a78ad892ff033c6ae8ad119ee357c4bf878f1ada06e46ac83931aae096c0d18a6703c525fe33080c99efe032446ac78f1ada2b4467b81b91ab20cfc6b18d6109aa3cf2067c78f1ada35540dc8d5902fe07e412780ed1ac61354549800a81932b4467b80c30106007c00d829d0f1e35b4394844f019e03244bf88d512951e3e5688cf71aaa06e46ac8b7b16f210f46ae824f01da1e3a21ec34301ae030c06a828713ce0f3421e897e8f1f2b4467b834301861e3c566c145010d1e3e5668d6b150a10743c74acd959a064c6a8478f95a233dc1a181b91ab201940bf895d0c761e3c56c8d508f1f030c3c74adf82be021a56ccbf502fe3c9a568c1b91ab205fc06a825b159a35440c98d531ad6355404680e714be2b646ae8ae515a2192456f4ad183723564032817f15a12b9616d89e695b3297c5668d511aaa039c0c98d6b02fe0b7456c8adf833a11ec6b44ad9959a35446aa80e71aa602340c98d6b0372356412d806502fe1924568ca850d292b360dc8ac78532356255ac22b149d2aae1be83c89533297c03c4a93837235641d08d6b032623ce14c8d50888f356c6ab8d5d047e088447941b9818603540dc8d511526111c76a801d0f0f1e1c7634a93818603540a28a5f1d2e33da0dcc0c301aa3b5400e81b9028a3b1c52f8cf683733e7c6b180d51daa00740618447010625cc6ad808f037207b40bf8d6f074609642a78d550686359c0778680888f111c6aa4a858742358a533c4d51ac51b4e36986a494bf35a40ac8d5489d70e8c6b14447888e35b467b80e702fe03540308f4f12e607b46ab8d5b09ca358c6b783a311c63ca433c444799ee03545338a8514be35bc67b80e702fe035c06a806116f62de47a98d57007a250c76a897300e6133c2758d5b1e5206dc6b188e316b60e846b284471ad52a1606a8d5d14d733dc16e825101ce3d3c6ab8277043e08846ad81b5042d297e67b80e714be354a533c2010df5298e115828694bf297c0bf8cf7011a358c26883a30be63a6410081ad1aad297e06a82591ab606d476a413d849a04f46ae4a1792e6356a4f8c7e7040226de7a98d5693430e543598efb1389140e6b082ef0a05264e3308f7f1e7925ee0f9897a926b08fc11081fd11ed09e6126822104f124c607e88ff1acd04f607e8d6711fe358c6aa80f919ee03f46b380dd027923fe1ca8d6291fb05140a681431aa123ee00c8097018200846b28d6d01060d0c6b388d91ac523e603480f901b523c60c282510d29238e04782571e01236607785530d661d846b446198496093412782531ab6356430c8d6e911b0ec41d78d6b1aca02446aa8187197103c66ae81fd01e2094c32d82790442356a426cd5b1aae357411f822103fe23fa3fcc343010d1f9e0758076877703c41dd46d587460ce2281c4d1089e2fbc36a85028f973fec04146fb9e9e355a2a5c08f1de909f613e82cb81da355213ec25d0746135c3f287cb0df6152c33b800b059609f23f2c1f903e207dc6b68d5719ee1f7c32f8d668fbf135c1d187d981e235a43d6cd550ec21eb435947cb89ae0e8c77d8f310676004c740469381e2097434947c79ac2149e1be8526883b02346a9427b830e35520c4c25301e20e540338d55030a09ec5f782ed001a0bd420e888d1aca11f41b681891ad509ee3e387cb109a35540fc8d59030a03c4129827b043e0e540338efb1e02023c3518d5a8f970b746aa47c789a20e5433b87ad9df60ce23cec0e71aa91e6e6a981811aa91e2e3c58d6d03ea355c1c98d5e8f171e2c6b1479581f21e3e3c380868f172c4c6b080f9011e097403284d707460bbc6aa8d5f02be021c1a1833b11fa359a3c3c15f1abd066e24782dd030a066a271c2350a49137e27184de8f0b10942138aca8c03376468981511b6115262a486008f0705440ab81591b011df61778bee8ef30d743a2c745194d09d62c282748ec30e54799475f987604745d2475d80be0cc237ec0df0df91d5e02a81348ea301642c2858705ee2ad20d0c5850b0e00740d0474d81d60eec64a80748e8b04745d64743823a2ec239fc65b1862091a340cbf30012004419945d98bb237b470681f31a8117662ec81fb03ea347a2eccddf040234aa066c475019a036a2d9ca5f0bb2155c2d98a5f0bb2155c68e45d994be07fc10081f51a5116ce0fc8d1a865f0074019832e8ae30f6c7e7402189f215c4010875d09fe1f7a2b9c1bf0d010ba622d8b70858b0c7c5ee4283863e2832066c5bf019a032404b82e88113024c04a85d10ba6091a015c53d1c89008616287f300421d2c3a882c90ec1008601080c9019a030406589a90e960064015808911b20a0c0e985568113022427c88fb012e11341f188fa8113025c225874b0042032406680c1019626a40fd8573012e02540448dbf1bee10ec3be82c30f1d02263a580210192033406080cb135207ec2b98c3d16c6018404b80930112))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6b401a84a90a9d113e2a0800909e212f46b38729088a25cc22744e184a63c02227c0091ada12f46b38729089e355c6b183a31ac20bbc19d86a11e1e03ec01080c91ab621340d2888b04c60e9c6b28287043e083225ecd691ac606e41d187ac853b093c1ca84d507761acc77d8f3112c500266b180091aba186414e8d67037235542708d511ad200361ca8183029e12f40068680897b053c25e40099aaa23ec2a580091add152e14e8d671aaa03242748d6311b23592004cb131ac203e46aa88fb0aaa2b346b1829d1ace0e640dc8d5509c235440c188d905de00242a584168aab2c4c6b0829d1ace35546b1897f11b235ac3e58d648a9735941d6866a853b138407d8343159a0a72274c3af04ca23e2273cd55090235a2270cd5f019e03240af8142897b060c0044479872a1e7a223cd55072a0ec46b5847d077509ee6b18d59049e019c0dc83910fbe22346b741b59ade0ebc6b283b11ad60bd4048806703720e440da8d5b049a09ec75d4413818a308c6ab860f0cf6196c6ad85f91aa90ad601e863c8533094c1658f411ab21f9450842119ab60614471416f9ad235b414c80fb19ee08446ae816f1ab207dc1278d550596056403c860f0cf63b4a0b7c0c502dd0a666b48d6d1abe08446ae8299056a33dc6aa82cb02b201e4307867b08c90ad61a1808715be051414ec29d082d0a661d580c9053235640fb88f719ed0a6613584e51cb508466b683ab16f62de407e8265168a08441e482179abe03f44f382df0a7a0a1a108c4e51ab21e5467b84cf067a35a46b0803f1aaa168c12d86070cd23b244bd8d5682e303f44904115842205c4064811504ca27da0b8c09702e108460368ac6822b35546ae82991ab233dc08a814d14d505c66b2839b1ac504561358ac68227135c3f2800a819f033c08a89368203060c6aa40cf9ac6085c2708d6f04d6356427382691ab6069c23c801b018a09946ae84e903c613546b680651aa60ab41658111056a1e6c0468113020200bc5bd8b79088e033c0b886470c8a19bc4ae870f0742087c6b581d7082612f2067c01b042e03142708d6f04d635641328d5d1abe11e42a58cf700ca0b2c3cd8d53011a10bc10886091ee60e6c1ca8d651ace26841b180ce842310bc10b84e11ade09940888269056a354c6ad82ad003603146ae826b1ab213a422384e71abe069c23c81e309aa35b42a58cf701b200c40178f0f0d321c3c108821f03ae27ac25784c31aca358417a8353007e0c2a2a5c15f1d8d13a60fb878719ed139e10b84e11ade09ac6ac80651aa609a46ad82ad04ca3574165879b01b2023423c8101006219647988ec511fe3c02270c4e70cb2085c2708d5d04c635640328d5304c2356c0d3879b011a11e42758f731ac63a043c583a489cf354c10b84e11aba09846ad82ad04c635640d3879b01b211e408080311e1e3b1410881710a421dd2270cd630a963564165855519ee00bc088811309c2354c088811308f200bc27481ea89c32dec5bc82031ada07ac27384e08aab085c062801b0f0d152e2a587e51ac5152e275806505961e6c6a9808d08f23d3433d84df88ca35521d2c79d19ed0e7e52f81fb00f1085e6a98111020200bc1cf865d0c8a0e941d883af1ad635945a182ad042d0e9632e8645073e0e946a9874d1ab2044c0888029005e2dec5bc8555099e137c6b18d6d0da6085c0c58479020200c4156854b11ff05c41cd8775885e27ac6b246d3819207e40fd8d5d11f233da2aac555073d19761cf83a51aa6062c3a68d5900ca023423c895d11fe04441cf8d530316023423c874d1ab201941d2895d0052008c064839101b62a146b5865d005e359c4fb80fb1aba33dc0fb8555099e3bcc10b43a5804600a406480dd0372036c1d58d66873f354c3a68d59004600a40648d6f0eea03740dc80db1ace0ea41d38d631ad6359421d839e842f085c6ad439f873e1b4c1d247759ade354c0c5874d1ab20194046847909d63c0477d8beb1ac5085e10e8e8f042d13a65bc8b7b09d235bc1d184cf011a1e6c2f9447988f2092c3a6c02f1da913a6274877488f3096c6ac439788f20e5c3a649d180ca356c04786070f361a52334c6071d7e0cf46b18d6105de27446ad81a70cd209946b78a938746305a334c9d11ab6181c3348a4f043e27d63878d5293a3098455a49a183ee1d3a4bfcd6313421c1a3e5cd611ac60bbc1ca8067012e06e406483ad0f9635bc6aa897f00d203e44458cb31ab2356c26b8185125a238a4bfc3b5068d1f2e1d683b50192099447c83468f2b0d0c3e58d590f2a23ca3e5c0fd06861f2a490c2651e7523de0f881f91aae197c6b6478f85de0e8c267833b1efe184401f863d9aaa168e073815900e9083612c820c8a073d1c6ac429d81f60ea46b18d5500d203242d18d6d0042036c3c78d5d01da0a7413582691ab2356c0c282dd0c7a1354779865d0c9e27d40ce429d9aba35b407d8d631ade1ca414e8d5703fe140a3c7c069075203ec0648d6d0042036c6b1888b04ca35644e884f10c7a24822d1c0fb0752358c6aa80690192197c6ab878f1aba32cc5898d5b11f6358406d888b05de09946ac8d6f0b4623563c588f28f1f1ca432f80fb0752358c03480c91ac20bbc46a8d65012e036c6af86191aaa03b41378d5715be35440c18009074635bc13582691ab2356c11f81f10f1d0026004833291ab) (ReplayFast.packedGroup 6 0x35740058d5903ee001406e80cf0192075c0a1400b819e03240a18d63028a357400280dd018a002467b800b0c0e266437d400b828a357400280dd018a002467b8ebf1e9e03fc3c48d571aca07f44cc8413099e3cf43e340059ac6001405d800a800b03c46ac81891ace044c080824f001233dc0fb82cb0009044e26b816e80170644035800b0736069c6b2400b8312359c08080f11ab2093c0048cf703ee0b2c005811302df13540b78d6e834f06246b380c91dc206246b3810101e23564127800919ee07dc1658a111ade05bc13484d51ab63bcc3308ec91efe181c19b80071341064607888f31ab1062608080f11ab2093c0048cf703ee0b2c064869304f60e546b781891ab6025413480db00d635440c7873100c222720c4c0f11ab2023c1ca800919ee040412781f7059601843cd889c81e30404165800919ee0184078824b04d6099c6b78d5b011e06446b383991ac606240d38d6d1aae06b40da84cf17e21e6c77f8d60836b002467b8101059603c41338d5b034e3d046ab419181e2099c6ad826b1ade0404165800919ee06440d38d57036a080c6b6833d1ac635a46b0878f053106d61338d5b036a06e433984de8373023c165800919ee01844788d54836b09ac2758d6e834f00f40fe80770c1e19ec13c4191820206446b6800919ee080c49241919ac6002467b819101e2099c6ad810104de3d0449a8d56832303c41358d6f0746099c06c81010596002467b84cf03ca069c6b281b91ac200fc177819116ad069e6b78d5b0a42248c0c8c00919ee07f46ab8bf11ac21e3c6b440f180da04040048cf7019203c46b38ee11aca358c10880f11ace01b406481911ad60ea43d080db1ab600840b781a683230e6c04880f11ace01b408082cb001233dc0da816f1ade094c0c885f303ce133c01e8c231aad075e0a28078836b04040048cf70192008406d83ab1ade1344129879b0e2d03c60368101019203c46b6802101b6075c6b18189036a07a20ebcd6d1ac6133c0048cf7020206246b783b1075e35ac6b28eef1df61acc3838d5481e304040048cf71ac603c426784e51ade094c0fa81d7042307f437d41d78596002467b87e7006e001c01f803d0dfe35846ab86a7098606b433d8fa903ad07d63038ebf0da903c66b1810104de002467b80c91846355c01e81fd0fce183c33d80f103d206d472d4101820235720d3cd6f0a421d62080c29d03ea35b45bd8b791ac608bc080816f1ade069c10883c904fa085c1b683a304c2356c16f837f1aca14841ad8613067509f617a82ef1aca06e46b04211867a3584177800919ee0cf46b0803f1ad20e8c19d8f7f0c2218f20d3c2871ac607d46b6822f0202069c6b281b91ac20bbc0b78d6f07460a740048cf700c20cec77d82891aaa0984073821083730cf455541a79ac607d4080816f1ade0e8c14e82f506761a847878289050a098410f8d5b034e0832080c22f1ac60a740648d670372359413e8d5b012a32cc4458d5900d635440048cf70202096c16c427d9ac60a740048cf71ace06e46b2839104fa35621c8c22f019201b413189a8850f3d2c6ac427d84aa1e6c16c41b99ace08bc0648097111635646b181b91ade099413e80da83730e540048cf703720a7403080cf0192097414381f31aae35540c284a91ab627444718efb0676001c47e8074850f002467b81b9142108de4b98f53048d08be06c82870722002467b8061043e0e9411782371ab6355c04781a51aaa039c0c282571e9a19bc4fa43a581b20a2416fcb7b16f20b7c6af439f807a0dbe5628076853b0a746ac84cf1ac6135c2a68d6e853b133c7a341f583ea133c2818a6703eb07d40368d5904fb01ac47941f5801233dc0fa81fb040226dc6ac41f583ea35bc0048cf701920a746ac827d1966356c1d28ef31d92181c54c429d8042002467b80c91116358c7a98d570f3a002467b803d07222d4a13ec25d001233dc1c8827d000a358a13ec009074907d601080c904ca036c064802102e2359c0048cf7075e35946b18eef1efe18440dc81f51ab227c40048cf7007a26da0fac009073e33da004c29d099e0dbc00483b71ab900261b7829d099e358c0fa8d6f001235b40108069019209f46b383ab0e52036c6b0826b04d20bbc6ac8d5b03f22244779427d86de0a742678d6303ea35bc0048d6d004201a4064839504fa09ac06d83af088e359435982f512590dbe14e80f91aba03ec6b38d63072a133c3ec429d9ac600246b6802108ca35641b780c5018e03e407d86d31aba359c273829c86df358c0048d6d08ca356426a81f51ade00846aa8069019209f41b78d5c84fb35640fa8d6f001235b40108069019209f406d83ab04f6359a13ec0091ada07e46b184d503ea35bc6aa82691ab609f477943b79ac607d46b780091ada00846aa806901920dbe0b8826509d20a246b380db1aca0b6c0dc839507620bd46b5833b030e11f43528efb0c9e1acc0ce83b7028a0dbc25ec0531d8d11960fa89431add113e0288f7684fb3cc433b846483eb00246b681f509a2358a0fac0091ada12f46b38729089e356413e8d5703ea1c7a13ec4bd1ace358c1d187291ac20bbc19d86a71d4e113c6ac80fb04fa35742548d5b11aa3bca254c26114c5113e227865b1ab600246b68f471e82357411f8d5703fe0884480444f801235b42a0802100d2033c278844f00a2)) (q (ReplayFast.packedGroup 6 0x4a600b81288ce7005c33944ab802e12aa3dcc0171dc105c600b81708f6f005c53b47b1802e1ec23d9c017172d033600b80cc8f47005c826479d802e1faa2adc0170ab51cbe00b872e8a47005c2914329802e0ca23cbc01720851dbe00b90488eb7005c67a473d802e27da06dc01701b51cb600b8e30806b005c01a43e1802e0f8220ec41d014d1b6e229845b14b112862508bc88b1b14f47e5413d838e12547fc8fa481a71cb44ed406d8a7a02a4123406b85763fcc22640698b6e2a0a012c5bb1c7d008e07e888a802f1d6c3d186db00da163400b8797027a3d8c0118d850266034c01285e500d601a41148bdf0f6e1f3408d81c719fe360c0a88d9c8db7077c036c58d002e1e5c09e8f6300463614099806b00d201b468486da8b1b04f43cb8f630e7900963cb813d0bca0092254c1170ce904f609e875a85d7179c15f82ea83a7046c667413d827a1e8a0cfc52f193d06660f88b4e827b04f40694025802e00940e98797057a3a4400b802516a23b0a0b3cd9f1a0607cc6c940b5833e02d40cc413d827a0a9c72f811702ce1fbc669858f0b4213e4280879d0fa1059e0b3870b0fde16343ed84a90fe9059e09e82a70cfe1e5c2f38e5f002e008c09a82bf022e3a4414a9033038e1dbc3e887cf1d8104f60b3813d0e7901b60368d091b511eb61ca83328f5310bc0b647a18a7629b2254c06b180e3b9422e84a882eb05dc5f081748f3f16ec3f4479d80d233b23cdc2c10a763f1209ec06b00d204f20b3c06b00d2059a3cbc79705921fd23cac1fd1a6112a60368f091f8213e4254478f80ba169a13dc1bf04f51e2e285831f0b5a17445ee44078b0a17047298f96821b161c086840709bd1c8e391829e8f0f32b425fca8105570aac53a401380a206b425f80128eeb26f41398a528ec309cc4dd474d85de1d8225fcf410e9a12fa3b0c06707463bf23a6c74d1e810c361fd804906191d36028874c8eb3108449944bf897e06b402881d9094625d23a6c1ad1d951cc6473854f8a5e22e225fc341097d1006522840114a112fe13681ad1e8201440ec84bf0a9d1c9602b81d880e71e043d980728e3f142c2d846598cb222e2335c0951ea90f3606180d70799198633586611129004e00980828e2f06d4403470f87323e52383ce6f048501ce01d80e702a601ca37fc5d109210ede1db8b388df7116c1828fe103c91b4e1418a1a8d830b244ee458d8b1a13fc2d046a78a0e3b9a34ccae10a5e2a3a349c49d12911a060df81128cef053c67d4673894e2a52334c6690c9919ae33087ec8cd318e4121466185860b3c452465d81f61fe232cc45911ad191e5748457163918f64ef842113c117f658d842315cd038e07185fc85733e4451e421985820ae444982bd04320b04316c2c911dd186659a852d1651184e52286058a5a2932300ca250835096e2c7867484af096c12b8df482530484094803489b7060426d43a58b220e9213ec18104f9095601f8254801b03bc00645f981de1d822b8c5870ae117ce2808a7e8aaf155c52b4555811e29522a5c2bf0f7d029e25780a686b30e6c1ac43b381fa0eca290c0fd139d147e0498b848a07037c4c143af8072282a016c3af0d1d0066016801889e30f6c51044eb81ee237a081c1030e490ca604b832889d317340bc44e78ba61d8a270c0e916bd052e0a586c0803300643dc44df80b63a2226dc0e1032d135611189a284d309a45be44b78a720f0c18e8388896712bc287441f8272107a254c5410519126e094846586421032227c4a319de225c27644478622102220ec53d1715104e24a89488773142434843b7965e150c59943b387560f321d2c49d0a86136a1c8c46715fa149c245437f8836042c24c435b892a079219cc3e30f5d0b7e2c78f1a85b3071c72542cb872a0ee215ac1cb19550a762138b9c8533060c0cb428982aa23d2143c155111109f60a987a884f70c7450c41b9875a06e213cc22b089d099e16182cf143909860fe851e84ab1d5479585a2849f055447a8eaf111108be082862c842f05e402a817682f7016c02b817a8423015405641f588422dfa042c051010907a6296897683cb0c1425941e3858205da0ebccc5096d06e617b89ea836b046c46341a787860e3a0c8c83d107e108442241898bce316a0b7c53d079104f64d28600822b0c6c20741138a76132a080c53d014502ae07b80aa81e314f424d40d381a61812067c3832061032607684e081630afc173400b87022f5400f8fda80130e040584005819235640058d510012001409e8a168193096c004c0c91ac6002c6a88009072a0e8c1d08d671ade04546b540c98016354400280dd001233dc0308d55029a060c20e86950c0e03240018bf28193001406e800900ea33da009c0c51da9002e0048cf71aaa002c0ac8d688017002c0678d588017358c0098ebf000a002c07e8d6701ba002467b839517d61e2419c8d6f1aca133c1698d5b04aa0322067c0131d7e0014005800919ee3d1c2678d6312623af2009cd69001233dc00580131ab2181c15a89b68027181c002800b1aaa03f46b380dd001233dc00981fb03e635b46ab8d6902b20ecc6b088811ab609546b1839501931e6c1aa4013800a355406e800919ee35a40ac80788017358c6ae800b1ab2093c0048cf703ee03243038ebf1d92033c08981e300260cda067c00901fe0012064c00919ee) (ReplayFast.packedGroup 6 0x3a1c00b84f90bce15cc24883b50f8e229c27f889d08b639a45a48701094b045c1fd837b8d5e1dcc04c837a892722344ad436b95d20b3c4f7431b8f9a0c6c249840d177e12941b58117084e3e1218dc4f9002e124c3e6831b0b3a0a5c5df840d022e216473b8e6908aa0a4c33e8e2d0ec613ec3f782c910e62c1a3f7c4670fd70b2458347638bce3be43b1845d160e2bfc8018afa8f9b005c141849389261e1446a87cc8e3711142dc858f1e720ba617487da8a032be4280893c8927005c38d84f90aba1f1c59f8492851708d4145471b914e235438d44ff924e13fc55847e992a613fc59647db924e1404556431b9e720f0c18d436b86d621723e6c80f0a0221723c2cad70a0224ca37fc2c313dd196622387590842140456b4447888e2c32222cb210a02254a1bcc5010a5a254a18dc31b06890b162ce8379088a005c32c831509f20b14200899b10a50b1637f82c48e37217c27f880e8cb31c6c00b87851612132400b878509f2216432c887704361f2e2e388850d0e40ca3a9c9330d32171c3438291206606fc53089948cb32c2410d89388ae7179c66b44458f0a11141418016888b111438d44f18d32108458a852f15491116278878509f2086c22244f1802e1b6c4e4865886f31e1400b875306f111164738885118e235c298842108890de63c2801706f215cc42d84f08f7f1144459457386f2132646c88c686f31e141bc87bf1272216400b831f09f22f1426481170ae51f1e2ae80d304d63d0a1bcc7bf0f8e0ed449c88590e021abc5a48e69118e22e447383fb06f20d3c1a98afd119d1f1e42c893911a62d223e1c5b7107d1efe27c878504361c6a3c2c99b11b91d4e584871b90ae21da36dc8c708ae235a329cafd08ce149c7db84c4888f14044a2421b894e128c10d80d28253102c223812881ff01f407f45718b7a16e4485456fa01e2a2c22a8ac28a470f4464c44fb8fde13ec280891889571e143fa44a58e361faa244ce87081b166c1f9c3db06fe2efa168c59b05a10c9632989910a622b52133c86d10dd034e2cd8cee802f005c2b7408587e63e1200dc45716e1005e13380d30b3a008427c80170f9614ec253801b094a148a00bc267080e167419282a509f2128c53080d3094e00843a983e10a76131425287e9010a02fc2cd8017177d0c9606984f904ce101c253802109461d4c1f0853b094a298419284890f8e00840698267080e14ec27c84a709462984252875307c2122420685c10ae112262c3859d0fd239541538085017d1036133840709f2128c53081bf01a60c9403482910d0e171c20684f904ce101c2518a61037e0a44343871501a6129c29d84a50db600841f244078b3a1f2a133c4890b3a1f2c0698021080e099a244c48909f2034c2ce87cb064a12ac069848901463a1c27487db177e045c14986870e2a1b6e16786da8edb163c80a8cce891313e4069859d0f960c943df87cd07ba1db42f38a0d091220c422647bf81a601a447183d68edb034c47184f90b3a1f2c19287c700d20f5a278c99f1171101e251859b07b613c45068319080d13a67908f848957179c27887bf09210c96251832488c3161c25543e582522efa155c8cd08aa22d2069ca6509d20aac06984f9057a128c29d84c514c206fc4568cb11f72179c24883e508c21f0c0bb40d381a629921f2c59b07ca113c20a46db93aa392441140d381a613a650d82c9150511165a485b911cd034e22288e30556128c27c88ad01a63f7c3b640d380d21a1c2e380d30bce124477c846108ce1b6a230c5850a7221c41c284e9112d034e2ce846101460b3c06948e394fa14c44bc476d9dce14ac29c88e30eda1f3c36d48e3857e01a449448dfa0720a4a222c445094306fc6584445855613e42228ee70a7214ac42c88df09f23b9c29c852b088a0c0c42c858f0942116c55e8ccf059e045c76b89e891bf0c0c25088d988b622e246ac58f03a50fce1f986bc915716f42dc89649153116c22a898c914f24cc27f8adc914b247427f8a4a913b227427f87d6913b2cb42978ab0864b0c9443848978bce390a44ac53b1ca921662db85b91669205e42c8817159d224e22d8a9a91232bf4244836490db116c436488d89fe2cc2264c4c90af61022445c88b0eb31d644a2488b89fe2c3c2108adc910314ec339485789fe238241fc5b912ad007e018801f1d2614ec41f484d909a13fc56e8457161d098e1318a4e909b251422b8932908b38a448147f9965a14c44d9456f924a13fc53d440d966a14bc55e401b80360cac3fc84f9094a161401084c50af615d42b7840c907f008427c875b0f66131241dc31f204502b606280ac900f26042108f988ff3008427c84cd098e0cac3d947f590ae108442547ef948213fc48b47eb8fd625023f6c873075a31d23f5c4ff16151fa6094840a89bf09043928244881b137c20647e78e5a12423f2c45908ae2a2a3efc5b70b722c923e5c4bf0f951f363e688a88f971b04385867f0f9629d22b8c7970ae11f6e53884271075074e21281d28fb327641678a828fa30b0405481788f9f119c77c46c18b1e1682133c6c104ce26fa360c2c30d8112ae1ed84aa8f9b115445347cb9db224923e3c8ab08b2229a3dfcbd518bd1d9e1498175822e2fa2036c2c100d904363b38127081e124402c838502e9005e00b810c8cd7005c3354407802e101a26fc01709bd))) (q (q (ReplayFast.packedGroup 6 0xb1405b8e870b1e005c2dc85a109f61c2c210853f0a0d0b16162832b0b72163c00b84e9115e118c5bf83f70a6221fa195c0b71d0e0b1405183fd0b72005c19584850a620b0c4af432b8b7214bc1fb82df08b20b0c4f642c5858a163c27488af06550b1600b80b71d0e0f6428c83f702c606fc29d85b90b1e167427f830f06d22dfc16288511535146600b85b90d32121618782de881712741e88ff887b302dc74383fd1c561c2c33f801707b21214149811705863b5c205448587ee16e42c781f503722a7a1fbc5b907ed0f662dc901305be06e41ec43fd87fa22642dc858f002e12121fec0b71d0e16e42c780170b3e1c2c27d83fd0a0f1adc0fa845b144513fe29d82190b0a16fc28c44fb8b7228b450f852f08b23c6a242c3fd16fd074e2dc852d03a63032231c0171f323c6a205c52d0a5e278a1fbc52f08b60b7a195c5b90a9e2dc2192ce6716260922162c51b054a386a0e9c3f71e3507061628f1a834f40cc43541918b1e16e41fe8f1a820f163c8198558816f02dc43081d3084a02dc15c8ae081a3163c2dc8f1a816f041c15c80b70b1e16e40e9801701a21684385867f109e064429882df07f20a4a0c8c2c91041034608382b903a6034405b88110a6220a42c785b9002e0c9c41584531e35041e0e982b9034e064408341a783a6109415c8a65002e041c0e980b7057210942c7842705860bcc0e083250a6216e478d8327065614e418e83c3034e1ddc1a3432b859205aa192c2c9132d07060e9858f016e0ae42128427020e005c161832505e616e478d81c10656074c2128485014e0b2456d432b802e12d427f42f3814627b20e0c6d1132225840538327115225f2083c1d3084a0ae405b858f002e25ac2d0870b0cfe141a068c829084220b205bc0d103a6005c08382b90b1e1684385867f02c60a4c0df80631cc214ec3ff88010d4e0fbc7d7880480c7163c2d0870b0cfe0a4c0b187090d12018c05b410781a2074c15c81070323109416488c8820f109444d40d1802e074c06884fb0656163c2d0870b0cfe0a4c3b381910e1a16e4193810707f2118c16f4107907a1a643cf8846816f011c2d0870b0dea16e424b8b77181a0704381810705e602dc44441918b1e1684385867f0b7216741498767032214bc16f83f908b22122195c58f002e1684385867f0dc21c3416082930ece045c815840b081e2f1c181883510ba0cac161856f104a209c2e2c52f0f3d15be1f0857f056513ee0e980d1057213ec2dc8327084a163c00b85a10e1619fc3b386990ac30b240b582de89f7109c21282c915a5121621286fe8573005c2c78297890a1682068c82f03a6109414b80d113860b3c51840d18da6163c00b80d114890a5e0e98425145e0a5c0e984270da60b042c780170ac2163c51d82b91f250a5e0e984251226074c21382c10b1e005c4888915052e0a0c27d4561880e0a5c27dc3fd0b42034450684fb1491157610a831a85d3157481982e88abb0b0c48541d383a620bc164886683a7074c27480170b1e167c385867f1f8e0ffa0e9c4e903a5156648a81f51225141e81989128437141c10d41d38b1e074c517454792e609022a2c2471f920922280ce791ca205f2091c12b02461eca27fc3270add0f663f28aca8373163c2cf870b0dc23bac41a86f50a5a1c24344867f0b722dc47f481b907b113ee3c9870b0dea1224188832114821e5c2a344d588aa22f20e9c1d3105d12862a68e1e886b14c44b843fd8a5e28a20dcc52d1c561c242dc858f03722dc21ecc04b16ee125c2dc858f0526070435e806305e6041c2fb85f50cde0f6421a83fd16de0b0c12c8f6088c714bc421444f88b20b7a223c49d1ff1078624e854503c1111646e82b5110911063df88b0851f0af4147440181be13521a2c0ef06890fc6283855c81a7141c06941ef8b9a172c12481ef048d07d622b81f487d7094c38743ad831a118a130c03d04c107a62dc81e8845f055c117437981da23c20cdc0ed033509de074827686cb0eb44e64345872a271a18dd0470f450ba61618964858b1dac41a8a9715d909ee63a87ed06c9077602e83308373125c60683f10ac103c600b82de803f062474382a6803727cc1618a30802f007c162858f01e20c6c00b84f90b3a111c4d584450b72006c2e28f3915720de445f82c101522b5c32c8e2b0e122e4c34483cf19863f0c09c845d0c320a7c2ac81dd1469006e2c78e87088e196400d8784803f0ba400b81b91612128c16280f1004213e413d8bcd0e76028c253853b0ce6298400f83ea85d3005c0dc8b0906360b1441d80f109f214ac27884a11dcd09ee078801706360b1441d81b916120c3c2e386b70d0e1c2c71580f1002e0c6c162883b03722c2418784a309f21d64819821b0ea610844d341b9802e0c6c162883b01e21fa42dc858f002e13e444581b9196209ec44e41b9909a222c5b840f18b3a0ba4227831b058a2164743858f002e13e4152844508021e1427f83c3068a122c23381b901e22ae4142844109f6114c28044ff8b3a113c18d82c51d0e1e141748401088a21642c78f390fb61c6c22d84fb9cd20fbc8058852894b17442e9824085d3113c18d82c510b23a1c2c780170bce15cc2488f390fb61e141da845b05d21c042528e688927114c449444f89f2113c27d8492889f1f1c2cd844f0915124e45282c9092513ee18d82c510b2) (ReplayFast.packedGroup 6 0x3ecc22d8ad684f7116c13d42b98be6249a14bc58b10ee3e4c473427b8a661ada12ec58b004a0a5c46e8f3904b9099e79c8f1a84bb1ff41338fb2834f117420f4125823e0a4207fc3c501fd048e1608328822704942d340c580aa0312068cc4f17b20bdc13d406388b23eca012c02500c603442c78017179a069a068c12301a2002c03181130e76005c2c78025034f02243eb8f1a82270b0415c82ff02261e3c0d3832d05f2156a091c0d100c6009400b858f1272028c2b88f1b0113251422c892680c703442c280630a76002c72a854b1df20c542ba83a90226298419e83c880c70f64012858f002e1684385867f0526045c5df858f0b421c3427f853705d23eca012c0d1002e009424c851900c6097429d836900fe005c12e87a10112048c18f858f0b421c3429f84271d0e20e212ec58f04ba12a45e2425d8b1e09744bc40638932034400b80630991048e0898123113d14fe58a8af10b8a2a9228cc0250b1e005c2548bc68993163c2cf870d0a7e028c4558939134e31f44c3449981a2002c189802581a2018c012416b8a5e2cd2012c499004a132428c40258932002c00b8025206619f434386c90e2a3be47a8845d02d5009677c845d127226d44c38995133a0ba41a980248933005c1ec854f2066126429f454f87b2132449c858f002e22ac0fac99503ea269a1ecc3d901a105ae55e8ae902d62cd42918b0689930344051800b0b82161444b80a3057e314c10b8bd50629126634387151ea21262189c59d003d0ae617f811306460c4c3d840d18e620ae426488e7002e034229fc58f1d1640ca12ecf1d2065039612e80e48a6f24ac3cf893e843b070c0b140c589760844062821c8a3b179c4484443934e115c4ca435986b22562065c44312a5025604a80930182032c63943598ec2294200ac2f5002a0d62058cf4701610a2e02b828a8a3324e428e85188a372ac42998b1e8a331cec078451391a2115445d450784fe1f9a27fc9030a6e249a27dcb330a5a2c9a012c3d1004911fe23f8aba89d31254274440986821022278ca0108ae27ba274c3051f7e0792273c33d0921134e5748f9b15c112ee39b82408943210c299885c893f12ec5f383051561126657484211639124e2fe8864890b2b5c6448af888ff0c1457343fd8b7e172c03f8a2707f9118e0c085dc889f126401887fa888f077c402444599fe07c468044438a5a252a1fbc3f714f90e2e1c58d2d09a234d2205c74105cd100e2018d3b1a4607dc6f344039bfa1e546f0438b89a60e2a1ffc0e11d690ff61c786a887f300ec01c8004833b039c0ce43f79f462a0a1f7c3b709410dae1ed8bbf0b320dfa194c5bf19950ba6249844283a7116422a88ca834f0f7413d82f70899041e22a88b28017002c00b8163020e070c0d38874820f002c0838883034f002c083858f002e069c4b7858f002e1684385867f03a5069e2d0870b0cfe069c17441d3a066246a0d3c0170b1e127c33a4191812a024c63641078016018c47340b78abe100a031c58f002e1684385867f003731040f1400b820e18b405b80630036409c0e9858f020e005c2d0870b0cfe0644273800b207906461ff858f002e16e43f584531e360b2481740b780c6006c81381d3020e028c05b85310586259a00dc1d30036163c00b85a1088a1c2a05bc58f002e16e437f81f50586280200dc1910b72041c0e98ab9002e018c16f81a708a602dc743801b0fde122c1e187d8832316e40e98ab9002e018c16f81a708a602dc0c880a715f1069e05b81d300c63a1c56b80a706d5006e2dc8ab9002e163c05181a701460b2400d41d3820e0ca4316417582ea32220dcc0950126091a0d3c1f5034e0b0c4ff41a78b1e005c0e981b8820f005c1f781070b1e1684385867f034e21f2083c3ef016e041c7438017145e163c21a85b91e360c9c2298a36820f02dc74383ef002e10d42dc858f0b421c2c33f83f703ea041c4b643f78b1e1684385867f086a16e4083896a87df228c194c063002e0bce2c781750ce906461f1844d065210fa005cafd08ce002c2454063832216e400b893900c60b7c15c84c880c7064449c80630b72163c05b80171d0e0fbc1798f1b07ee114c1938a9a87df018c05b8e87032224e42dc858f002e0f643b28f1a87b3163c00b84e715fa119c245800b095205f2195c49d0a8625220c8c0170b72064415c84c90a9e0b7a0c8c191002e018c05b8e8705e60fdc1648abc85e7005c2dc8699064e15820c8c32b0a760ae403180170b3a0bcc0c8876508ce0f8c2458fc30a26194a179c06306560ae42c780170436168438582f30cfe2bf4233848b1f6e149c340829086570ae400b858f0b421c2c3708a2f148a11fc51442f38e1228bc2dc8a370816292a162c1170b1e005c33a40638b72005c162806305e60ae440388af05bd0bce03182c5016e005c0518e8706560f6417983f707dd0bce16182f287b30f641f7c2c30c79018e03182c50b72005c15c88af09e20b7a031c0b71d0e0b142dc858f028a005c2d0870b0e1219fc03183f907fa0fdc52d821b05262a841f7844687fb163c00b85a10e1a1674544852f0f3e13fc56043f9802e02dc0a282c51d0e018c2c785a10e1616e42ce842109fe147434c86b687b316e4297844e80c7163c2d0870b0cfe16e41ec8fe305be018c14983f915950f662dc842120260b7c03187e48657)) (q (ReplayFast.packedGroup 6 0x39469580dd1b6a051c3908da081bb039469580011c1205541ae8da0819f04246da409b8f4a380a000c09b1c0e03f400040b39c06215432780cf11e9022e1218dc0800337340598d2b01f20b8c70480b31a5603e46fd82dd04a206140008d790136381c0618481011605140aa814f1b421dec6da408b81160ffc3c8878d01fe1cd2059c185000235e4045809b1c0e037403080391c1205042d18607058e1a52000c09b1c0e037407980f51a5637ec6e682dd030a38240a0800101650506240815917f6168a07ec3951c0502ce0308379016503ee32784db1b81038e77d86d48137037407b80fb1af234ac01c814100ea182430a80e31c1e03ec69580f71af200e407e8dfb01ba026c19a8401043e377c1348df4828303ec6958dcd01cb056470440e381fa37ec12980fb1a56018407b8d790072022c6e680dd1c060e8c70485a30c0e1a54067c1811b8102ce3588e9480cb2ee45db85da80871b6c021821f014613c416786468087110c18787d10db5005603380910029008e2ba853b0046131418e8068804717041b6853b043e008c7b78043039e08ac261823113fa0e3c219865f0c4a3bdc31185dd0c42177c32083a3008a062c07140438b82008c7b785cd0b7e15e42ba856d0aee0db429d821f080e0c7418b83250bba186c30e80650166177c313804306fa3dec37c86310c82063407240b38b7e033c03f40238aea20dc2e685bf0fa214ec01182470166145c0678b130c4d008e2e685750ada14ec261838d028209641228b41071e3d5c1d3865f0c82189401185dd0c3e187427b84d7055a21ea12cc7d11e261734173825907d60c0212cc5cd0fa23c4c29d821f04b20b9c261838905f60d4477b83eb06ce18821f5c5c11cce142c005854886cf177430f86310cae189430e82ad072a1f121a8c3510026190217dcf1306ce130c3ee83eb05f6004c31185dd0c3e195c31282ad142a14da1f5c5410c4232146468c03190227ec009806705de18a46238f7f15250c0623185ec85f73bdc3ee85750ada15dc1b6854109ee239c1808e670812142c66b84d307d60edc17d842119c10c061f5863084b33aa403f414181ae05040188670828314ec261838d0aea20dc3e885cd03a20964789830105ce0502180c5750aee3aa418041419e2617042488437083205042ee861f0c4218fc31885ed05ba10e20a0c0c302823b1a20cc419086f15b42bb843684b3130c2e6836d0a7609141c78f570cbe19042ef86250c46177430f80670746011412c87190bd902de14a8e4f0d0a12e435f80b68a0b143c4d58e228983039c37544078b0a132c2e5858086f71b9c08b837a87fb13941358c2287ef01343bf848717c20f0c733408f811e272a1b9c2271375031e482894d038626ba043ce670106031c07d83fc80d301a45408017150601a4540840700d22a047a8870b0cfe3f7c456806915023d44385867f004a3ef408b8be912f240cc4924069915a2a0c1648a1b010e29d42f282cf13b2160c20e8a5d0faa021c53a8533124a3b6434186f10dca1a1c0e38069041229f41b88b6f06e6171a0d3c5050d21021e5418087059230d450d40878a8a29ec49281df010e06fc1fb8a830b32151453d8069034e29f21fbc53f10720a5408d836b14c9021e29f82a30bca151453d88390ab225e410c853b0b0601a453e854d07ee1274456836b1466152c5328a69010e0f443208ff90f361ae42608a6e834f12742c9867d1c5a1a247fc9003053e0f3c0d3453f8a7e2a0a2acca830ab220e429fc2a10a7d15662a28a7b1506156434186870dde156c532856114de178c27c855f1249158610f806908ae238c2e3455f865629f22adc14506d515667e382931e4229922a7c1df0e4640ca2a2c5970a0a16b454185e50a7f0b2450d427383be40cc1398a78886b10d452241d183a2073c01a407981ce01e229bc08f04b21d32259c3770617185c34d8efb05de11e418584cf096514b620d841707c639ca28cc3410f7513fe2828a60899324bc4c844b5802e3dc2254c5391f0d12662c285b4847b13f424a84dc80af015c5f08a2b047a121a0a5c7270f0612640a581551a0d12663c1867719f9119606c8fac847f25cc7a3823e88b30ec427b44419c060e847054435929609cc4d6441f83660ad2207c5bf0b190f8621a8a4c87b314d44c243af8396071c48143138396071c405412b8256119217ccb1b08b22aea179c4950e550ad60de84ba842b0854521412987c204a214bc10d001507d67b283ae821b005c17c829705e6167415a85e703ea0a5c08682a703110ad614b80a307b21b04181870b0dc220d415a8313059e25921ecc1f5081e045c12d4369868e14520fac2f903ea0f6414b41f586d212bc55c829701461cec2c784b503e9104e2b68f8c87b302a462f436985f212bc18a83c3080d0be617c8062865b00cc7c7432983aa018a14bc017052e058c0e3895a862712d44dc4297862614b414b43139ea21c2c33f8ed912a50bfe17482f9837e058a062c0c50a890ba6031800a857313f420941d383a611020f0c59503c1041e228810684f716ec504425d838626b2031c01704ba018c13d87fd12b509ee2998abc84bb018c0128b2880c7009412e8f3905d209ec03182b885d33ce45868063155909ee2f9894484bb09741898f510e1616dc17482f904f60ae217cc5f312650ba60128f39155a) (ReplayFast.packedGroup 6 0x133473c8e01183612c408a83fb109501260078e0f1c1206140298e0501223dcc30a86950c9201046bc8f010d360374447808111ea11dc6fd8e0707663cbc19f8e0d00923802020c185001a368406e80af102602040ca821f1bf60b6c290400f830a38240298e05012200346d0825f001e380402e8d7900820384057810901170184045405d84be061470480531c0a02440068da100ba34ac030803b01ce022e75085a280bb003c700825f1c12382c0008c491896380c033805d1c0e0ea429284eb070a0cfc160816f090e0f1a02ec18500a6381404880dd01de1204447400f801e01160338e02801f014c70280911c12061412f80451a56003c07780e101da381c6bc8dfb1e5e383402486971d7e1df4701404980a63814178800d1b420fec024830d061212c41b6828b1bbd003e0298e050122061412f80451a560bc40068da107f6012406e8f011ee62dac317869b1e1e1924184836d06ea35e402687b5043e02044448dfb001e30441068df4808b01840738ea10089015e0d2820c80a701747058e091c0600346d08dc1020a014c6bc80dd00ae0274700405d811a38046e6800d1b4238246e0810501ba22243178181049e381c02e819301150236029809d1af1014e6e08dcd00a6382c0068da1015e382408281810116064c02e862f050e0234700864b06c63b143d4405d8c9a026a029c34f00ba003470480dd01c2061c23d80af032e014c3268e011df61e9c701405d9c1238140068da11a5600ec06e805d072e381a02ecd2b00020e9c02e83cb001a368401d80dd06da0e040a08d7880bb380c02e8dc0815f381c7018e091b9a037424085f901f61ad204ec001070630ac5b3800d03c502360068da1020a0374704808d111234ac0298e00813700346d081050302190c0b6842f00021ee404d8e0f1c120d8c700800d1b42041406e88890c563afc07f8e028137037413280811bf5014e17b8053067e3c52046c00d1b4206041448e0701ce08bc7008363085e09f2045c181001a36840828db5011634ac0738103045e190c700816d085e0d8a045c00d02ca36d46d0810501ba0ef47008889121218aa040c0ed0d3d017623b8e09001a368408283a101ba0eb421783631c02015e3d381a91111015606e8193016636d2006c00d1c05011601f85a2801b00340228a0c801b003402a8d7900ae03d46da40578272015c000800d00aa35e4812853d008a380404e80dd1892312c20b8219090e37040aa8e0680af000400682111af2015604e847701ba01546da8dcd1b8219a426d4055801a04bc07c8d2a808b011470387291a5600342758d7900ba037428186070c1a18d4362805507da04d4085808b1b690156704809d08ee037421540459c06003406e8001072a011435986b11e52154c70280551af2140c695835d1b6a37340c1801080ab0e0c10840459c0638242fc8dcc801b027406e800d1c0201147038dcd1b82060423b80ef032e193477d809a808b00347008dcd1b82060404e847701ba0114695803f01ce10140cb4045808a35e40b98055013a00046248c4b1c06015c1e183870102121c0ad841680af003470082ef00ce01146bc8dcd1b820604046817300aa02740008c49189602bc02b877f046a30442438ddf1bea382c02581a50f4e1a842f7835d019d015e10f847701ba00046248c4b1bf603b40cb864d1df619543d38e0b00ae0ea42438ddf079208cc02583431bea38344e981a5039900360228d791b9a37040c0809d001a03f4084c7291a5503f623b80dd01ce065c326864f1e5203f433c8dde81fb14941c28c491896138c11880571bf637d42208554808b37046e680451a56027423b80dd09b619347948502808b37340228e07013a051c000847701ba380c1ca80f306ba36d2079c183053200443244045813a0114700814708ee037407e8db51b9a062c14c4045828e00040228db501e603e66e0809d08ee0374281860d0c9e136c6e640f386ba34aa022c09d031203cc35280451c0503ce04e847701ba193c059c2991b990116177804508ee03743d2833706661e2470384cf01760e8c7028e0f1b9a270410f85211bf6088c1698df4813b0374000800d01663804079810906da0e046bc8045028234ac1ae8db5029e03e404e414f801a042407983811af2051e0708dcc8283140c06f89e48213003408480f281ff0e8c4e240f381e6382207ac10b0ead03ce00080f506ba34ac70280dd1c0603cc702800d1c060e6c0598e01000203d41ae8d2b007e018404880931b9a370407385a304aa06043038e0b0d2a0ea40c9824b01b503d66da8e0501ba03d470140b3801a01a406e833f1c0602cc6da80ff01ea381207fcd2b1c06053c08440b3801a0004059837d01fd03ce0798d7881670004034800d067a38340108dcd1b8206047018e0507360cfc69580e71c1203740598e0b0752064c06d824b06a902ce0a38754801b381c70481411c12381c06e80011b9a03bc059835d1c0636d41ca800d0306092c00886490d623bc41dd82db1e6a37ea008cebf0c6a0ccc0088f26816737346958e091c0e0374059418b8cd237020aac7070f49053e06e838506fa35e40798e04828f3b443c4414189023732084c00101ff0e9c1e540fd82b60ef207cc6170c72022a07ac7890d4a18ec04540f385ea0e6c767850281bb03746e640e5902e124a06ec1450002)))) (q (q (q (ReplayFast.packedGroup 6 0x2609880091a02077c46d40098262200c00481df163d00266d481591b19001661a802b054204c407e85e500d22f7c2ce82db0202002410f800d01ba00140a58705088e3402006cc35054204c42f585e50b0608ec10c85eb015a08e47e54009829607540248cff1b3a362c6c180e70306040c0048d9b090210b4328819c801302ac0048d97006e36641cd800c8207362c1fc8482820330d401582a1026203f42f280690de62f7c2cc87770a320d0c002841b0aee022c0ea88691b2a36746cb8d9b1b12360c79681548117087c06e808b03be0402056c0f90cb607ac0f680dd0a2e007405641019186236c05b858d116d03fe00281d510d236446ce8d9b1b2a365c796844681fb00ac61a82a1022e2efc38b40b788b6071c2998305016d00ae01580718bca1ab4034402b805601a403885e50b3216b427c8c3505422f7c1b5885f163e2b7428d81c70236393c24f40718bca16642d684f900e22f7c58f8833165901c62f285990b5a0afc28880710aee1262038c2bf0bca12642df80fe805701a461a82a10bca160c16d802b19e213e42d4850b03aa0dac07e8995135a207c0ef811b092a0ebc0388295083a19f439d85950d123fe414f83cf0272106a07ecc350b5213e415085830386133c2ca81df2066153c34186850dca199435f8f490bc2081c42e826f00de009c0a4815108060ce4242408b9b4e00146d28f251b4500ae61a82a10bca160c16d8cf109f216a4285836b0206022c0158e47081e03f2045c08b038e213c547859503be0402045c21f099e01c479b84a11dd2022a038c1df0b2a071c24a811b09ea0a5446086630d161bb4341806100e2081414f82b909ba1b94128813b074607943d58edc820730d41508ad710ba046c5948b210656334437641018a662f9c36f86e90d12199c343829f040e052414a40ff986a15b415080fd889e01fa043c61d1e0a021a07dcf4517f903e60b3844503fa07dc6c840f58b66003a079c3db06fd03be24a8ed9038e13f466440d187ba1a3406840ed87be003a04ec95901130b14076400f90ee02744a987c912b616dc00780890dba03b204ec09d121a0b3c4ad409d813a003c08082bb0b8204dc4ac895b01e61d640778b9c81e7003c08085c1057604dc4ac80ed128a049c407829d01df1c2c33f8c4101db2efc0768959001621dc15f817681db02747b18069013a17944ad8583001e010c4998945101e046c21180110de61ab44a58bb509f2254424a86fb07b2249c481802b10ed027604e895a81c311542914081830a020206ecf41047d002607b8008819f114c4fc40cb894613fa060c2e10a0d02be1f1851c801f256c007809d85922472007c877001e3a1c04e400f801e21da04ec93307da02bc4ac8f63013a203a05cc2a1031102be05785e708b6249c059ccd700d1003e007880e815f02bc3e184b512b502760078131013902be06580af00a22112057c953108a008c3e4409d977e24cc0da82930d061b942f184f900d208a400880b912a2252c1ad8926801f0afc0bb8117015e24cc0078959013a109435f8c89064e24f2007c117057e05142f18f190f9e3be427c865d075224f4237845307a21dec4318fc5001e08a400880b912a2252c2748926815f179c0a28a8703121dec15385991d5502763898959084a38aa011c5c90045026e24e819e81271aec0ba40918a5e31e2046c77512b50046285801081170ae45f28ede80e72b244a781c313610126189804880bb031c6f6405380a6176a02ac5d700a715ac73a400f82f2085c07b800e80a3161444a404f8ae6002a026c2b70425012640d81c3101901160248045009a252c10e89ac809b012402283af02c5012600b8045850a0d640ea80c7054a3792020cbbd1629004637985b10b3217940088041126d00462cc878b0b621bcc2e985d10bca0114024804d1dca106c26280110afe0c743da8733055e1982026c5b10de61744022815f009a014476380c30285013626684c7064612f406087b28093013c0b08132808b1bcc2e485d10b321e2c2d885e300923edc20b84c7008a05745fe40458bc6166437985d10b920114024c34b06460c741a6858507520f2c060852d0eb61ecc20881b3098d011637985d30ba217947db8fab002215fc157834d06960c7437985e506462f543998660808304fc151401183222202000c0011b99003603a80110c0d000606e8001030e003470380ef08fa065c3268e0300a6381417a8efb001a1eb4703400f870e05bc5ea400d9c12003c70080531c0a00346d080011b82041421d82871e1a1e02007c7291b8234ac073800d1b4201840298e0500020e740c3809101ba10ec03987810c8a0d5c4ae86490496065416d827113ce37ea000c0531c0a00041cd8e028003003c70781851c12382c0298e05012200346d08001008a34ac01d80e70b46022c304860d04a2095c30a864f1bf619ac02080551af212046e0822d1c0e08bc2928e00808b003c7078e091c16014c702800d1b4200046248c4b009a0114024825104ae37ec33582790326377c6e08165020a017421e83bd1c1a380425882f1050e0c3434e863280bb382c0078e0f00020134022804904ae19ac0c98db51c120374703848101e6380a026ce0b076238240068da101ba312462580ef01c203b47038d791bf6024c02681711e5e1dfc0c98e0d1406059439483f71bbe) (ReplayFast.packedGroup 6 0x181c75f8ec906760e8c67584e518ba02f60d180bc823b06145a34065823a019209bc1fd03ea207206fc04901d2037c5c641338092263c6498b73005230fc0fe80e90266012c2c285d70b9e160c60c82e700ee183c33d80ff891e087c022404b81fe2d740258b4a826716142c18133067a1432099c029187e3334084cb73007a012464981fd04a230640c281090736336c3a8871d173d04265b98049192603a40844131809207ec0fc8b54825f13e41a5412d899e26aa094c0490b0a175c2ea8127835a25cc08bc4df03a900a601480d78092175c2e78583101100fe2c28583097d00a601f8c9b00be01242c285d70b0e17540ea832d16a20cc41c28028807f01242c2858318f62d6401f8117195a143c2678c9d194e035c00089a1023f181c75f8f3c81af012463d80e90bae173c2ea83fd01ae32bc04583a302ae2d3208bc04918f6080c00740ff807e00f461640d780b609d202ac4f31355014e0e58aae8093014c08b85670e9601547ce820f0092082c31b88f8809301240a2858500aa07540948053022e160c2c3856901ae03f40638329021a162c7a884c90e1201a47168fc30ae61174021811f1db610844aa8e2705aa0b5c1cc8cc70dae2db207ec1271851035e08b85850b0613e425f812d04c60d32024c58500aa075402985830b0e0a9c61480c7009204342648425194d015602981170bae160c2c3828100aa01b415380090e8901b62b48cc302be1de202ac06900da014c140827f025216dc3a581170b0a175c2c185870baa15a409780d70f6e010c09880fd1f86247c4b98741046e1cf427c836909f60c0c0d080a900aa23a473580fe826304bc06b806d0b060a9c4328b59180a175c2e785d502a60534045877b179504be029874b022e175c2e785830ad204bc3ce406d80d2014c08b85d70b9e160c2b4806d025f0b4415382e480db014c140810d04fe1d2c2c285830b0e1edc03682a70956329a036c053025e018c3a5810d0b0a03f44b9806d11b904be08b81bf1ea6058c096c56709f23c1a094c053025204342c28b288253160c59c40fd80a6045c2b385630ad20b4407e41278ad2330c0ae875e80a7119408b85830ace175c2b285cf0baa002c2a4805312e61a3c7e041178b0a160c28785850b0626ac08b85830a9a0edc6794117802e153467981170b0a0a5c58f41178b0a045c2a1811b852e2ca208bc585052e2c8208ac2851bc903be09e85c301dd01760ea805c80830104210835e81a7034c0e18882820b010c00b8ab905bd034e298888481930e2c0694081830a0944040864f0209008e011805081130224064411181122282084c08903cd0416044895c820702242f8400d9e820032080c0050a1d03f63ce84591f85037606e8225044e31aa06ecc2104463092069cd331a92135c6a740d18952009204ac53b0ed20142044c09501120b6c00540c587e209b40694089812a02242c785a1002e0252044c7990112025408687d281131c2c33f8095018a1dc48198088818b025414881bf004a1f443a44095812a1e6416487f6812b00143f8402f80d2007e017840d012a031400f810d141a0c7c01783b70a9a0a9c282401f812a283418f80d1164e283418f858f0fbe005c00f89c91e720c0c2d0870b0dc20702014cf810491007e50680c5064200bc5df85e7091a2a1c236801f025a00a43ce82190bce0b9a00fc0c5012a007a062c0c5012a00bc1548a0d13920fb423b800b07de0edc2a684290d863afc1c890311c3a1e2470c40c58016031404a8a0d063e0c0c49d89c90f7a2cbc17c89ab1551031604a802f141a0c7c190831107b6031452382c30f62281a062cb0d10ba109c3b6409586d600be50689c91d0e0f6c07e80c5063e0ba404a80050f7a034439c8513060600bc5128100805f272474383db093603f4062831f05d2025400280d10fe604a4017851301ba040c10481bb08c203fc47483b703d1040e10c84bb0ba20b92080ccc3165e26ac55480fe818b0c441ed849b0f61025618883db0936086404a855d1d0e03444e480c503a6025439c80fd07b6126c06e82190b0e04040de84bb0a560f5a062c09501fa04140818bbf02ba3dac74389c901fa0ba41ed815b01ba08642c380c5036e174427385d912b1041607e83db0836040e4e4810185d216642a4409581fa0c4404a83e481fb0c4418f83db0936086407e8f6d063503f606e831f07b6126c2c388e50b3216244e48e8701a21ce40df831f01fa1ef42cd8599165e3a1c4e48513063e0c0c17980ff96560b3c50340fd8e720a5c00b82ab04cd03e601a8797056503764e485bf141a40c403f40c5818a007415a40ad842a028a055c7c10fa240a2045cbad175e176a038cbf705c60014153403189662aca015c1ad0e4900364b98f4704810026098877702f100160078071186a0a842cc83f301fa01a42f28bdf0de616640158c350542160c098800500121ddc28c8343001a075443480ff174e251a006c0690bca1bcc0048343186a0a8428c8005005603f45ef82190bca00341c982e6801b0a843bb81310bca086404582e711d607ba004cc3505420014015813101fa01a42f28bdf0b32160c2f589470012075407c8f9d028600bc01883e7022212b2004c00501fa00ac0348c35054204c42f28bdf04320b9c2c185990bd6251c37984f90012071c14986830cca09bc10281df11c1)) (q (ReplayFast.packedGroup 6 0xae01483411936329c1a18ca30ac6175c2e785870baa15a46028481159e0fec14d808a8043180c01485850ace158c2c1802b068632b402a802900560d0c656802104d62a34396402b8b0a160c28a85830b0a1e1a014c583013a00e401884cf005600a402485850bae160c2ea803b03aa091401f804b16d22d3c0988b730a2a014c181834680a71614196858716ba1d443ae8b6116da2d941b689891df61acc1a28b468097175402485d70b0a075426f801d048a0cb47a2858702d207dc62c804b028a03ec5d4815718b9012e267804b189a2a743038ebf08f23142025c5850b0e1d443ae8c5118aa02a477781351efe014c5d4403f8072175402485d70b0a00ac01d81d509be0074122832d1e8a00c426780290b0e322c5aa8c7b02d2012c63f8c830ea21d746478c87015200fc77781351efe2eac029c6110bfd012e26780490b06320c1ca8907169900fe02485850b0e05140ab80fb175500e601480490b0a00fc0ea81af1ef2087c5a8805f00b600e46458b55171a31fc5d583770dfa055c6474039807200fc0d78b5100be00dc2c281d5043e3de401580290b06012c10181f718b22e1c6268c6315660ddc1858c50809700a401f8f79007206bc5a8805f006e16140ea821f0056160c5b48b4f167a2d740988ab306ee2dcc1858b60807f160c015809d007700ec01f8b4b03ee307201fc1fd033100ee0248b55184a07cc6224031805601242c285830a1e26ac5b98c9318c607dc04e402b809216142eb85830baa00ac28789ab0cb62dcc6498031007630fc12081fd120500ee02485850bae17540d681168063161410f81d50092324c61f822118ed00ae2c2803103aa00ac5a5800f075e0972015c031005616140ea8583001e07f461480fd054d00c601d8029009216142eb85830baa00c45b9851500960d1a018c02b0062003c0fe8129185d00c6015803b099e00a402485d70baa014c2728ce500d20d2401f8249187e1d4401e80750062336a029c0290b0a159c2b1858309da14541a380490bae1754025c03f0a8d00c63058eee805700ec01480490bae17546498c8b190600ac2a380490052133c01d8b551926320c2728c97191600c45c6802b184a16142c18045018e018c1b6804b00a631fc3a88c871dde1a8c3508c6b1e1e015a029c0eb08f23bec35982ca809700a40248b55190601a41a38c8f0ea2321c17a81c3017900c60248c93191603ac0158c25007a16142eb85830baa02641248045018e018c1b6803112e60372018c09f01c6185a015c0490b0a160c01f82750056075463f8037171a087c018403b809216142eb85d5024e012401d8b550b063094100809c807f017c13a403b8076080c01c403b809216142eb85d5001e07fc0938b4a805300fc014812f009500e62c1809c805300a401c805300763352029c049191e30ec2eb85d50ea20df41248b9b05d2047201dc03916da01246478029187600f4663804b09c2133c04440398092019c029803900b2039c60040398052012c2c2858700720b340298067007600f403b87430b0e043c0a28261181500ee07480610b0e30bc1cd807700762e94087814501022fe203bc5850b0604b427040598052012c02480588073014c0338029009600fc03b80ff00920db41df838501be00e402ccc83184a08041cf403981be080c02c8c2f170600e41b74059807a01d43048615103a2e4427084cf09a215445d0405380ce00a4024805306da0df41c28c33190e04dc5ca405380ce00a4025807701fe008402485850b0e014c07b875100b233046198c87066200f403a82ed0c0e183475f864f17de33741d583cb01b611dc0bf8c13181d014e0338029009601242eb85830baa092408482e9023e30940298886823f012c101802905d2160c43c411d8b060dca084c0df009204246198c87172a07fc51c8f65066904262c285d70b0e0bdc0ee817c80cf00a42c285d70b0e019c5b282f70ea20df40ee817d021103fe27c85670ac609ac2768aa280cf03fc025804916aa00a45a581ff00ce047407b85250796087c23b819b168d04765b08029169601245aa804b0b0a160c59e83350c2e3bec096898882132d2c0248b55167a089c2ea85d70492160c174888681ff2d8417a806700522d2c0248b5500ee012c1b68385167a207430b8efb17de26245ba84cf04d6154201fc03f00950226551804a80ef012c27c85850ace158c2c1805480eb07f43a740678ac615a41d48414809704cc267802900d2019c5a58c3f185e0cf40258c2d023e012461280e90b0601d40a282a71851019e0348133099e012403b8b5516e62d8419e806716ba0bbc07f81f101122d3a07fc07700d22dcc19e8b5d02662d840248b55099e03fc5a78993156d03fe5b0833d16ba0bbc03384cf011313945ba83a306763bec0248b55023a02245a34077809216142eb85cf0b0600f40848c8303fa03a403b860f0cf60b9c07f8c0a821301a409c833d021104e601e813300d204e42678049069604ec63f81fd01d201dc3038ebf1d922adc62684e50daa32f209dc03d099e0124177813b017a07cc62284e5192e0e8c19d8f7f0c2204f205ec03d099e012409f86071d7e3b2419d80bd074631142728c96827f012409ec5a3180104ee177803d099e07f407480770c0e3afc19b4139899e01246748b6d191e331c19e803d03fa03a465b807705de) (ReplayFast.packedGroup 6 0x5e2017c0170fa200e4018803308be000c00384970b2600ec1a9827b07a200bc014402d809a0a3c02b80550041000e001821b00d1000e00180170fa2008c028804f005a16e404d8455170100b624e85b9005a164401786d90079002e15d82b08007000c00c82bb0b8201b466585e900c601940bc80a10049000e001800b00da0134147805580ba017c066400b805e01a4005821b00a1002e267804f0006005c3e88023007600c41a9805500163a92036c2bb00da004c01080970af60bf429d80f903a21e3c265403988a2115401c406f885e11d2010c449004101b6225802080d71134010406786c20082032c4690041018e235802080bf11c4010405d88e6008202dc467004101661f4802080af0f8c0104055893a16442db809b07a21b8c37b4007800e2c9a029c00700b901460038b2e809f001c1db4041800e294201ec007152100ee0038aba8073001c5534037800e23b2019c007163500c60038b38805b001c55f402b800e284a014c00715cd009e00380a714e62c9a012c21301b5008e00380aa802f001c5994015800e26ea009cfdd0041002e22f8ace800f001c005828300d1002e003800b00d2128c06280d08017002c021801700261cec01180150ff20b7a00ac02906da002c00a402380520db4009800b001e008c00ac7d1002a00aa011c0170d821c443778025136a008c16789bc804b1cec2c78043002e00945078f1b059e40ba012c0430a620b7a011c32b12d1004e003801300461f440124023800e008c012c025037e00b2011c00b00460db400ac017002a108446b40138016005c00786c10e16028c02180130d6e034c01340138cfe16dc009402d802e058a011c0170d821c44377800f09a6008c570402b802e1b0438886ef09a6003c46280238d262b72005c00b009e01a2009c5b9206626e2005c013000e16fc0058051004a3a4c057800a8027001c01281bf002600845e680230016000c26a8abd002605ac72540238046001c012800b057e05ec18a8bd502f1008e009802109aa262c5e680f08027004c01580171ea21c2c33f80308027001c0058023004a06fc009402b8052001c3e8802b0042409c03484b716120f0c1a7802d08ba122a016c0171ea21c2c3658053019e134a015c0070b7e005c7a8870b0cfe003c29c800b009200aa003c007052e2372003c00b00d2001c00185e719ae0ca2003c29700d2002c3ef8007065227240824007852e2c8414b801702363d4438886ef0016003c0038021059e0cac5028b1f009a10fc03580ad0faa15f40168ed51f81001e14b8b0d052e01a400b811b1ea21c2c00582cf140a02b40038063155a00cc0ec86cd0afe04ac56b4007852e001c4e48ad680670b041574027808232c2003c4210125000e003800500060a9c1754007800e32840c48ef908de0302003c00500060afc2808c5f054e0bac05f82390075000e03485e7062a0f0400184f9000e14ec02881231f7601fa003c0b9062a15cc7438003002e001c05583b515ce2c9c5998abb001e116c0e380b706f60dc2003c4f9060602540034003862a15cc65085e7057e000c18180270a76014409184130aee15d42bc81b1080e10c440c81d0804f000c18a857307823a1c05c800700c60cb433885e70072317a003c47f164d000e2f38573062a3a1c0a28477043e0afc16d805b016a19343258efb1e523b1402a806f004e1c1426080790076014401b8007000600f402b84e7066200cc196840b1aee08e42ab4057828a0b6c02c8101099e015c6f780391af5015e4c4833b0176015c6f880391af9015e0d88fdb085e0cb40b68dbc80ab051423b82db00b602d43268efb1df2062418a83c50ae6179c02f805500ae01640288101099e350c4c483651a89017e2f387290a4e139c6a48d4d1312133c058854d0191016e0c48315078a179c23b82db00b6017c39484e71a31017e02b8d1480b7179c2b98e87028a087c15f82db004e1c1401d805100be35cc01c8239046637246ea805b1ba1017e10f81450e0a044c27383311aea0cb411c82331b96375c6e9805b849a09da02cc21f1bb6351c38284c11afe00f401c8df280af05143f1807b02be243c6d58dbb1bb621047ae80b480ab188c65d807b121d014e00b828c80970d1c03440098012107a024c009112d011e00487ae807f00245c5403b8012395201cc009047500562c7859f0e221bbc38586f510b2239c47088ef0e8e058c12d849d03c2150c1d28faf008e046404284d9059e068c1e983d10206169400a866d0a623d842944031801e00ae81988848053005c17f40218052001401040298fd628da010cb0500162c140868b05160e005c7a8870b0cfe2be40e488cf160a1f4401281bf160e004e00b8fd280132b8c03480290b9e00241a1801302be124401540138052159c01080090ac6160c2c280490baa143c27b80130bae1ddc1248071008900260188021005216142eb85cf0b06161c2ea803900123ffc4d580648073008401485850ace158c2c1815f195a13b44d540318042012401485850ace158c2eb85830baa00c4287800f09ee004c61d89730386071c12089ac8063160c6748585135600840248c8f19d200a42b3856309de004c61d81ff001d008606b802100d200ac018802900fa32b42c2858300da26aa018cca70b06161c072402b8052158c2c385690056106c3a2810b03b5))) (q (q (ReplayFast.packedGroup 5 0x5c005800903da3b54029802b003a0cbc1e6801a802b0b24018401380d2017401d8001059200b2000c00f002601a401d805500b200a401e82190ba2005400081df1661005628f873e802700545988017001e016c034865b007a174c2e88025000e004a02ec00f00b7077c000401383aa01cc009404b9c4200940ea805b075e37aa01dc02b0075006e041804a800b001400d40038196000a02dc00508690166002846480ab00147c54053834e000a028c00507c1013e0028604809b1e6c00140498e3e000a022c0050c2501063f08002807f08a4001403d8b5e000a01dc691000500e62d58002806f16640014035800a28ba019c005114500c60028a44805f0014526402d800a292a015c509000500a60028284804f001415140258a16000a011c00512e100860028a3e803f001452940118022000a00cc5e30005005e2d88002802b000c1dc806880270014046811480173dac0014005800a000e0048003006e005400b802b0026010c3e885bd0015004e00b80130bce02ca00bc01700260af4014803b08b6005401885b70b8e1a1c46f8036802f00a401d845b002a00c42db800a802b008c01b400b8bf63a0c00a9033001d001e26f81ad0949000e0038003006d001e0048029006e001c00c80a30016005c2dc85390ba2008c22987010d9e123422e80e10075002e02b805b00410026034800b0912002401b400b8012007c141850f135600240058e87006d00265df80690b3200941ed80090d56057420d4009941a172400f80090b320754002828507b6009c1dc85b1008e0d0407640278b92007c0048599004a0754002828507b616ac0ae81611986011c07a40258b3203ca004c36b07b62e248138599141a2efc51083190242106c4eb85af0b6217442e485d30986002401283db171216643008f6a804b009c1ed8b89204e041c0124027977e048450683db14422e242cc800500d61cbc7298660804b16ec1ed8b89204e24e43e5800e801306e40048034803728a42978a4c8033170400980490031004e02082c90061001e00180070145002e1538052800f002c01280070061002e2e080490025001e005801b000e009c00b85b70a6a072c725845315ea00f2013c01708aa001c00d802d004e0714007402d86060c145068028804f125c2db85350e5500962e88003004d006e00180148017002c02b806a80170aec0018179042e002c15d8f5900ce1dba00cc0030145004e02280038006001c15d80130562082400b84970fa2006437b8e8300350066048803a80270aec0bc802d00320aec05280a10026019403180248027004c010805901f100b6017802d057617a401f82b10466) (ReplayFast.packedGroup 4 0x13e4267801a8013003c00582c9000613e400486c7093a00ba004c2c90045001e0048007006a0b240038016800300040014007800e0514007849509fa071c00980ef07a60f540ef81c709fa165424a830707ea0a5446084f50cfa0184331868b0dda081440a829f02220ae411e80e90c72063c0d583a3011d001601580038012007c00182c90069000e001801f0592006401040038006001422b801f001e16dc16480268007000c00e81d4800b00cc00f802d002a0014020856d009900160048043000606fc00f85b705221a1c2e38025000900ce3e8802d804a00ca001c025000600a600e8030800700240128003003e16dc257800f1db201a427e8e83005a00fc02180450bf5000e00c8003004a00240078043003e16dc0188027809e0b62001c009001e010c00f85b7004a009c00184a7005a15340f581df00163842013c05120aa008a012c2c9003f21640048019008600740078b29038e1864725401d802201a200dc01f166209cc4de401780122ba2009c1d70521002e1648543005d000601c8000800f009c000c03d0ba2174c009801b12e600040068053000e016428f8236800301a401e85c9002600dc01d804700ae0004005801b0092002402185b7002e2ae42fd8e83024a117c0f680d900de00a427c804b1c29006e06180d50026)) (q (ReplayFast.packedGroup 1 0xe018800f000613e4419802e8003001c01482c911de000400482c10016003c008853b099e00340ef80871995002e164800716510026004800f0006) (ReplayFast.packedGroup 0 0xd2001400e80010592000a000c0011661))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27881 : (runProg 6 (evenMask 217) (s27881,get4 s27881 0) p27881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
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
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h14 h26 h27 h28 h30 h31 h36 h56 h64 h77 h80 h84 h90 h91 h99 h107 h108 h110 h117 h120 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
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
  have u95 := (R u31 Z1553 31)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s27881 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4741 u14 14),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z986,(R (R Z5569 u56 56) u120 120),Z986,Z986⟩,⟨(R Z2159 u58 58),(R Z6306 u80 80),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3337,(R Z7589 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z189,(R Z4931 u14 14),Z189,Z189⟩,⟨Z1222,(R (R (R Z5705 u36 36) u56 56) u120 120),Z1222,Z1222⟩,⟨Z2472,Z6504,Z2472,Z2472⟩,Z3566⟩,⟨⟨Z387,(R Z5068 u84 84),Z387,Z387⟩,⟨(R Z1706 u99 99),(R Z5833 u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2681,Z6735,Z2681,Z2681⟩,Z3833⟩,⟨⟨(R u7 Z707 7),Z5261,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1954,(R Z6044 u80 80),Z1954,Z1954⟩,⟨(R u121 Z2964 121),(R Z7038 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4402⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4783 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1077,Z5600,Z1077,Z1077⟩,⟨Z2254,Z6354,Z2254,Z2254⟩,⟨Z3384,(R Z7766 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z287,(R (R Z4987 u14 14) u117 117),Z287,Z287⟩,⟨Z1439,Z5733,Z1439,Z1439⟩,⟨(R u57 Z2525 57),(R Z6548 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3644⟩,⟨⟨Z470,(R (R Z5133 u36 36) u84 84),Z470,Z470⟩,⟨Z1753,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1753,Z1753⟩,⟨Z2735,(R Z6799 u99 99),Z2735,Z2735⟩,Z3876⟩,⟨⟨Z811,Z5292,Z811,Z811⟩,⟨(R u7 Z1995 7),Z6098,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7097 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4494 u36 36)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4853,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1124,Z5638,Z1124,Z1124⟩,⟨Z2318,Z6400,Z2318,Z2318⟩,Z3443⟩,⟨⟨(R u71 Z318 71),(R Z5015 u14 14),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u126 Z1546 126),Z5761,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2598,(R Z6630 u99 99),Z2598,Z2598⟩,Z3715⟩,⟨⟨(R u107 Z526 107),(R Z5172 u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1860,Z5960,Z1860,Z1860⟩,⟨Z2825,(R Z6846 u28 28),Z2825,Z2825⟩,(R Z4069 u14 14)⟩,⟨⟨(R u26 Z873 26),Z5510,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z2061,Z6178,Z2061,Z2061⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7322 u28 28) u77 77),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4626⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4898 u56 56) u117 117) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5665 u36 36),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2415,Z6440,Z2415,Z2415⟩,Z3506⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5048 u14 14) u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1650,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1650,Z1650⟩,⟨Z2643,(R Z6676 u108 108),Z2643,Z2643⟩,Z3776⟩,⟨⟨Z586,Z5225,Z586,Z586⟩,⟨Z1902,(R Z6002 u99 99),Z1902,Z1902⟩,⟨(R (R u57 (R Z2948 u25 25) 57) u58 58),Z6893,(R (R u57 (R Z2948 u25 25) 57) u58 58),(R (R u57 (R Z2948 u25 25) 57) u58 58)⟩,(R (R Z4188 u84 84) u127 127)⟩,⟨⟨(R u27 Z935 27),Z5535,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u121 Z2119 121),(R Z6244 u77 77),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3232 u64 64),(R Z7497 u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4706 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4750 u14 14) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R Z5577 u117 117),Z1023,Z1023⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6320 u80 80),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3352,(R (R Z7593 u28 28) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z194,(R Z4966 u14 14),Z194,Z194⟩,⟨(R (R Z1233 u84 84) u120 120),Z5710,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6512,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3572⟩,⟨⟨(R u1 Z398 1),(R Z5107 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1734 u36 36),(R Z5837 u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2700,Z6751,Z2700,Z2700⟩,Z3858⟩,⟨⟨(R u7 Z716 7),Z5266,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1971 u110 110),Z6052,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3018,(R Z7054 u77 77),Z3018,Z3018⟩,(R Z4418 u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4828,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1101 u30 30),(R (R Z5605 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2263 u36 36) u43 43),(R Z6362 u28 28),(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,Z3390⟩,⟨⟨Z293,(R (R Z4994 u14 14) u36 36),Z293,Z293⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5737 u127 127),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u121 Z2547 121),(R (R Z6556 u28 28) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3651⟩,⟨⟨Z481,(R Z5146 u84 84),Z481,Z481⟩,⟨Z1757,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1757,Z1757⟩,⟨Z2745,Z6807,Z2745,Z2745⟩,Z3880⟩,⟨⟨(R u1 Z830 1),(R Z5297 u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u71 Z2012 71),Z6118,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3106,(R Z7103 u108 108),Z3106,Z3106⟩,Z4534⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,(R Z5642 u127 127),Z1128,Z1128⟩,⟨(R (R Z2344 u77 77) u110 110),(R Z6410 u28 28),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,Z3469⟩,⟨⟨(R u71 Z324 71),(R (R Z5020 u14 14) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u31 (R u27 Z1560 27) 31),(R Z5767 u127 127),(R u31 (R u27 Z1560 27) 31),(R u31 (R u27 Z1560 27) 31)⟩,⟨Z2610,(R (R Z6640 u99 99) u108 108),Z2610,Z2610⟩,Z3733⟩,⟨⟨Z548,(R (R Z5179 u84 84) u117 117),Z548,Z548⟩,⟨(R Z1867 u99 99),(R Z5972 u80 80),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2840,(R Z6867 u99 99),Z2840,Z2840⟩,(R (R (R Z4111 u14 14) u56 56) u120 120)⟩,⟨⟨(R u26 Z881 26),(R Z5517 u117 117),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R Z2079 u120 120),Z6192,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3195 126),(R Z7403 u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4662 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4904 u14 14) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5684 u36 36) u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2429,Z6448,Z2429,Z2429⟩,Z3517⟩,⟨⟨(R u7 Z340 7),(R (R Z5052 u14 14) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1657 u80 80) u95 95),(R (R (R Z5787 u56 56) u120 120) u127 127),(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,⟨Z2652,(R Z6694 u108 108),Z2652,Z2652⟩,Z3783⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z5234 u127 127),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R Z1922 u117 117),Z6010,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2952 121),(R Z6897 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4238 u117 117)⟩,⟨⟨(R Z966 u84 84),(R (R Z5539 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2126 121),(R Z6264 u77 77),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7520,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,(R Z4714 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4771,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1049,(R (R Z5583 u117 117) u127 127),Z1049,Z1049⟩,⟨(R u107 Z2228 107),(R Z6328 u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3359,Z7632,Z3359,Z3359⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4975 u14 14) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5715,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),Z6524,(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,Z3610⟩,⟨⟨(R u65 Z427 65),(R (R Z5115 u36 36) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1740,Z5845,Z1740,Z1740⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6772 u77 77) u99 99),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3862⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z5271,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1977,(R Z6074 u99 99),Z1977,Z1977⟩,⟨(R u57 Z3029 57),Z7082,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4441⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4838 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R Z5616 u127 127),Z1108,Z1108⟩,⟨Z2297,(R Z6376 u99 99),Z2297,Z2297⟩,Z3417⟩,⟨⟨Z297,(R Z5004 u14 14),Z297,Z297⟩,⟨(R (R Z1497 u77 77) u95 95),(R (R Z5744 u56 56) u120 120),(R (R Z1497 u77 77) u95 95),(R (R Z1497 u77 77) u95 95)⟩,⟨Z2576,(R Z6568 u28 28),Z2576,Z2576⟩,Z3689⟩,⟨⟨(R Z489 u90 90),(R (R Z5153 u84 84) u117 117),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1763,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1763,Z1763⟩,⟨(R u62 Z2781 62),(R Z6814 u108 108),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u65 Z845 65),(R Z5302 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2023 71),(R Z6142 u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3121 u108 108),(R (R Z7192 u28 28) u80 80),(R Z3121 u108 108),(R Z3121 u108 108)⟩,Z4564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4877,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R (R Z5650 u56 56) u120 120),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u62 Z2351 62),(R Z6422 u99 99),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3475⟩,⟨⟨(R u71 Z328 71),(R Z5034 u14 14),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u31 Z1568 31),Z5772,(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨Z2619,(R Z6652 u99 99),Z2619,Z2619⟩,Z3752⟩,⟨⟨Z555,(R (R (R Z5184 u56 56) u84 84) u120 120),Z555,Z555⟩,⟨Z1876,Z5980,Z1876,Z1876⟩,⟨(R (R Z2874 u117 117) u120 120),Z6884,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4140 u84 84)⟩,⟨⟨Z909,(R Z5522 u36 36),Z909,Z909⟩,⟨(R u57 Z2089 57),Z6216,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3201 126),(R Z7426 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R Z4682 u56 56) u120 120)⟩⟩,⟨⟨⟨Z158,(R (R Z4914 u14 14) u84 84),Z158,Z158⟩,⟨Z1187,(R (R Z5692 u36 36) u127 127),Z1187,Z1187⟩,⟨(R u107 Z2438 107),Z6472,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3534⟩,⟨⟨(R u7 Z344 7),(R (R Z5056 u14 14) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u1 Z1666 1),(R (R Z5820 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2662 u99 99),Z6708,(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3799⟩,⟨⟨Z625,(R (R Z5244 u56 56) u120 120),Z625,Z625⟩,⟨Z1928,Z6020,Z1928,Z1928⟩,⟨(R u121 Z2956 121),(R Z6919 u77 77),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4243 u56 56) u120 120)⟩,⟨⟨Z971,Z5549,Z971,Z971⟩,⟨Z2141,(R (R Z6280 u77 77) u108 108),Z2141,Z2141⟩,⟨Z3321,Z7540,Z3321,Z3321⟩,(R (R Z4723 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4777,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1073 u117 117),(R Z5588 u36 36),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6342 u80 80),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3376,(R (R Z7753 u28 28) u99 99),Z3376,Z3376⟩⟩,⟨⟨Z247,(R Z4980 u14 14),Z247,Z247⟩,⟨(R u31 (R u27 Z1358 27) 31),(R Z5728 u117 117),(R u31 (R u27 Z1358 27) 31),(R u31 (R u27 Z1358 27) 31)⟩,⟨(R u57 Z2515 57),Z6532,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3633⟩,⟨⟨(R u26 Z450 26),(R Z5122 u84 84),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1746,(R (R Z5849 u117 117) u127 127),Z1746,Z1746⟩,⟨Z2723,(R Z6791 u80 80),Z2723,Z2723⟩,Z3868⟩,⟨⟨(R Z781 u14 14),Z5285,(R Z781 u14 14),(R Z781 u14 14)⟩,⟨(R u7 Z1987 7),Z6084,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7089,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R (R Z4459 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4846 u36 36) u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1118,(R Z5631 u127 127),Z1118,Z1118⟩,⟨Z2308,Z6384,Z2308,Z2308⟩,Z3425⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5009 u14 14) u56 56) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u126 Z1535 126),(R (R Z5749 u117 117) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2585 u58 58),Z6620,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3707⟩,⟨⟨Z493,(R Z5165 u84 84),Z493,Z493⟩,⟨(R (R Z1790 u36 36) u43 43),(R (R (R Z5872 u56 56) u120 120) u127 127),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R u126 Z2815 126),(R Z6829 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4034 u117 117)⟩,⟨⟨(R u65 Z853 65),(R (R Z5309 u117 117) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z2053 u36 36) u56 56),Z6164,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7253 u28 28) u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4574 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4886 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1145 7),(R Z5655 u36 36),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u62 Z2362 62),Z6430,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3500⟩,⟨⟨(R u71 Z332 71),(R Z5040 u14 14),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u31 Z1577 31),Z5777,(R u31 Z1577 31),(R u31 Z1577 31)⟩,⟨Z2634,Z6664,Z2634,Z2634⟩,Z3760⟩,⟨⟨Z564,(R (R (R Z5190 u56 56) u84 84) u120 120),Z564,Z564⟩,⟨Z1893,(R Z5990 u28 28),Z1893,Z1893⟩,⟨(R u57 Z2938 57),Z6888,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5529 u36 36) u56 56) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2105 u43 43),Z6228,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u126 Z3208 126),(R (R (R Z7449 u28 28) u80 80) u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4696 u117 117)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4919 u14 14) u84 84),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1205 u56 56),(R (R Z5698 u36 36) u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2459,Z6492,Z2459,Z2459⟩,Z3548⟩,⟨⟨(R u71 Z366 71),(R Z5063 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1694 65),(R (R Z5825 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,(R Z6724 u99 99),Z2666,Z2666⟩,Z3806⟩,⟨⟨(R (R (R Z702 u77 77) u80 80) u110 110),(R (R (R Z5255 u36 36) u56 56) u120 120),(R (R (R Z702 u77 77) u80 80) u110 110),(R (R (R Z702 u77 77) u80 80) u110 110)⟩,⟨Z1945,Z6030,Z1945,Z1945⟩,⟨(R u121 Z2960 121),(R Z6961 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4372⟩,⟨⟨Z977,(R Z5562 u117 117),Z977,Z977⟩,⟨Z2149,(R Z6294 u80 80),Z2149,Z2149⟩,⟨Z3326,Z7575,Z3326,Z3326⟩,(R (R (R Z4728 u56 56) u120 120) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4745 u14 14),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z989,(R Z5571 u127 127),Z989,Z989⟩,⟨(R Z2161 u58 58),(R Z6308 u80 80),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3339,(R (R Z7590 u28 28) u99 99),Z3339,Z3339⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4933 u14 14) u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1229 u84 84),(R (R (R (R Z5706 u36 36) u56 56) u120 120) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2475 u64 64),(R Z6506 u99 99),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3568⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1712,(R (R Z5834 u117 117) u127 127),Z1712,Z1712⟩,⟨(R (R Z2689 u36 36) u56 56),Z6737,(R (R Z2689 u36 36) u56 56),(R (R Z2689 u36 36) u56 56)⟩,Z3835⟩,⟨⟨(R u7 Z710 7),Z5262,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1957,Z6046,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7039,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4404⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4814 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1079,Z5601,Z1079,Z1079⟩,⟨Z2255,Z6356,Z2255,Z2255⟩,⟨Z3385,(R Z7768 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z288,(R (R (R Z4988 u14 14) u56 56) u120 120),Z288,Z288⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5734 u117 117),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u121 Z2535 121),(R Z6550 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3645⟩,⟨⟨Z473,(R (R (R Z5134 u36 36) u84 84) u117 117),Z473,Z473⟩,⟨Z1754,(R Z5858 u117 117),Z1754,Z1754⟩,⟨Z2740,(R Z6802 u108 108),Z2740,Z2740⟩,Z3877⟩,⟨⟨(R u1 Z814 1),Z5293,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1996 7),Z6100,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7099,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R (R Z4502 u36 36) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4856 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1125,(R Z5639 u117 117),Z1125,Z1125⟩,⟨Z2319,Z6404,Z2319,Z2319⟩,Z3445⟩,⟨⟨(R u71 Z320 71),(R Z5016 u14 14),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u31 (R u27 Z1554 27) 31),Z5762,(R u31 (R u27 Z1554 27) 31),(R u31 (R u27 Z1554 27) 31)⟩,⟨Z2602,(R Z6632 u99 99),Z2602,Z2602⟩,Z3725⟩,⟨⟨(R Z540 u91 91),(R Z5173 u84 84),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1863,Z5964,Z1863,Z1863⟩,⟨Z2836,(R Z6856 u99 99),Z2836,Z2836⟩,(R Z4100 u14 14)⟩,⟨⟨(R u26 Z875 26),Z5511,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z2067,Z6180,Z2067,Z2067⟩,⟨(R u62 Z3181 62),(R (R Z7325 u77 77) u99 99),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4628⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4900 u117 117) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5668 u36 36) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2423 u43 43),Z6442,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3509⟩,⟨⟨(R u7 Z337 7),(R Z5049 u14 14),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1653 u80 80) u95 95),(R Z5784 u117 117),(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩,⟨Z2644,Z6680,Z2644,Z2644⟩,Z3778⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z5227,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1919,(R Z6004 u99 99),Z1919,Z1919⟩,⟨(R u121 Z2949 121),(R Z6894 u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4226⟩,⟨⟨Z940,Z5536,Z940,Z940⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6248 u77 77),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3302 126),Z7499,(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4707 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4751 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1044,(R (R Z5578 u56 56) u120 120),Z1044,Z1044⟩,⟨(R (R Z2185 u108 108) u110 110),(R (R Z6322 u80 80) u99 99),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3353,(R Z7594 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4967 u14 14) u36 36),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5711,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),Z6514,(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,Z3574⟩,⟨⟨(R u65 Z415 65),(R (R Z5111 u84 84) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1735 u36 36),Z5838,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2706,(R Z6754 u28 28),Z2706,Z2706⟩,Z3859⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z5267 u127 127),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R Z1974 u110 110),Z6056,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3019 57),(R Z7068 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4420 u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1103,Z5609,Z1103,Z1103⟩,⟨(R (R Z2264 u36 36) u43 43),(R Z6364 u28 28),(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,Z3412⟩,⟨⟨Z294,(R (R Z4995 u14 14) u36 36),Z294,Z294⟩,⟨Z1447,(R Z5739 u117 117),Z1447,Z1447⟩,⟨(R u121 Z2548 121),(R Z6560 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3663⟩,⟨⟨Z484,(R (R Z5147 u84 84) u127 127),Z484,Z484⟩,⟨Z1758,(R Z5862 u127 127),Z1758,Z1758⟩,⟨Z2772,(R Z6808 u28 28),Z2772,Z2772⟩,Z3881⟩,⟨⟨(R Z833 u25 25),(R Z5299 u117 117),(R Z833 u25 25),(R Z833 u25 25)⟩,⟨(R u71 Z2013 71),Z6126,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3115,Z7150,Z3115,Z3115⟩,(R (R Z4543 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4862,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,(R (R Z5644 u56 56) u120 120),Z1129,Z1129⟩,⟨(R (R Z2345 u77 77) u110 110),(R Z6412 u28 28),(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,Z3470⟩,⟨⟨(R u71 Z325 71),(R Z5029 u14 14),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u31 Z1563 31),Z5768,(R u31 Z1563 31),(R u31 Z1563 31)⟩,⟨Z2611,(R Z6644 u99 99),Z2611,Z2611⟩,Z3735⟩,⟨⟨Z550,(R (R (R Z5180 u56 56) u84 84) u120 120),Z550,Z550⟩,⟨(R (R Z1868 u99 99) u108 108),Z5974,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R Z2850 u56 56),(R Z6868 u99 99),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R (R Z4112 u14 14) u56 56) u120 120)⟩,⟨⟨(R u26 Z882 26),(R (R Z5518 u56 56) u120 120),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z2080 u120 120),(R Z6194 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3197 126),(R Z7409 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4664 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4908 u14 14) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5685 u36 36),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2431,Z6450,Z2431,Z2431⟩,Z3519⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5053 u14 14) u117 117) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1658 u80 80),(R Z5788 u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2657,(R Z6698 u108 108),Z2657,Z2657⟩,Z3784⟩,⟨⟨(R Z620 u14 14),Z5237,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1923 u117 117),Z6012,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2953 121),Z6898,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4239 u117 117)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z5541 u127 127),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u121 Z2128 121),(R (R Z6268 u77 77) u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3317,(R Z7528 u28 28),Z3317,Z3317⟩,(R Z4716 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4772 u36 36),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1051,(R (R Z5584 u56 56) u120 120),Z1051,Z1051⟩,⟨(R u107 Z2234 107),(R Z6332 u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3372,(R (R Z7693 u28 28) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4976 u14 14) u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z5716 u127 127),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2507,Z6526,Z2507,Z2507⟩,Z3613⟩,⟨⟨(R u65 Z428 65),(R Z5117 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1741,(R Z5846 u127 127),Z1741,Z1741⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6783 u28 28) u80 80),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3863⟩,⟨⟨(R u71 Z749 71),(R Z5273 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1981 7),(R Z6076 u99 99),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 (R u27 Z3031 27) 57),Z7084,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩,Z4448⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4841 u36 36),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1112,Z5625,Z1112,Z1112⟩,⟨Z2299,Z6378,Z2299,Z2299⟩,Z3420⟩,⟨⟨Z298,(R Z5005 u14 14),Z298,Z298⟩,⟨(R Z1498 u77 77),(R Z5746 u127 127),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R Z2581 u58 58),(R Z6604 u99 99),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3691⟩,⟨⟨(R Z490 u90 90),(R (R (R Z5154 u56 56) u84 84) u120 120),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1787 u36 36) u43 43),(R (R (R Z5869 u56 56) u117 117) u120 120),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R u62 Z2789 62),Z6816,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3984⟩,⟨⟨(R u65 Z847 65),(R (R Z5304 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z2024 u99 99),Z6152,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R Z3123 u108 108),(R (R Z7198 u80 80) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩,Z4566⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4880 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1139 7),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u62 Z2354 62),(R Z6424 u99 99),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3477⟩,⟨⟨(R u71 Z329 71),(R Z5036 u14 14),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u31 Z1569 31),(R Z5773 u127 127),(R u31 Z1569 31),(R u31 Z1569 31)⟩,⟨Z2620,Z6656,Z2620,Z2620⟩,Z3754⟩,⟨⟨Z557,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z557,Z557⟩,⟨Z1879,Z5984,Z1879,Z1879⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6885 u77 77),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R (R Z4142 u36 36) u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5524 u36 36),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2091 57),(R Z6220 u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3203 126),(R Z7432 u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R Z4683 u56 56) u120 120)⟩⟩,⟨⟨⟨Z162,(R (R Z4915 u14 14) u84 84),Z162,Z162⟩,⟨Z1193,(R (R Z5694 u36 36) u117 117),Z1193,Z1193⟩,⟨(R u107 Z2440 107),Z6476,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3545⟩,⟨⟨(R u71 Z361 71),(R Z5059 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u1 Z1668 1),Z5821,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2663 u99 99),Z6710,(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3801⟩,⟨⟨Z695,(R Z5250 u36 36),Z695,Z695⟩,⟨Z1929,Z6022,Z1929,Z1929⟩,⟨(R u121 Z2957 121),(R Z6938 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4244 u56 56) u120 120)⟩,⟨⟨Z973,(R Z5550 u127 127),Z973,Z973⟩,⟨Z2143,(R Z6284 u77 77),Z2143,Z2143⟩,⟨Z3322,Z7544,Z3322,Z3322⟩,(R (R Z4724 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4778,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1074 u117 117),(R (R (R Z5595 u36 36) u56 56) u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),(R Z6348 u80 80),(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,⟨Z3378,(R (R Z7755 u28 28) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R Z268 u14 14),(R Z4981 u14 14),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u31 (R u27 Z1359 27) 31),(R (R Z5729 u56 56) u120 120),(R u31 (R u27 Z1359 27) 31),(R u31 (R u27 Z1359 27) 31)⟩,⟨(R u57 Z2516 57),(R Z6538 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3635⟩,⟨⟨(R u26 Z456 26),(R (R Z5123 u84 84) u117 117),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1749,(R (R Z5850 u56 56) u120 120),Z1749,Z1749⟩,⟨Z2725,Z6793,Z2725,Z2725⟩,Z3873⟩,⟨⟨(R Z782 u14 14),(R Z5288 u117 117),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u7 Z1990 7),(R Z6086 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7090,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R (R Z4460 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4848 u36 36) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1119,Z5632,Z1119,Z1119⟩,⟨Z2310,(R Z6386 u108 108),Z2310,Z2310⟩,Z3427⟩,⟨⟨(R u7 Z315 7),(R Z5010 u14 14),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u126 Z1536 126),(R (R Z5750 u56 56) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2586 u58 58),Z6624,(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3708⟩,⟨⟨(R u27 Z499 27),(R (R Z5168 u84 84) u117 117),(R u27 Z499 27),(R u27 Z499 27)⟩,⟨(R Z1791 u43 43),Z5947,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 Z2816 126),(R Z6835 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4036 u117 117)⟩,⟨⟨(R u65 Z854 65),(R (R Z5310 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z2055 u36 36) u56 56),Z6168,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7270,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4890 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5656 u36 36),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u62 Z2365 62),Z6432,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3501⟩,⟨⟨(R u71 Z333 71),(R Z5042 u14 14),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1606,(R Z5778 u127 127),Z1606,Z1606⟩,⟨Z2635,Z6666,Z2635,Z2635⟩,Z3762⟩,⟨⟨Z574,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z574,Z574⟩,⟨Z1894,(R Z5992 u28 28),Z1894,Z1894⟩,⟨(R u57 Z2939 57),Z6889,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4178 u56 56) u84 84) u120 120)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5530 u36 36),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6232,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7466 u80 80),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,(R (R Z4698 u56 56) u120 120)⟩⟩,⟨⟨⟨Z182,(R Z4923 u14 14),Z182,Z182⟩,⟨(R Z1206 u56 56),(R (R (R Z5699 u36 36) u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2461,(R Z6494 u28 28),Z2461,Z2461⟩,Z3550⟩,⟨⟨(R u71 Z367 71),(R Z5065 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u65 Z1695 65),(R (R Z5829 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2668,Z6731,Z2668,Z2668⟩,Z3821⟩,⟨⟨(R (R Z703 u77 77) u110 110),(R (R Z5257 u36 36) u127 127),(R (R Z703 u77 77) u110 110),(R (R Z703 u77 77) u110 110)⟩,⟨Z1950,Z6032,Z1950,Z1950⟩,⟨(R u121 Z2961 121),(R Z7009 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4390⟩,⟨⟨Z980,(R (R Z5563 u56 56) u120 120),Z980,Z980⟩,⟨Z2151,(R Z6296 u80 80),Z2151,Z2151⟩,⟨Z3327,(R Z7578 u28 28),Z3327,Z3327⟩,(R Z4730 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4746 u14 14),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z992 u28 28),(R (R Z5574 u56 56) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z2162 u58 58),(R (R Z6310 u28 28) u80 80),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3341,(R Z7591 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z191 u84 84),(R (R (R Z4934 u14 14) u56 56) u120 120),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5707 u36 36) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2477 u64 64),(R Z6508 u99 99),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3569⟩,⟨⟨(R u1 Z392 1),(R Z5071 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1729,(R (R Z5835 u56 56) u120 120),Z1729,Z1729⟩,⟨Z2694,(R Z6744 u108 108),Z2694,Z2694⟩,Z3837⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z5264 u117 117),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1963,Z6048,Z1963,Z1963⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7040,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4412 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4815,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1082,Z5602,Z1082,Z1082⟩,⟨Z2258,Z6358,Z2258,Z2258⟩,⟨Z3386,Z7841,Z3386,Z3386⟩⟩,⟨⟨Z290,(R (R Z4990 u14 14) u127 127),Z290,Z290⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5735 u56 56) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u121 Z2541 121),(R Z6552 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3647⟩,⟨⟨Z477,(R (R (R (R Z5135 u36 36) u56 56) u84 84) u120 120),Z477,Z477⟩,⟨Z1755,(R (R Z5859 u117 117) u127 127),Z1755,Z1755⟩,⟨Z2741,Z6804,Z2741,Z2741⟩,Z3878⟩,⟨⟨(R u1 Z817 1),(R Z5294 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1997 7),Z6114,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7100 u99 99),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R Z4506 u36 36)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4857,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1126,(R (R Z5640 u56 56) u120 120),Z1126,Z1126⟩,⟨Z2320,Z6406,Z2320,Z2320⟩,Z3446⟩,⟨⟨(R u71 Z321 71),(R (R Z5017 u14 14) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u31 Z1557 31),(R Z5764 u117 117),(R u31 Z1557 31),(R u31 Z1557 31)⟩,⟨Z2607,(R Z6636 u99 99),Z2607,Z2607⟩,Z3729⟩,⟨⟨Z546,(R (R (R Z5175 u56 56) u84 84) u120 120),Z546,Z546⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5968 u77 77),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2838,Z6857,Z2838,Z2838⟩,(R Z4104 u14 14)⟩,⟨⟨Z877,Z5513,Z877,Z877⟩,⟨Z2074,Z6184,Z2074,Z2074⟩,⟨(R u62 Z3191 62),(R Z7326 u77 77),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4634 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4901 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5669 u36 36) u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2427 u43 43),Z6444,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3512⟩,⟨⟨(R u7 Z338 7),(R (R Z5050 u14 14) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1655 u80 80) u95 95),(R (R Z5785 u117 117) u127 127),(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,⟨Z2646,Z6682,Z2646,Z2646⟩,Z3780⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z5231 u117 117),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R Z1920 u117 117),Z6006,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2950 121),Z6895,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4228⟩,⟨⟨Z956,Z5537,Z956,Z956⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6252 u77 77),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3303 126),(R Z7512 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z4708 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4762 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1046,(R Z5580 u127 127),Z1046,Z1046⟩,⟨(R Z2187 u110 110),(R (R Z6324 u80 80) u99 99),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3355,(R Z7595 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4968 u14 14),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1279 121),(R Z5713 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),Z6516,(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,Z3579⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1736 u36 36),(R (R Z5840 u56 56) u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2713 u120 120),Z6758,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3860⟩,⟨⟨(R u7 Z720 7),Z5269,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1975 u110 110),Z6058,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3020 57),(R Z7069 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4421 u36 36)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4831,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,Z5610,Z1105,Z1105⟩,⟨(R (R Z2267 u36 36) u43 43),Z6370,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,Z3413⟩,⟨⟨Z295,(R (R (R (R Z4999 u14 14) u36 36) u56 56) u120 120),Z295,Z295⟩,⟨(R u31 Z1461 31),(R (R Z5740 u56 56) u120 120),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R Z2556 u117 117),(R Z6562 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3670⟩,⟨⟨(R Z487 u90 90),(R Z5150 u84 84),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1760,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1760,Z1760⟩,⟨(R u62 Z2777 62),(R Z6811 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3882⟩,⟨⟨(R u65 Z840 65),(R (R Z5300 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2018 71),(R Z6130 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3118 u108 108),Z7172,(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R (R Z4544 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4864 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2346 u77 77) u110 110),Z6418,(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,Z3471⟩,⟨⟨(R u71 Z326 71),(R Z5030 u14 14),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u31 (R u27 Z1564 27) 31),Z5769,(R u31 (R u27 Z1564 27) 31),(R u31 (R u27 Z1564 27) 31)⟩,⟨Z2612,(R Z6646 u99 99),Z2612,Z2612⟩,Z3737⟩,⟨⟨Z551,(R Z5181 u84 84),Z551,Z551⟩,⟨(R (R Z1869 u99 99) u108 108),Z5976,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6872,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R Z4116 u14 14)⟩,⟨⟨Z887,Z5519,Z887,Z887⟩,⟨(R Z2081 u120 120),(R Z6208 u99 99),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3199 126),(R (R Z7413 u28 28) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4674⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4910 u14 14) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1177 u95 95),(R (R Z5686 u36 36) u127 127),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u107 Z2432 107),Z6452,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3521⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5054 u14 14) u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1659,Z5817,Z1659,Z1659⟩,⟨(R Z2660 u99 99),(R Z6700 u108 108),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3786⟩,⟨⟨(R Z621 u14 14),Z5240,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1924,(R Z6014 u108 108),Z1924,Z1924⟩,⟨(R u121 Z2954 121),Z6899,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4241 u56 56) u120 120)⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z5544,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2136,(R Z6272 u77 77),Z2136,Z2136⟩,⟨Z3318,(R Z7529 u28 28),Z3318,Z3318⟩,(R (R Z4718 u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4774,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1054,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1054,Z1054⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R Z6336 u80 80) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,⟨Z3373,(R Z7694 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4978 u14 14) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5725,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u57 Z2509 57),Z6528,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3620⟩,⟨⟨(R Z436 u77 77),(R Z5120 u84 84),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1743,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1743,Z1743⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6785 u80 80),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3864⟩,⟨⟨(R Z779 u14 14),(R (R Z5274 u56 56) u120 120),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u7 Z1984 7),Z6078,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 (R u27 Z3033 27) 57),Z7087,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩,Z4452⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4843 u36 36),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,Z5626,Z1114,Z1114⟩,⟨Z2300,Z6380,Z2300,Z2300⟩,Z3422⟩,⟨⟨(R u7 Z304 7),(R Z5006 u14 14),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1499 u77 77) u95 95),(R (R (R Z5747 u56 56) u117 117) u120 120),(R (R Z1499 u77 77) u95 95),(R (R Z1499 u77 77) u95 95)⟩,⟨(R Z2582 u58 58),Z6612,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3692⟩,⟨⟨(R Z491 u90 90),(R Z5155 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1788 u36 36),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u62 Z2790 62),Z6817,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3997⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2030,(R Z6156 u108 108),Z2030,Z2030⟩,⟨Z3124,(R Z7217 u28 28),Z3124,Z3124⟩,Z4568⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4882 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),(R Z5652 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u62 Z2356 62),Z6426,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3491⟩,⟨⟨(R u71 Z330 71),(R Z5037 u14 14),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u31 (R u27 Z1571 27) 31),(R Z5775 u117 117),(R u31 (R u27 Z1571 27) 31),(R u31 (R u27 Z1571 27) 31)⟩,⟨Z2623,(R Z6658 u108 108),Z2623,Z2623⟩,Z3756⟩,⟨⟨Z559,(R (R Z5188 u84 84) u117 117),Z559,Z559⟩,⟨Z1885,Z5986,Z1885,Z1885⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6886 u80 80),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4150 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5525 u36 36),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z2093 57),Z6224,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3204 126),(R Z7436 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4684 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z4917 u14 14) u84 84) u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1199,(R (R (R Z5695 u36 36) u56 56) u120 120),Z1199,Z1199⟩,⟨(R Z2451 u127 127),Z6484,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3546⟩,⟨⟨(R u71 Z363 71),(R Z5060 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u1 Z1672 1),(R Z5822 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2664 u99 99),Z6712,(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3803⟩,⟨⟨(R (R (R Z700 u77 77) u80 80) u110 110),(R Z5251 u36 36),(R (R (R Z700 u77 77) u80 80) u110 110),(R (R (R Z700 u77 77) u80 80) u110 110)⟩,⟨Z1931,Z6026,Z1931,Z1931⟩,⟨(R u121 Z2958 121),(R Z6944 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4246⟩,⟨⟨Z974,Z5559,Z974,Z974⟩,⟨Z2145,(R Z6288 u77 77),Z2145,Z2145⟩,⟨Z3323,(R Z7568 u28 28),Z3323,Z3323⟩,(R (R (R Z4726 u56 56) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4780 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1075 u117 117),(R (R Z5597 u36 36) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),Z6350,(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,⟨Z3380,(R Z7758 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z269 u14 14),(R Z4983 u14 14),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u31 (R u27 Z1360 27) 31),(R Z5731 u127 127),(R u31 (R u27 Z1360 27) 31),(R u31 (R u27 Z1360 27) 31)⟩,⟨(R u57 Z2518 57),(R (R Z6542 u28 28) u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3641⟩,⟨⟨(R u26 Z460 26),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1750,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1750,Z1750⟩,⟨Z2731,Z6795,Z2731,Z2731⟩,Z3874⟩,⟨⟨Z783,(R (R Z5289 u56 56) u120 120),Z783,Z783⟩,⟨(R u7 Z1992 7),Z6092,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,(R Z7091 u108 108),Z3071,Z3071⟩,Z4464⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4849,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1121,(R Z5634 u117 117),Z1121,Z1121⟩,⟨Z2313,Z6392,Z2313,Z2313⟩,Z3430⟩,⟨⟨(R u7 Z316 7),(R (R Z5011 u14 14) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u126 Z1541 126),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2590,Z6626,Z2590,Z2590⟩,Z3710⟩,⟨⟨(R Z515 u43 43),(R (R (R Z5169 u56 56) u84 84) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1856,Z5954,Z1856,Z1856⟩,⟨(R u126 Z2818 126),Z6837,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4038 u56 56) u120 120)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z2056 u36 36) u56 56),(R Z6172 u77 77),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7312 u77 77),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4586 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4891 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1148 7),(R (R (R Z5660 u36 36) u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2401,(R Z6434 u108 108),Z2401,Z2401⟩,Z3503⟩,⟨⟨Z334,(R (R (R Z5044 u14 14) u56 56) u120 120),Z334,Z334⟩,⟨(R u31 Z1614 31),(R (R Z5780 u56 56) u120 120),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2637,Z6670,Z2637,Z2637⟩,Z3763⟩,⟨⟨Z575,Z5222,Z575,Z575⟩,⟨Z1897,Z5998,Z1897,Z1897⟩,⟨(R u57 Z2940 57),Z6890,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨Z917,(R (R Z5531 u36 36) u127 127),Z917,Z917⟩,⟨(R u121 Z2115 121),(R (R Z6236 u77 77) u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u31 Z3229 31),Z7490,(R u31 Z3229 31),(R u31 Z3229 31)⟩,(R (R Z4699 u56 56) u120 120)⟩⟩,⟨⟨⟨Z185,(R Z4924 u14 14),Z185,Z185⟩,⟨(R Z1207 u56 56),(R (R (R (R Z5702 u36 36) u56 56) u117 117) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2463,(R Z6496 u28 28),Z2463,Z2463⟩,Z3563⟩,⟨⟨(R u71 Z370 71),(R Z5066 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u65 Z1703 65),(R Z5831 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2670,(R Z6733 u80 80),Z2670,Z2670⟩,Z3823⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z5258,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1951,Z6036,Z1951,Z1951⟩,⟨(R u121 Z2962 121),Z7010,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4392⟩,⟨⟨Z982,(R Z5565 u127 127),Z982,Z982⟩,⟨Z2154,(R Z6300 u80 80),Z2154,Z2154⟩,⟨Z3328,(R Z7584 u108 108),Z3328,Z3328⟩,(R (R Z4733 u14 14) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4748 u14 14) u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z994 u28 28),Z5575,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2171,(R (R Z6312 u28 28) u80 80),Z2171,Z2171⟩,⟨Z3351,(R Z7592 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z192 u84 84),(R Z4935 u14 14),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5709,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2488,Z6510,Z2488,Z2488⟩,Z3570⟩,⟨⟨(R u1 Z396 1),(R (R Z5072 u84 84) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1732,(R (R (R Z5836 u56 56) u120 120) u127 127),Z1732,Z1732⟩,⟨Z2695,(R Z6749 u80 80),Z2695,Z2695⟩,Z3854⟩,⟨⟨(R u7 Z714 7),(R (R Z5265 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1966,Z6050,Z1966,Z1966⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7049 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4416⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4818,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1088,Z5603,Z1088,Z1088⟩,⟨Z2261,Z6360,Z2261,Z2261⟩,Z3388⟩,⟨⟨Z291,(R (R Z4991 u14 14) u36 36),Z291,Z291⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z5736,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u121 Z2542 121),(R (R Z6554 u28 28) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3649⟩,⟨⟨Z479,(R (R (R Z5145 u56 56) u84 84) u120 120),Z479,Z479⟩,⟨Z1756,(R (R Z5860 u56 56) u120 120),Z1756,Z1756⟩,⟨Z2744,Z6806,Z2744,Z2744⟩,Z3879⟩,⟨⟨(R u1 Z823 1),(R (R Z5295 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2007 71),Z6116,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3102,Z7102,Z3102,Z3102⟩,Z4530⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1127,Z5641,Z1127,Z1127⟩,⟨Z2332,Z6408,Z2332,Z2332⟩,Z3447⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5018 u14 14) u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u31 (R u27 Z1558 27) 31),(R (R Z5765 u56 56) u120 120),(R u31 (R u27 Z1558 27) 31),(R u31 (R u27 Z1558 27) 31)⟩,⟨Z2608,(R (R Z6638 u99 99) u108 108),Z2608,Z2608⟩,Z3732⟩,⟨⟨Z547,(R (R Z5177 u84 84) u127 127),Z547,Z547⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5970 u80 80),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2839,Z6861,Z2839,Z2839⟩,(R (R (R Z4109 u14 14) u56 56) u120 120)⟩,⟨⟨(R u26 Z879 26),Z5514,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z2078,Z6188,Z2078,Z2078⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7329 u77 77),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,(R (R Z4640 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4902 u56 56) u120 120) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5671 u36 36) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2428 107),Z6446,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3515⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z5051 u14 14) u56 56) u117 117) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1656 u80 80) u95 95),(R (R Z5786 u56 56) u120 120),(R (R Z1656 u80 80) u95 95),(R (R Z1656 u80 80) u95 95)⟩,⟨Z2648,Z6688,Z2648,Z2648⟩,Z3782⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z5232 u56 56) u120 120),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R Z1921 u117 117),Z6008,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2951 121),Z6896,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4237 u117 117)⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z5538 u117 117),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z6256 u28 28) u77 77),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3306 126),(R Z7518 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R (R (R Z4712 u56 56) u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1047,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1047,Z1047⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z6326 u80 80),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3357,(R Z7596 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4971 u14 14),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1280 121),(R (R Z5714 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6518 u108 108),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3609⟩,⟨⟨(R u65 Z422 65),(R (R Z5114 u84 84) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1739,(R (R Z5844 u56 56) u120 120),Z1739,Z1739⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6760 u108 108),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3861⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z5270,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R Z1976 u110 110),Z6060,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 (R u27 Z3022 27) 57),(R (R Z7078 u80 80) u108 108),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩,Z4440⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4835 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1106,(R (R Z5614 u56 56) u120 120),Z1106,Z1106⟩,⟨Z2295,(R Z6374 u99 99),Z2295,Z2295⟩,Z3415⟩,⟨⟨Z296,(R Z5002 u14 14),Z296,Z296⟩,⟨(R (R Z1496 u77 77) u95 95),Z5741,(R (R Z1496 u77 77) u95 95),(R (R Z1496 u77 77) u95 95)⟩,⟨Z2560,(R Z6566 u28 28),Z2560,Z2560⟩,Z3677⟩,⟨⟨Z488,(R Z5151 u84 84),Z488,Z488⟩,⟨Z1762,(R (R Z5866 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u62 Z2780 62),Z6812,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3883⟩,⟨⟨(R u65 Z843 65),Z5301,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2019 71),(R Z6132 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3120 u108 108),(R Z7185 u77 77),(R Z3120 u108 108),(R Z3120 u108 108)⟩,Z4546⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4865 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1135 7),(R (R Z5649 u117 117) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2347 u77 77),Z6420,(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3472⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5033 u14 14) u56 56) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u31 (R u27 Z1566 27) 31),(R (R Z5771 u56 56) u120 120),(R u31 (R u27 Z1566 27) 31),(R u31 (R u27 Z1566 27) 31)⟩,⟨Z2613,(R Z6648 u99 99),Z2613,Z2613⟩,Z3739⟩,⟨⟨Z553,(R (R Z5182 u84 84) u127 127),Z553,Z553⟩,⟨Z1871,Z5978,Z1871,Z1871⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6883,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R (R Z4118 u14 14) u127 127)⟩,⟨⟨Z897,(R Z5520 u127 127),Z897,Z897⟩,⟨Z2083,Z6212,Z2083,Z2083⟩,⟨(R u126 Z3200 126),(R (R Z7419 u80 80) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4676⟩⟩,⟨⟨⟨Z141,(R (R Z4911 u14 14) u84 84),Z141,Z141⟩,⟨Z1182,(R (R (R Z5690 u36 36) u56 56) u120 120),Z1182,Z1182⟩,⟨(R u107 Z2434 107),(R Z6468 u99 99),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3524⟩,⟨⟨(R u7 Z343 7),(R (R (R (R Z5055 u14 14) u56 56) u120 120) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u1 Z1663 1),(R Z5819 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2661,Z6704,Z2661,Z2661⟩,Z3789⟩,⟨⟨(R Z623 u14 14),(R Z5243 u117 117),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1925,(R Z6016 u108 108),Z1925,Z1925⟩,⟨(R u121 Z2955 121),Z6900,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4242 u56 56) u120 120)⟩,⟨⟨(R Z969 u91 91),(R (R Z5548 u56 56) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2140,(R Z6276 u77 77),Z2140,Z2140⟩,⟨Z3319,(R Z7539 u99 99),Z3319,Z3319⟩,(R (R Z4722 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4776,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1072 u117 117),(R Z5586 u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),(R Z6340 u80 80),(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,⟨Z3375,(R Z7695 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4979 u14 14) u36 36),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5726,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2512 57),Z6530,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3632⟩,⟨⟨Z440,(R Z5121 u84 84),Z440,Z440⟩,⟨Z1744,(R Z5848 u117 117),Z1744,Z1744⟩,⟨Z2722,(R (R Z6789 u80 80) u108 108),Z2722,Z2722⟩,Z3866⟩,⟨⟨(R Z780 u14 14),(R Z5276 u127 127),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u7 Z1986 7),Z6080,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),(R Z7088 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4458 u56 56) u120 120)⟩⟩,⟨⟨⟨Z35,(R (R Z4845 u36 36) u117 117),Z35,Z35⟩,⟨Z1115,(R (R Z5629 u56 56) u120 120),Z1115,Z1115⟩,⟨Z2304,Z6382,Z2304,Z2304⟩,Z3424⟩,⟨⟨(R u7 Z305 7),(R Z5007 u14 14),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u126 Z1530 126),(R Z5748 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2584 u58 58),(R Z6614 u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3703⟩,⟨⟨(R Z492 u90 90),(R (R Z5156 u84 84) u127 127),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R Z1789 u36 36) u43 43),(R (R Z5871 u117 117) u127 127),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R u62 Z2792 62),(R Z6822 u99 99),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4028⟩,⟨⟨(R u65 Z851 65),(R Z5308 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2052 u36 36),Z6162,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7223 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4570⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4883,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5653 u36 36),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u62 Z2360 62),Z6428,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3498⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5039 u14 14) u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u31 (R u27 Z1572 27) 31),(R (R Z5776 u56 56) u120 120),(R u31 (R u27 Z1572 27) 31),(R u31 (R u27 Z1572 27) 31)⟩,⟨Z2632,(R Z6660 u108 108),Z2632,Z2632⟩,Z3759⟩,⟨⟨Z561,(R (R (R Z5189 u84 84) u117 117) u127 127),Z561,Z561⟩,⟨Z1888,Z5988,Z1888,Z1888⟩,⟨(R (R Z2877 u117 117) u127 127),Z6887,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4172 u84 84)⟩,⟨⟨(R Z913 u84 84),(R Z5527 u36 36),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2102 57),Z6226,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3206 126),(R Z7442 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4686⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R (R Z4918 u14 14) u56 56) u84 84) u120 120),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1203,(R Z5696 u36 36),Z1203,Z1203⟩,⟨Z2454,Z6486,Z2454,Z2454⟩,Z3547⟩,⟨⟨(R u71 Z364 71),(R (R Z5061 u36 36) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1692 65),(R Z5824 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2665 u99 99),Z6713,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3805⟩,⟨⟨(R (R (R Z701 u77 77) u80 80) u110 110),(R (R Z5254 u36 36) u117 117),(R (R (R Z701 u77 77) u80 80) u110 110),(R (R (R Z701 u77 77) u80 80) u110 110)⟩,⟨Z1937,Z6028,Z1937,Z1937⟩,⟨(R u121 Z2959 121),Z6957,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4369⟩,⟨⟨Z976,Z5561,Z976,Z976⟩,⟨Z2147,(R Z6292 u77 77),Z2147,Z2147⟩,⟨Z3325,Z7572,Z3325,Z3325⟩,(R (R (R Z4727 u56 56) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4781 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,Z5598,Z1076,Z1076⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6352,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3382,(R (R Z7765 u28 28) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z270,(R Z4984 u14 14),Z270,Z270⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),Z5732,(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,⟨(R u57 Z2524 57),(R (R Z6544 u28 28) u99 99),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3642⟩,⟨⟨(R Z462 u14 14),(R (R Z5132 u36 36) u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1752,(R (R Z5854 u56 56) u120 120),Z1752,Z1752⟩,⟨Z2732,(R Z6796 u28 28),Z2732,Z2732⟩,Z3875⟩,⟨⟨(R Z784 u14 14),(R Z5291 u127 127),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u7 Z1993 7),Z6094,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7096,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4852,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1123,(R (R Z5635 u56 56) u120 120),Z1123,Z1123⟩,⟨Z2316,Z6394,Z2316,Z2316⟩,Z3441⟩,⟨⟨(R u7 Z317 7),(R Z5014 u14 14),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u126 Z1542 126),(R Z5752 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2596,Z6628,Z2596,Z2596⟩,Z3713⟩,⟨⟨(R u107 Z523 107),(R (R Z5171 u84 84) u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1857,Z5956,Z1857,Z1857⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6844 u28 28) u108 108),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R (R Z4052 u14 14) u84 84)⟩,⟨⟨Z864,(R Z5509 u36 36),Z864,Z864⟩,⟨Z2057,(R Z6176 u80 80),Z2057,Z2057⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7320 u77 77),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4624⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4895 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5664 u36 36),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2404,(R Z6436 u108 108),Z2404,Z2404⟩,Z3505⟩,⟨⟨(R u7 Z335 7),(R Z5045 u14 14),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1643,Z5781,Z1643,Z1643⟩,⟨Z2640,Z6672,Z2640,Z2640⟩,Z3775⟩,⟨⟨Z580,Z5224,Z580,Z580⟩,⟨Z1899,Z6000,Z1899,Z1899⟩,⟨(R u57 Z2945 57),(R Z6891 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4184 u84 84)⟩,⟨⟨(R u27 Z926 27),Z5532,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u121 Z2117 121),(R Z6240 u77 77),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u31 Z3231 31),(R Z7491 u28 28),(R u31 Z3231 31),(R u31 Z3231 31)⟩,(R (R Z4700 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4926 u14 14),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1210,(R (R Z5703 u36 36) u117 117),Z1210,Z1210⟩,⟨Z2467,Z6502,Z2467,Z2467⟩,Z3564⟩,⟨⟨(R Z386 u80 80),(R Z5067 u84 84),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u65 Z1704 65),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2675,Z6734,Z2675,Z2675⟩,Z3830⟩,⟨⟨Z705,Z5260,Z705,Z705⟩,⟨Z1953,(R Z6040 u77 77),Z1953,Z1953⟩,⟨(R u121 Z2963 121),Z7014,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4393⟩,⟨⟨Z983,Z5566,Z983,Z983⟩,⟨(R Z2157 u58 58),(R Z6304 u80 80),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3333,Z7586,Z3333,Z3333⟩,(R (R Z4739 u14 14) u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27881 ok27881)
