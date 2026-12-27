import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s35787 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3383707) (lf 6125039689778361270292) (lf 90117)) (node (lf 11476942986) (lf 12885934144) (lf 1044936280029069354) (lf 11476942986)) (node (lf 1695823) (lf 1035937872303685690) (lf 1695823) (lf 1695823)) (node (lf 1007667) (lf 138001461477438) (lf 1007667) (lf 1007667))) (node (node (lf 24740957888517) (lf 116557561364508) (lf 7453178242589612261398) (lf 24740957888517)) (node (lf 29140480991253) (lf 119852807700508) (lf 1044949475913433156) (lf 29140480991253)) (node (lf 135254830104726) (lf 9150539935839179931724) (lf 135254830104726) (lf 135254830104726)) (node (lf 1941725) (lf 1044916484389896200) (lf 1941725) (lf 1941725))) (node (node (lf 1252017190627065862) (lf 7114014727) (lf 7453277323980437848090) (lf 1252017190627065862)) (node (lf 12819284126) (lf 900814491930394668) (lf 12819284126) (lf 12819284126)) (node (lf 123710025212065) (lf 138003205521416) (lf 123710025212065) (lf 123710025212065)) (node (lf 3440925) (lf 12348604424) (lf 3440925) (lf 3440925))) (node (node (lf 10625756967207516225552) (lf 426012) (lf 8560054952304818077732) (lf 10625756967207516225552)) (node (lf 12027736546106405347334) (lf 119853881704500) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8121032777) (lf 1130525562596212762) (lf 8121032777) (lf 8121032777)) (node (lf 3457357) (lf 936833394283855884) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1204359) (lf 1105972) (lf 8560027921910960783380) (lf 1204359)) (node (lf 103915460059301) (lf 126458065109076) (lf 7453367408067613327408) (lf 103915460059301)) (node (lf 114912791199944) (lf 119853881704506) (lf 114912791199944) (lf 114912791199944)) (node (lf 991349) (lf 138001863196740) (lf 991349) (lf 991349))) (node (node (lf 647185) (lf 9329164316) (lf 936839992024809494) (lf 647185)) (node (lf 101717107957911) (lf 954873077803057180) (lf 101717107957911) (lf 101717107957911)) (node (lf 1117015867454554312) (lf 8486511196778003169364) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162371) (lf 101165404733448) (lf 3162371) (lf 3162371))) (node (node (lf 85232590831888008332066826) (lf 1116998269764829248) (lf 8191264180520473935898) (lf 85232590831888008332066826)) (node (lf 106115288670369) (lf 1035922479409578028) (lf 106115288670369) (lf 106115288670369)) (node (lf 9445746397716005126304) (lf 1130514566540247052) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3309867) (lf 111055641034760) (lf 3309867) (lf 3309867))) (node (node (lf 11476967587) (lf 109962706092076) (lf 114360215715876) (lf 11476967587)) (node (lf 128107668971721) (lf 1116992771199549494) (lf 128107668971721) (lf 128107668971721)) (node (lf 109412288176133265261412394) (lf 1130496975964553252) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3211615) (lf 7969732107153134878732) (lf 3211615) (lf 3211615)))) (node (node (node (lf 2483134469) (lf 14228217940) (lf 7453277320681902964756) (lf 2483134469)) (node (lf 3288719403) (lf 16643981418) (lf 909831590682116158) (lf 3288719403)) (node (lf 1728659) (lf 918839884214009920) (lf 1728659) (lf 1728659)) (node (lf 2039929) (lf 138004682899566) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 119856096297012) (lf 855766397270605846) (lf 1204243)) (node (lf 12886417590) (lf 1117012562409111580) (lf 12886417590) (lf 12886417590)) (node (lf 9224362949183415074970) (lf 123153758896224) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178761) (lf 90164651393032) (lf 3178761) (lf 3178761))) (node (node (lf 1302559) (lf 1008922873824018516) (lf 8560036935707285307424) (lf 1302559)) (node (lf 6644359235) (lf 109955995090996) (lf 6644359235) (lf 6644359235)) (node (lf 15637979301) (lf 1130525562193559572) (lf 15637979301) (lf 15637979301)) (node (lf 3440955) (lf 1071975465952673800) (lf 3440955) (lf 3440955))) (node (node (lf 6912663591) (lf 15435874356) (lf 101166210400294) (lf 6912663591)) (node (lf 120410416455883) (lf 9150503894947532996662) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960527) (lf 138002669289510) (lf 7449960527) (lf 7449960527)) (node (lf 3457387) (lf 855785093665898508) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1368199) (lf 1032203) (lf 7969876226739257507860) (lf 1368199)) (node (lf 4362477585) (lf 126450682724380) (lf 114362766786634) (lf 4362477585)) (node (lf 119311307415701) (lf 1035933475868033088) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153058409375531192) (lf 909804095508938760) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1220629) (lf 1008906381418037302) (lf 7010483408616565243930) (lf 1220629)) (node (lf 69823350956091) (lf 94566456131628) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913288357382577569822) (lf 137998641561608) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3178773) (lf 1071947978161569800) (lf 3178773) (lf 3178773))) (node (node (lf 12819095707) (lf 119856096591962) (lf 8560199065293870940192) (lf 12819095707)) (node (lf 117111747289283) (lf 918844280247222324) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365787996386) (lf 1130525562327777302) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3195205) (lf 8191020978444014092300) (lf 3195205) (lf 3195205))) (node (node (lf 7046733833) (lf 13690830906) (lf 1044926379994955814) (lf 7046733833)) (node (lf 114912724082829) (lf 1035927976967716918) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449944113) (lf 1130534359763107882) (lf 7449944113) (lf 7449944113)) (node (lf 3408249) (lf 675621312663830548) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 155659) (lf 3539327) (lf 7010483405318030360596) (lf 155659)) (node (lf 59926672416811) (lf 126457259802696) (lf 936859784576581674) (lf 59926672416811)) (node (lf 6375989319) (lf 1008918473160097850) (lf 6375989319) (lf 6375989319)) (node (lf 111830139851395718072385586) (lf 13960151163) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81000833945388945089052676) (lf 123151744991239) (lf 6493974572352735019030) (lf 81000833945388945089052676)) (node (lf 1387172460461588500) (lf 136347495383068) (lf 130855843250246) (lf 1387172460461588500)) (node (lf 66526426865737) (lf 981896877409255500) (lf 66526426865737) (lf 66526426865737)) (node (lf 69826975227999) (lf 738672804676943880) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10671546515) (lf 136348770959418) (lf 972878684917268506) (lf 10671546515)) (node (lf 175926223028256) (lf 8486421102795223040044) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025113761) (lf 1130484879725854732) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178785) (lf 122058139484168) (lf 3178785) (lf 3178785))) (node (node (lf 123158188531870) (lf 13422362652) (lf 792723699068698660) (lf 123158188531870)) (node (lf 57729259987013) (lf 1117015860944044084) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016073) (lf 1130494776672829472) (lf 16712016073) (lf 16712016073)) (node (lf 3424597) (lf 6272613637970259607564) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335435) (lf 1105978) (lf 7453232284685629177876) (lf 1335435)) (node (lf 97318390243469) (lf 123159932829786) (lf 114361021022256) (lf 97318390243469)) (node (lf 1728595) (lf 123152416636986) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 138002265882694) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302667) (lf 981879286095626284) (lf 7453250300183650320406) (lf 1302667)) (node (lf 101717107859607) (lf 954875276826345500) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 1035944469642133588) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 972862187813158920) (lf 3227907) (lf 3227907))) (node (node (lf 981871590588432522) (lf 105562445430848) (lf 8781695098869074690074) (lf 981871590588432522)) (node (lf 7121298999747529801888) (lf 94566456573996) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7181492323) (lf 1130485979774369812) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 130849266253832) (lf 3375413) (lf 3375413))) (node (node (lf 12013887651) (lf 123156845821996) (lf 6494019617145101828134) (lf 12013887651)) (node (lf 127557846040777) (lf 8265006136212335362102) (lf 127557846040777) (lf 127557846040777)) (node (lf 893035) (lf 137999715713060) (lf 893035) (lf 893035)) (node (lf 3375457) (lf 7453232280287582666764) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11074117765) (lf 15033491552) (lf 8781442893991406600212) (lf 11074117765)) (node (lf 3154468903) (lf 900814488306286620) (lf 107764488126532) (lf 3154468903)) (node (lf 46734814781461) (lf 8486457142587358347328) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693419988130267224) (lf 666609712007053320) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 3422773267) (lf 136348502523956) (lf 7969876227838769135638) (lf 3422773267)) (node (lf 136352328261814) (lf 1117015860944044060) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305045) (lf 136347898544234) (lf 15101305045) (lf 15101305045)) (node (lf 3326217) (lf 1044925280483049480) (lf 3326217) (lf 3326217))) (node (node (lf 6375612447) (lf 1117009264881107028) (lf 7453277327278972731424) (lf 6375612447)) (node (lf 14161584323) (lf 123151745237044) (lf 14161584323) (lf 14161584323)) (node (lf 127558517031076) (lf 1130491477466808342) (lf 127558517031076) (lf 127558517031076)) (node (lf 3211583) (lf 5903624713299868942348) (lf 3211583) (lf 3211583))) (node (node (lf 126455045701766) (lf 12214288438) (lf 999900283486847014) (lf 126455045701766)) (node (lf 981897982156300426) (lf 8486457137089800208438) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826438324327) (lf 1130534359494672422) (lf 69826438324327) (lf 69826438324327)) (node (lf 3375473) (lf 972878683977744396) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1138699) (lf 9328558108) (lf 972858889278636052) (lf 1138699)) (node (lf 1450156) (lf 864791188308672540) (lf 1044953873154637912) (lf 1450156)) (node (lf 990909030104334484) (lf 918844282260521032) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1007707) (lf 720657306387382280) (lf 1007707) (lf 1007707))) (node (node (lf 46732801187861) (lf 1116992772206690358) (lf 936836693758312474) (lf 46732801187861)) (node (lf 34638576148511) (lf 819749697295401004) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101321375) (lf 137999715434504) (lf 15101321375) (lf 15101321375)) (node (lf 3211543) (lf 909820588183601160) (lf 3211543) (lf 3211543))) (node (node (lf 14966841503) (lf 1117015861950873696) (lf 828753601907441700) (lf 14966841503)) (node (lf 14295834821) (lf 954875276826345524) (lf 14295834821) (lf 14295834821)) (node (lf 1108016365787996326) (lf 1130494776270176282) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3227975) (lf 6493929530858903093260) (lf 3227975) (lf 3227975))) (node (node (lf 1400875) (lf 15435874362) (lf 8560199068592405823526) (lf 1400875)) (node (lf 130306155323589) (lf 900825483422728250) (lf 130306155323589) (lf 130306155323589)) (node (lf 202317522370608) (lf 138000521019440) (lf 202317522370608) (lf 202317522370608)) (node (lf 3506553) (lf 6125012668180596998164) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548899) (lf 136348770959367) (lf 936836693355659284) (lf 548899)) (node (lf 11068262641749675245580) (lf 116561923440716) (lf 882806693846089776) (lf 11068262641749675245580)) (node (lf 14966989007) (lf 981901273039798330) (lf 14966989007) (lf 14966989007)) (node (lf 2023603) (lf 1130511271360757822) (lf 2023603) (lf 2023603))) (node (node (lf 112711552835717) (lf 126453166161948) (lf 8191075027137100775446) (lf 112711552835717)) (node (lf 34638307581975) (lf 954868679756480540) (lf 8781695132953935151192) (lf 34638307581975)) (node (lf 14564368585) (lf 1035940071595622476) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544902529118) (lf 855766396733407240) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269787) (lf 981890277923356683) (lf 882790194058133530) (lf 1269787)) (node (lf 106115691389105) (lf 954857686116761644) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709890896033) (lf 1130493675819008012) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227943) (lf 909831583300042760) (lf 3227943) (lf 3227943))) (node (node (lf 2885984291) (lf 15033171996) (lf 8560081973902582349860) (lf 2885984291)) (node (lf 57729259986953) (lf 136347898544180) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030211084331) (lf 1130507970812559392) (lf 61030211084331) (lf 61030211084331)) (node (lf 3277145) (lf 720652910891106316) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597603) (lf 12886007872) (lf 8560036929110215540756) (lf 1597603)) (node (lf 103915460010125) (lf 14630764634) (lf 8191264192615101841456) (lf 103915460010125)) (node (lf 6107586627) (lf 126452293746746) (lf 6107586627) (lf 6107586627)) (node (lf 8523800631) (lf 138004279394374) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695903) (lf 1116987274916986924) (lf 936845489583030294) (lf 1695903)) (node (lf 105015642742935) (lf 112158642372636) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696389844702937114) (lf 8486511200076538052698) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3318163) (lf 909815090625380360) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236565) (lf 109960491778120) (lf 7453223284083444187168) (lf 18143888236565)) (node (lf 9445602264933327044768) (lf 918834384642424884) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1859779) (lf 1130496974890811412) (lf 1859779) (lf 1859779)) (node (lf 3506485) (lf 1044946171204288520) (lf 3506485) (lf 3506485))) (node (node (lf 3557072931) (lf 12214255668) (lf 792724798580326438) (lf 3557072931)) (node (lf 50032947060803) (lf 7527172402059630149686) (lf 50032947060803) (lf 50032947060803)) (node (lf 892973) (lf 1130534359360454692) (lf 892973) (lf 892973)) (node (lf 3514795) (lf 7969759128750899150860) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 15435874315) (lf 114361558532116) (lf 13221798021)) (node (lf 7449468967) (lf 94565113888796) (lf 999906881764573252) (lf 7449468967)) (node (lf 102762974708232082422267924) (lf 8265123235300205346880) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303956185305) (lf 738667307118723080) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12013707411) (lf 9329164340) (lf 936859783234404374) (lf 12013707411)) (node (lf 11585104751532957909034) (lf 136347495776284) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690034767) (lf 137999045009434) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260685) (lf 101166210138120) (lf 3260685) (lf 3260685))) (node (node (lf 4228112407) (lf 1008926172627337306) (lf 114361558630432) (lf 4228112407)) (node (lf 1613893) (lf 900825483422728244) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 1130500273559961622) (lf 61029942616135) (lf 61029942616135)) (node (lf 3350935) (lf 6493920523659648335884) (lf 3350935) (lf 3350935))) (node (node (lf 3288653861) (lf 116560447045686) (lf 882796791127900198) (lf 3288653861)) (node (lf 42336231399437) (lf 8265123229802647207990) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040902862) (lf 1130507971483648042) (lf 16040902862) (lf 16040902862)) (node (lf 3482023) (lf 936856484028383244) (lf 3482023) (lf 3482023)))) (node (node (node (lf 614411) (lf 3892543499) (lf 8560262109091584475156) (lf 614411)) (node (lf 3959857203) (lf 981884780365135900) (lf 114361960546366) (lf 3959857203)) (node (lf 14967054487) (lf 8265123239698251857992) (lf 14967054487) (lf 14967054487)) (node (lf 208915397509228) (lf 101165002031112) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10000416900) (lf 105562444922938) (lf 738675005982015514) (lf 10000416900)) (node (lf 96111964126363120197550110) (lf 981879282807029804) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843297) (lf 16845832200) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 96761721257992) (lf 3326231) (lf 3326231))) (node (node (lf 53330676293663) (lf 1117019160754192486) (lf 7969741127546529169444) (lf 53330676293663)) (node (lf 13758931077) (lf 1117004865827602484) (lf 13758931077) (lf 13758931077)) (node (lf 7047274569) (lf 101165405528090) (lf 7047274569) (lf 7047274569)) (node (lf 3457353) (lf 6051225687487578062860) (lf 3457353) (lf 3457353))) (node (node (lf 58827831861283) (lf 109964048269376) (lf 8560262118987189125158) (lf 58827831861283)) (node (lf 121509793800333) (lf 1008911876090232890) (lf 121509793800333) (lf 121509793800333)) (node (lf 958563) (lf 138002669371440) (lf 958563) (lf 958563)) (node (lf 3375485) (lf 7010456383720266088468) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204357) (lf 1138716) (lf 6493992585651732906004) (lf 1204357)) (node (lf 11068532859376786243596) (lf 136353133035596) (lf 1044936280431722544) (lf 11068532859376786243596)) (node (lf 16040845519) (lf 1117009263874179130) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 1130522266477199422) (lf 1859795) (lf 1859795))) (node (node (lf 112161729912970) (lf 136347495137291) (lf 936838892513165334) (lf 112161729912970)) (node (lf 11437512784544503578662) (lf 105560230330396) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711885001) (lf 8486484175180238897236) (lf 16711885001) (lf 16711885001)) (node (lf 17249018081) (lf 114359275798536) (lf 17249018081) (lf 17249018081))) (node (node (lf 50031738724379) (lf 1035933476472012864) (lf 114359544627226) (lf 50031738724379)) (node (lf 141300197744817) (lf 981879283881033772) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345375905) (lf 138001058463756) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162411) (lf 909834881834975240) (lf 3162411) (lf 3162411))) (node (node (lf 6644097059) (lf 1032220) (lf 909828290805055524) (lf 6644097059)) (node (lf 12101532535098123534404) (lf 981884780365168694) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 61030076604459) (lf 138002669240352) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473755) (lf 6493992581253686394892) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1409359877) (lf 13422911560) (lf 8781415872393642328084) (lf 1409359877)) (node (lf 8707655931444491223180) (lf 15033417824) (lf 8191327243009885143088) (lf 8707655931444491223180)) (node (lf 14295916739) (lf 8265042170506912530496) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 1130525565817438282) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473613) (lf 105557411659787) (lf 882806692101259286) (lf 3288473613)) (node (lf 9076626847213796245654) (lf 1117009263874179100) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 1117012562409242714) (lf 122610245001371) (lf 122610245001371)) (node (lf 3482023) (lf 765702099425329160) (lf 3482023) (lf 3482023))) (node (node (lf 1279039888305635348) (lf 112159515033676) (lf 747685503771656224) (lf 1279039888305635348)) (node (lf 5033730115) (lf 1035927976698888244) (lf 5033730115) (lf 5033730115)) (node (lf 15638225093) (lf 1130511268542185492) (lf 15638225093) (lf 15638225093)) (node (lf 3424567) (lf 127557308317704) (lf 3424567) (lf 3424567))) (node (node (lf 94569074278532) (lf 13690830900) (lf 8560081975002093977638) (lf 94569074278532)) (node (lf 99739700883462732043010058) (lf 7822338321638029361206) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906480301) (lf 1130507971215212582) (lf 15906480301) (lf 15906480301)) (node (lf 3457383) (lf 792710504929165324) (lf 3457383) (lf 3457383)))) (node (node (node (lf 188423) (lf 16643981319) (lf 1071957876316946452) (lf 188423)) (node (lf 4362477613) (lf 109955995041820) (lf 118759604551750) (lf 4362477613)) (node (lf 119311307530389) (lf 8486511185782886891584) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153058410315186392) (lf 101164465094664) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14161207443) (lf 864791188308672523) (lf 6051252716781923729434) (lf 14161207443)) (node (lf 12953559213) (lf 900814488306352172) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451407) (lf 16846028917) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244303) (lf 909818389160312840) (lf 3244303) (lf 3244303))) (node (node (lf 10805829783) (lf 1117012562409111563) (lf 7453340377673756033056) (lf 10805829783)) (node (lf 11953832472922519257092) (lf 1008911876090232884) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 61029808136231) (lf 1130511268676403222) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506497) (lf 666609715362562060) (lf 3506497) (lf 3506497))) (node (node (lf 7046832167) (lf 12214681654) (lf 8191237165519779430438) (lf 7046832167)) (node (lf 12249124496039062568972) (lf 8486511180285328752694) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040902862) (lf 138002669322282) (lf 16040902862) (lf 16040902862)) (node (lf 3473779) (lf 5682272796012252938260) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1663115) (lf 109960491499548) (lf 5903651740395191353366) (lf 1663115)) (node (lf 3959840787) (lf 1116992771199516700) (lf 972885277557702724) (lf 3959840787)) (node (lf 122060287918230) (lf 1035937873914544200) (lf 122060287918230) (lf 122060287918230)) (node (lf 2056381) (lf 909808493555515400) (lf 2056381) (lf 2056381))) (node (node (lf 116558232961156) (lf 116557561364538) (lf 7453232287984164061210) (lf 116558232961156)) (node (lf 105565935550622) (lf 7527172396562072010796) (lf 105565935550622) (lf 105565935550622)) (node (lf 193520556818464) (lf 111058526748680) (lf 193520556818464) (lf 193520556818464)) (node (lf 3277083) (lf 1044931877552914440) (lf 3277083) (lf 3277083))) (node (node (lf 53330676293649) (lf 136348502573176) (lf 828755800930730020) (lf 53330676293649)) (node (lf 56629748359235) (lf 1035944469373550644) (lf 56629748359235) (lf 56629748359235)) (node (lf 7047274569) (lf 137999044624410) (lf 7047274569) (lf 7047274569)) (node (lf 3260747) (lf 7010456379322219577356) (lf 3260747) (lf 3260747))) (node (node (lf 90068884532267569981440010) (lf 123158187999296) (lf 7969786166841337839658) (lf 90068884532267569981440010)) (node (lf 8707800064226900869260) (lf 105561572507706) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974947) (lf 1130531061630828592) (lf 974947) (lf 974947)) (node (lf 3473789) (lf 936833394820726804) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 6272613642368306118676) (lf 155653)) (node (lf 1417261) (lf 112163608428616) (lf 7453340383171314171946) (lf 1417261)) (node (lf 5302214727) (lf 109959619084346) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 16845832262) (lf 811091) (lf 811091))) (node (node (lf 42333143932933) (lf 119852807454727) (lf 936833394954944534) (lf 42333143932933)) (node (lf 1387172460461703204) (lf 123151745237020) (lf 8191327254005001420868) (lf 1387172460461703204)) (node (lf 1777753) (lf 954875279644983372) (lf 1777753) (lf 1777753)) (node (lf 1941693) (lf 1071938082556772360) (lf 1941693) (lf 1941693))) (node (node (lf 1252030385236402182) (lf 7114014731) (lf 882806692369694746) (lf 1252030385236402182)) (node (lf 1581121) (lf 7822338316140471222316) (lf 1581121) (lf 1581121)) (node (lf 123710025179345) (lf 138003608223752) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473693) (lf 111063023042568) (lf 3473693) (lf 3473693))) (node (node (lf 12886220958) (lf 12214255644) (lf 828759099465662500) (lf 12886220958)) (node (lf 12027736546106338197510) (lf 1117012562409111604) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016103) (lf 1130531060154433562) (lf 16712016103) (lf 16712016103)) (node (lf 3490125) (lf 7969687071156861091852) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335431) (lf 1138740) (lf 6494001592850987663380) (lf 1335431)) (node (lf 95119232770189) (lf 14227947604) (lf 936856486444302384) (lf 95119232770189)) (node (lf 123159329751244) (lf 1117012562409111610) (lf 123159329751244) (lf 123159329751244)) (node (lf 958549) (lf 1130522266879852612) (lf 958549) (lf 958549))) (node (node (lf 647199) (lf 94561490010123) (lf 7969741119849947774998) (lf 647199)) (node (lf 105015777091751) (lf 981894675969933340) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 1008922871877861460) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 855768595756695560) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897477251082) (lf 1116998270033264704) (lf 8560199061995336056858) (lf 85232590957989897477251082)) (node (lf 141300197695665) (lf 9150620983040286703660) (lf 141300197695665) (lf 141300197695665)) (node (lf 9445746397715736690848) (lf 138002669076492) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3375405) (lf 13959217160) (lf 3375405) (lf 3375405))) (node (node (lf 11476983971) (lf 112161729380396) (lf 972891879727890468) (lf 11476983971)) (node (lf 118761216090308) (lf 100064014319670) (lf 118761216090308) (lf 118761216090308)) (node (lf 109412288167125515646877738) (lf 1130500274499485732) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3277151) (lf 8560027917512914272268) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630618117) (lf 14630838362) (lf 936845489448812564) (lf 4630618117)) (node (lf 3288719399) (lf 1032298) (lf 972881985465417790) (lf 3288719399)) (node (lf 14698569923) (lf 9150503900445091135552) (lf 14698569923) (lf 14698569923)) (node (lf 13872496543863466164312) (lf 1130534362850115672) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1543675923) (lf 126453166161972) (lf 7453340372176197894166) (lf 1543675923)) (node (lf 136352328261814) (lf 119855223881756) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305051) (lf 1117015861346893920) (lf 15101305051) (lf 15101305051)) (node (lf 3211529) (lf 909817289648668680) (lf 3211529) (lf 3211529))) (node (node (lf 2214846491) (lf 1008922874092453972) (lf 7453250305681208459296) (lf 2214846491)) (node (lf 5570650179) (lf 112155286782004) (lf 5570650179) (lf 5570650179)) (node (lf 15906414757) (lf 1044916485665652756) (lf 15906414757) (lf 15906414757)) (node (lf 3473723) (lf 1071984262045827080) (lf 3473723) (lf 3473723))) (node (node (lf 88859811120685952352403462) (lf 868404) (lf 909828290939273254) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 918834387998048310) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449960495) (lf 1130522264866586662) (lf 7449960495) (lf 7449960495)) (node (lf 3506539) (lf 101164465569804) (lf 3506539) (lf 3506539)))) (node (node (node (lf 4899020805) (lf 1138814) (lf 8191237155624174780436) (lf 4899020805)) (node (lf 532529) (lf 136347495333916) (lf 1044946176573243466) (lf 532529)) (node (lf 990910679573217476) (lf 1116998268758081600) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2056315) (lf 972854491231649800) (lf 2056315) (lf 2056315))) (node (node (lf 46731190509587) (lf 1035927978913873974) (lf 7231844337501482516506) (lf 46731190509587)) (node (lf 69823350956087) (lf 7379517379178834346028) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321435) (lf 137998775795720) (lf 15101321435) (lf 15101321435)) (node (lf 3195157) (lf 792726996127137800) (lf 3195157) (lf 3195157))) (node (node (lf 14966579355) (lf 1035951068926492768) (lf 1044949473497514016) (lf 14966579355)) (node (lf 14295802051) (lf 1008916274136809524) (lf 14295802051) (lf 14295802051)) (node (lf 9076870068535266394278) (lf 1130534358420930582) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342661) (lf 8559955859918876213260) (lf 3342661) (lf 3342661))) (node (node (lf 7046832137) (lf 14227767354) (lf 936859784308146214) (lf 7046832137)) (node (lf 121509793849541) (lf 1035927978309894198) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315726385) (lf 101166881923120) (lf 7315726385) (lf 7315726385)) (node (lf 3424633) (lf 7453160227091591118868) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548875) (lf 1105931) (lf 7231844334202947633172) (lf 548875)) (node (lf 24741897609229) (lf 13422641224) (lf 8560199070791429079082) (lf 24741897609229)) (node (lf 7449731143) (lf 112157300195386) (lf 7449731143) (lf 7449731143)) (node (lf 2056439) (lf 16846028984) (lf 2056439) (lf 2056439))) (node (node (lf 81000834017446539126980612) (lf 123154362794012) (lf 7231844335302459260950) (lf 81000834017446539126980612)) (node (lf 1499191) (lf 8456192028) (lf 1044953867785797702) (lf 1499191)) (node (lf 66526963769417) (lf 1008918473831350348) (lf 66526963769417) (lf 66526963769417)) (node (lf 69826975227967) (lf 747680004065902600) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 12282159251) (lf 8456192011) (lf 1044936278955327514) (lf 12282159251)) (node (lf 175926222913568) (lf 918828889097732140) (lf 175926222913568) (lf 175926222913568)) (node (lf 141302345490593) (lf 1130485979237498892) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211553) (lf 127555697704968) (lf 3211553) (lf 3211553))) (node (node (lf 15033958561) (lf 13690830876) (lf 7453277329477995986980) (lf 15033958561)) (node (lf 40136939708425) (lf 123153758814260) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355080093896) (lf 1130496975696117792) (lf 136355080093896) (lf 136355080093896)) (node (lf 3473749) (lf 828750301761896460) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597579) (lf 475147) (lf 936839991890591764) (lf 1597579)) (node (lf 130304007577765) (lf 126458467762266) (lf 972874282441424944) (lf 130304007577765)) (node (lf 6107603027) (lf 1117015860944044090) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 16846028870) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695883) (lf 1035922481624170540) (lf 828759098526138390) (lf 1695883)) (node (lf 135802102669479) (lf 1035940071326973980) (lf 135802102669479) (lf 135802102669479)) (node (lf 50033349713947) (lf 1035944470984310868) (lf 50033349713947) (lf 50033349713947)) (node (lf 3252619) (lf 101165807435784) (lf 3252619) (lf 3252619))) (node (node (lf 119857371897994) (lf 918844284475113544) (lf 6125057710773940551712) (lf 119857371897994)) (node (lf 9445602264933595545776) (lf 100059450884148) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6913024067) (lf 1130488178797658132) (lf 6913024067) (lf 6913024067)) (node (lf 3391797) (lf 114362765885448) (lf 3391797) (lf 3391797))) (node (node (lf 15235113123) (lf 11543593004) (lf 828755801064947750) (lf 15235113123)) (node (lf 1663051) (lf 864791191127326774) (lf 1663051) (lf 1663051)) (node (lf 7315742797) (lf 1130514568150859812) (lf 7315742797) (lf 7315742797)) (node (lf 3408225) (lf 936839991353720844) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221601413) (lf 15033171979) (lf 855785094202769428) (lf 13221601413)) (node (lf 4228243499) (lf 918828887084204060) (lf 909834889216999492) (lf 4228243499)) (node (lf 48933972254741) (lf 954868681233039424) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775456473) (lf 675616911396012040) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5570256915) (lf 136347495333899) (lf 8191237156723686408214) (lf 5570256915)) (node (lf 16644571321) (lf 123153758814236) (lf 16644571321) (lf 16644571321)) (node (lf 15101305037) (lf 16845283336) (lf 15101305037) (lf 15101305037)) (node (lf 3178765) (lf 1071946878649925640) (lf 3178765) (lf 3178765))) (node (node (lf 2080595991) (lf 1117009263874179083) (lf 855785095008075808) (lf 2080595991)) (node (lf 15235326147) (lf 7114014772) (lf 15235326147) (lf 15235326147)) (node (lf 129757540286628) (lf 1130493676490096662) (lf 129757540286628) (lf 129757540286628)) (node (lf 3244351) (lf 6051198665889813790732) (lf 3244351) (lf 3244351))) (node (node (lf 1035927981061849222) (lf 105565330604086) (lf 1044936279760633894) (lf 1035927981061849222)) (node (lf 981896882577490058) (lf 954863183674900534) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 61030076833839) (lf 1130500274902138922) (lf 61030076833839) (lf 61030076833839)) (node (lf 3408241) (lf 1044936278015803404) (lf 3408241) (lf 3408241)))) (node (node (node (lf 106507) (lf 100059182235655) (lf 999880487445512212) (lf 106507)) (node (lf 1573041) (lf 900819985864507420) (lf 1071984267011932264) (lf 1573041)) (node (lf 990910679573102740) (lf 918844283602698312) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1007675) (lf 738671705165299720) (lf 1007675) (lf 1007675))) (node (node (lf 46732801122309) (lf 1116992772475125814) (lf 7969714100451206758426) (lf 46732801122309)) (node (lf 69823216705591) (lf 819749698637578284) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967070927) (lf 137999849668616) (lf 14967070927) (lf 14967070927)) (node (lf 3227927) (lf 972870983906312200) (lf 3227927) (lf 3227927))) (node (node (lf 8191210140627843104918) (lf 123153758814219) (lf 747687702794911780) (lf 8191210140627843104918)) (node (lf 13490495621) (lf 981896874993221684) (lf 13490495621) (lf 13490495621)) (node (lf 1108016365720846502) (lf 765696606900404250) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3260743) (lf 7231799293808627335180) (lf 3260743) (lf 3260743))) (node (node (lf 32438747504683) (lf 868410) (lf 972891879862108198) (lf 32438747504683)) (node (lf 114912724033677) (lf 918839882200645690) (lf 114912724033677) (lf 114912724033677)) (node (lf 202317522337840) (lf 1130514568956166192) (lf 202317522337840) (lf 202317522337840)) (node (lf 3539321) (lf 6272586620770541846548) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 229383) (lf 7969714097152671875092) (lf 77978150488493595035746308)) (node (lf 11068532859376786292772) (lf 123158993305676) (lf 101166881488944) (lf 11068532859376786292772)) (node (lf 16040730831) (lf 1008922871206674490) (lf 16040730831) (lf 16040730831)) (node (lf 2056419) (lf 138001460543550) (lf 2056419) (lf 2056419))) (node (node (lf 94567463469188) (lf 7113768971) (lf 6125057705276382412822) (lf 94567463469188)) (node (lf 65425170161703) (lf 981890277923356700) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711885013) (lf 1035940072937799756) (lf 16711885013) (lf 16711885013)) (node (lf 14093884496544902529086) (lf 882787994900283400) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 50029859676187) (lf 981890281211904064) (lf 7453367395972985421850) (lf 50029859676187)) (node (lf 106115691389089) (lf 954857687458938924) (lf 106115691389089) (lf 106115691389089)) (node (lf 141302345441489) (lf 1130494775330652172) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260711) (lf 972881979022753800) (lf 3260711) (lf 3260711))) (node (node (lf 6644080675) (lf 15435874332) (lf 8781442902787499622436) (lf 6644080675)) (node (lf 48933166948361) (lf 864791188308705334) (lf 48933166948361) (lf 48933166948361)) (node (lf 59930565173291) (lf 1130511269347491872) (lf 59930565173291) (lf 59930565173291)) (node (lf 3359067) (lf 7453205258689818394636) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7158066364012550996100) (lf 12885426187) (lf 6494019607249497178132) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 126458870415456) (lf 8560199074089963962416) (lf 130303739076749)) (node (lf 6107586579) (lf 8456585274) (lf 6107586579) (lf 6107586579)) (node (lf 7986798647) (lf 138004682096710) (lf 7986798647) (lf 7986798647))) (node (node (lf 113260301992070) (lf 100064886702132) (lf 7969786155846221561878) (lf 113260301992070)) (node (lf 7010591510958326464662) (lf 981901273039798300) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765696388194831515674) (lf 1008926170412744794) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3350935) (lf 972865486348091400) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236557) (lf 109960223506504) (lf 936838893184253984) (lf 18143888236557)) (node (lf 9445602263833815416992) (lf 954863182198259764) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1859747) (lf 1130500273425743892) (lf 1859747) (lf 1859747)) (node (lf 3522869) (lf 1071967769371164680) (lf 3522869) (lf 3522869))) (node (node (lf 3557138469) (lf 475188) (lf 7453277330577507614758) (lf 3557138469)) (node (lf 58829979623499) (lf 7822320307239519846454) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315497005) (lf 1130496976098770982) (lf 7315497005) (lf 7315497005)) (node (lf 3539297) (lf 8560054939110678544396) (lf 3539297) (lf 3539297)))) (node (node (node (lf 882795696851353733) (lf 1106026) (lf 972878684514615316) (lf 882795696851353733)) (node (lf 7449600047) (lf 94566456066076) (lf 1044942878038360132) (lf 7449600047)) (node (lf 12544308434414017740820) (lf 981890278997311552) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141303956185273) (lf 747674506507681800) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161191059) (lf 100059450884103) (lf 972891878788366358) (lf 14161191059)) (node (lf 11585104751532957909018) (lf 8456585244) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701915) (lf 137999716098084) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293453) (lf 855775192826560520) (lf 3293453) (lf 3293453))) (node (node (lf 6375596055) (lf 1035947770391609434) (lf 972878685319921696) (lf 6375596055)) (node (lf 46734143692867) (lf 918839882200645684) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029942616103) (lf 101165137092630) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375425) (lf 828743704692031500) (lf 3375425) (lf 3375425))) (node (node (lf 2617548809) (lf 119858981978166) (lf 7453367402570055188518) (lf 2617548809)) (node (lf 59928551710733) (lf 981884781439172662) (lf 59928551710733) (lf 59928551710733)) (node (lf 1958118) (lf 1130511270018580522) (lf 1958118) (lf 1958118)) (node (lf 3359091) (lf 972854491232124940) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1155211) (lf 105557411463179) (lf 8781623037976501747732) (lf 1155211)) (node (lf 3557187619) (lf 1008906378532012060) (lf 936859785918758974) (lf 3557187619)) (node (lf 16577667223) (lf 981894678385999944) (lf 16577667223) (lf 16577667223)) (node (lf 2105595) (lf 855765297221763080) (lf 2105595) (lf 2105595))) (node (node (lf 116558232961156) (lf 112155286781963) (lf 7453223280784909303834) (lf 116558232961156)) (node (lf 96114251527134608856825886) (lf 94565114003500) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332690018337) (lf 138001460477960) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162395) (lf 909823886718533640) (lf 3162395) (lf 3162395))) (node (node (lf 35736342732817) (lf 126453166358630) (lf 8560036937906308562980) (lf 35736342732817)) (node (lf 14295801989) (lf 112158642372660) (lf 14295801989) (lf 14295801989)) (node (lf 860263) (lf 138001058578458) (lf 860263) (lf 860263)) (node (lf 3490121) (lf 6125012663782550487052) (lf 3490121) (lf 3490121))) (node (node (lf 90067113590792198824411146) (lf 112163071557696) (lf 8781695105466144456742) (lf 90067113590792198824411146)) (node (lf 130305886822541) (lf 1035933474257109050) (lf 130305886822541) (lf 130305886822541)) (node (lf 958547) (lf 1130522265537675312) (lf 958547) (lf 958547)) (node (lf 3391869) (lf 7231817312605183361044) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1335429) (lf 11543085067) (lf 828752501322055700) (lf 1335429)) (node (lf 97318390292645) (lf 13691240524) (lf 1071957878195994672) (lf 97318390292645)) (node (lf 123709085573325) (lf 116556688949306) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859763) (lf 1130525565012131902) (lf 1859763) (lf 1859763))) (node (node (lf 918828891447050372) (lf 136348770959388) (lf 828753600967917590) (lf 918828891447050372)) (node (lf 11437512784544503578646) (lf 1116998268757737500) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930389) (lf 981901274113589332) (lf 136904298930389) (lf 136904298930389)) (node (lf 17249018049) (lf 972859988789870600) (lf 17249018049) (lf 17249018049))) (node (node (lf 50031738740763) (lf 1035933476740448320) (lf 972862187813519386) (lf 50031738740763)) (node (lf 106115557171377) (lf 9150566939844758159404) (lf 106115557171377) (lf 106115557171377)) (node (lf 9445746397716005191888) (lf 1130507969470382092) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3195179) (lf 114362363183112) (lf 3195179) (lf 3195179))) (node (node (lf 3422904355) (lf 11543150636) (lf 114361558663204) (lf 3422904355)) (node (lf 12101532535098123517960) (lf 1008906378532044854) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 58830516477995) (lf 1130525562998865952) (lf 58830516477995) (lf 58830516477995)) (node (lf 3490139) (lf 828752500785184780) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483101701) (lf 13691314252) (lf 828759098391920660) (lf 2483101701)) (node (lf 8707709976289488486540) (lf 15435907174) (lf 8560262124484747264048) (lf 8707709976289488486540)) (node (lf 14295916691) (lf 9150485886046581620800) (lf 14295916691) (lf 14295916691)) (node (lf 2023655) (lf 1130534361910591562) (lf 2023655) (lf 2023655))) (node (node (lf 2214731785) (lf 109960223064116) (lf 101165136658454) (lf 2214731785)) (node (lf 9076653869361651826838) (lf 116556688949276) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675210) (lf 119855224012890) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3514795) (lf 792723697592205320) (lf 3514795) (lf 3514795))) (node (node (lf 1279039888305635340) (lf 1117004865827602443) (lf 7453232291282698944544) (lf 1279039888305635340)) (node (lf 6644342851) (lf 1116992771199516724) (lf 6644342851) (lf 6644342851)) (node (lf 15638225061) (lf 137998641971220) (lf 15638225061) (lf 15638225061)) (node (lf 3522871) (lf 130855843250184) (lf 3522871) (lf 3522871))) (node (node (lf 3154436131) (lf 14227767348) (lf 8781442903887011250214) (lf 3154436131)) (node (lf 99740291179273090748661770) (lf 8043699250522946633782) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 1130511269750145062) (lf 1957999) (lf 1957999)) (node (lf 3359083) (lf 7453277316283856453644) (lf 3359083) (lf 3359083)))) (node (node (node (lf 319495) (lf 16644104312) (lf 7453340371076686266388) (lf 319495)) (node (lf 3288702993) (lf 112155286732828) (lf 122058139484230) (lf 3288702993)) (node (lf 121510330785989) (lf 9150593972437638709312) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153058410315186360) (lf 855760899175186440) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12013756563) (lf 900819990092513334) (lf 6125039693076896153626) (lf 12013756563)) (node (lf 12886450348) (lf 918828887084269612) (lf 12886450348) (lf 12886450348)) (node (lf 69825364451359) (lf 138003608412254) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260687) (lf 114360349671432) (lf 3260687) (lf 3260687))) (node (node (lf 12819112095) (lf 1117012563684425818) (lf 936856485370560544) (lf 12819112095)) (node (lf 11953868501719538221060) (lf 1035933474257109044) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 108203214782563847118798886) (lf 137998776188950) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522881) (lf 7453151215494289850380) (lf 3522881) (lf 3522881))) (node (node (lf 7046750217) (lf 12214845494) (lf 909818389160575014) (lf 7046750217)) (node (lf 1495254455082844172) (lf 1008906379203444790) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 16040902862) (lf 1130522265135022122) (lf 16040902862) (lf 16040902862)) (node (lf 3506547) (lf 6124994653782087483412) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1155085) (lf 112155286536203) (lf 6272586621870053474326) (lf 1155085)) (node (lf 12282388643) (lf 100064014286876) (lf 1044942872669372484) (lf 12282388643)) (node (lf 1108007568621060246) (lf 109959619362888) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2105581) (lf 114359141564424) (lf 2105581) (lf 2105581))) (node (node (lf 14228299908) (lf 119852807700491) (lf 828755800259641370) (lf 14228299908)) (node (lf 12886466742) (lf 8486403088396713525292) (lf 12886466742) (lf 12886466742)) (node (lf 193520556769312) (lf 111058929401864) (lf 193520556769312) (lf 193520556769312)) (node (lf 3293467) (lf 1071953475719790600) (lf 3293467) (lf 3293467))) (node (node (lf 10625612834976808796176) (lf 136347898544139) (lf 765702101304426532) (lf 10625612834976808796176)) (node (lf 56630151028807) (lf 116555346772020) (lf 56630151028807) (lf 56630151028807)) (node (lf 8121032777) (lf 1130514567479771162) (lf 8121032777) (lf 8121032777)) (node (lf 3293515) (lf 7231817308207136849932) (lf 3293515) (lf 3293515))) (node (node (lf 94569476931722) (lf 126456722931776) (lf 8560081977201117233194) (lf 94569476931722)) (node (lf 8707854109071898132620) (lf 954873077803057210) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974931) (lf 1130534360165761072) (lf 974931) (lf 974931)) (node (lf 3506557) (lf 7969687075554907602964) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 548869) (lf 3441023) (lf 6493974571253223391252) (lf 548869)) (node (lf 26941055131685) (lf 116561655005256) (lf 8781505956480817807402) (lf 26941055131685)) (node (lf 6375989323) (lf 954875276826345530) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 138002266783818) (lf 811059) (lf 811059))) (node (node (lf 42334217805837) (lf 119852807454731) (lf 7969687076654419230742) (lf 42334217805837)) (node (lf 1387172460461703188) (lf 126450682773532) (lf 118761215164486) (lf 1387172460461703188)) (node (lf 53332287332425) (lf 981896876067078220) (lf 53332287332425) (lf 53332287332425)) (node (lf 1810621) (lf 693636807732150280) (lf 1810621) (lf 1810621))) (node (node (lf 10256632915856606773254) (lf 9329000506) (lf 101165405093914) (lf 10256632915856606773254)) (node (lf 35738356162593) (lf 8043699245025388494892) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025179297) (lf 138004279394312) (lf 123710025179297) (lf 123710025179297)) (node (lf 3490077) (lf 13960151048) (lf 3490077) (lf 3490077))) (node (node (lf 15033704606) (lf 475164) (lf 7010555471708161441828) (lf 15033704606)) (node (lf 1646665) (lf 119855223881780) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 1130534358689366042) (lf 15638257865) (lf 15638257865)) (node (lf 3375445) (lf 6051252709085342334988) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597575) (lf 12214919222) (lf 828753600833699860) (lf 1597575)) (node (lf 130303739125901) (lf 136353669906516) (lf 8191237171017337569328) (lf 130303739125901)) (node (lf 123159329751240) (lf 119855223881786) (lf 123159329751240) (lf 123159329751240)) (node (lf 958517) (lf 1130525565414785092) (lf 958517) (lf 958517))) (node (node (lf 647215) (lf 94561892663307) (lf 8191102048734865047574) (lf 647215)) (node (lf 105015777091735) (lf 1008916274136809500) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909905995) (lf 9150593983432754987092) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195139) (lf 84667093172232) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897410068490) (lf 105562176995392) (lf 972891879056801818) (lf 85232590957989897410068490)) (node (lf 141300197695649) (lf 1035922480751755308) (lf 141300197695649) (lf 141300197695649)) (node (lf 9445746396616225063072) (lf 1130525561656688652) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3440941) (lf 118753161953288) (lf 3440941) (lf 3440941))) (node (node (lf 12013854883) (lf 116559775957036) (lf 8560262117887677497380) (lf 12013854883)) (node (lf 127557309112516) (lf 7822284278442500816950) (lf 127557309112516) (lf 127557309112516)) (node (lf 109412288176132714901618730) (lf 138001058660388) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3318163) (lf 828753600296828940) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 14630469643) (lf 7969786154746709934100) (lf 4630683653)) (node (lf 4228259887) (lf 16644030584) (lf 1044939579503476798) (lf 4228259887)) (node (lf 1744981) (lf 8043735284817523802176) (lf 1744981) (lf 1744981)) (node (lf 1693419988264583272) (lf 1130534363252768862) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1812111379) (lf 7113965579) (lf 7453367393773962166294) (lf 1812111379)) (node (lf 136352328261814) (lf 1035951066443415580) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853205) (lf 1117019159479009382) (lf 14832853205) (lf 14832853205)) (node (lf 3227913) (lf 114360215437320) (lf 3227913) (lf 3227913))) (node (node (lf 2214846487) (lf 116555346771979) (lf 7231916398394055458848) (lf 2214846487)) (node (lf 6644392003) (lf 116553870164020) (lf 6644392003) (lf 6644392003)) (node (lf 129757943185604) (lf 1130534358286712852) (lf 129757943185604) (lf 129757943185604)) (node (lf 3506491) (lf 5534689831825006821388) (lf 3506491) (lf 3506491))) (node (node (lf 127005875298467) (lf 16643981364) (lf 114361558679590) (lf 127005875298467)) (node (lf 8043708269824413548682) (lf 8043735279319965663286) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523735143) (lf 1130525563401519142) (lf 8523735143) (lf 8523735143)) (node (lf 3539307) (lf 909828289194442764) (lf 3539307) (lf 3539307)))) (node (node (node (lf 4899086345) (lf 94560953008139) (lf 909808493555925012) (lf 4899086345)) (node (lf 12886352044) (lf 8456142876) (lf 118761215950936) (lf 12886352044)) (node (lf 990910679573217428) (lf 105561572851776) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1040507) (lf 675621309442588680) (lf 1040507) (lf 1040507))) (node (node (lf 46732801122323) (lf 1035927979182309430) (lf 720660607472500762) (lf 46732801122323)) (node (lf 69823350956079) (lf 7527091331768779194412) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025195727) (lf 137999044263944) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227925) (lf 855777391849848840) (lf 3227925) (lf 3227925))) (node (node (lf 12819095703) (lf 123152416636939) (lf 8560289137286418513952) (lf 12819095703)) (node (lf 117111747322053) (lf 1035937872303685684) (lf 117111747322053) (lf 117111747322053)) (node (lf 1071984270166999206) (lf 1130491477735243802) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3162439) (lf 8781316788803793485836) (lf 3162439) (lf 3162439))) (node (node (lf 1333122667527847972) (lf 14630469690) (lf 7969903258232626429990) (lf 1333122667527847972)) (node (lf 112713566560397) (lf 100064014712886) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317522370664) (lf 138001058758704) (lf 202317522370664) (lf 202317522370664)) (node (lf 3449251) (lf 936831195797438484) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286739) (lf 100064886702087) (lf 720657308937617428) (lf 286739)) (node (lf 59926403964941) (lf 136352864600136) (lf 8560262121186212380714) (lf 59926403964941)) (node (lf 7449862223) (lf 1117004865827602490) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 138003608961118) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017453136398098442) (lf 123154631229468) (lf 720658408449245206) (lf 81000834017453136398098442)) (node (lf 34638307680295) (lf 900825483422728220) (lf 8560262138778398425162) (lf 34638307680295)) (node (lf 1549291054346960968) (lf 9150593979034708475980) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 69826975096895) (lf 792716001010696200) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12282224791) (lf 9329164346) (lf 7453340374375221149722) (lf 12282224791)) (node (lf 106115691421881) (lf 9150503889449974857772) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709890961617) (lf 1130488178260787212) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244321) (lf 130854232637448) (lf 3244321) (lf 3244321))) (node (node (lf 1335331) (lf 14227767324) (lf 936845490522554404) (lf 1335331)) (node (lf 57730333745223) (lf 126452293746740) (lf 57730333745223) (lf 57730333745223)) (node (lf 61030211084387) (lf 1130500274231050272) (lf 61030211084387) (lf 61030211084387)) (node (lf 3490133) (lf 7010483400919983849484) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335443) (lf 1138746) (lf 7969741118750436147220) (lf 1335443)) (node (lf 103915728511117) (lf 14630600794) (lf 1044931877553094704) (lf 103915728511117)) (node (lf 5704933443) (lf 123153758814266) (lf 5704933443) (lf 5704933443)) (node (lf 8121147447) (lf 138003205521478) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302663) (lf 94567328989228) (lf 7231916392896497319958) (lf 1302663)) (node (lf 105015642841239) (lf 112157300195356) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765696389844703002698) (lf 116556689129556) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260675) (lf 882793492458504200) (lf 3260675) (lf 3260675))) (node (node (lf 119857170497674) (lf 1035937874518523976) (lf 828752502127362080) (lf 119857170497674)) (node (lf 9445602264933595545760) (lf 864791188308672564) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6913024035) (lf 1130491477332590612) (lf 6913024035) (lf 6913024035)) (node (lf 3424565) (lf 972888576092618760) (lf 3424565) (lf 3424565))) (node (node (lf 8338730055520019054755) (lf 136350985551916) (lf 7453250308979743342630) (lf 8338730055520019054755)) (node (lf 50033081294923) (lf 9150449851752004452406) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742765) (lf 138002669273124) (lf 7315742765) (lf 7315742765)) (node (lf 3440993) (lf 828755799320117260) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074183301) (lf 15033524320) (lf 101165002440724) (lf 11074183301)) (node (lf 7449468971) (lf 981879282806915100) (lf 114362364133444) (lf 7449468971)) (node (lf 12544308436063486623812) (lf 9150539929242110165056) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 136905775456441) (lf 693631310173929480) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10134659219) (lf 136348770959412) (lf 8560172038198548529174) (lf 10134659219)) (node (lf 34638576050203) (lf 126450951569436) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832804045) (lf 137998105485324) (lf 14832804045) (lf 14832804045)) (node (lf 3195149) (lf 765703198936973320) (lf 3195149) (lf 3195149))) (node (node (lf 4228112411) (lf 1117009265149542484) (lf 101165807747104) (lf 4228112411)) (node (lf 15235375299) (lf 136347495383092) (lf 15235375299) (lf 15235375299)) (node (lf 129757942939812) (lf 1130494776001740822) (lf 129757942939812) (lf 129757942939812)) (node (lf 3277119) (lf 6124985642184786214924) (lf 3277119) (lf 3277119))) (node (node (lf 126456052375686) (lf 109963377180726) (lf 1071957877524906022) (lf 126456052375686)) (node (lf 981897982089117834) (lf 9150539923744552026166) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826438324303) (lf 101166479269930) (lf 69826438324303) (lf 69826438324303)) (node (lf 3441009) (lf 7453340366678639755276) (lf 3441009) (lf 3441009)))) (node (node (node (lf 221195) (lf 100059182235659) (lf 972891878654148628) (lf 221195)) (node (lf 1466419) (lf 918834384642424860) (lf 936856487383826494) (lf 1466419)) (node (lf 14564352151) (lf 8486457146985404858440) (lf 14564352151) (lf 14564352151)) (node (lf 2056411) (lf 747678904554258440) (lf 2056411) (lf 2056411))) (node (node (lf 10182836931262867980292) (lf 100064618856502) (lf 8560009910810986151962) (lf 10182836931262867980292)) (node (lf 69823216705583) (lf 864785690750566444) (lf 69823216705583) (lf 69823216705583)) (node (lf 14967070879) (lf 138000118136840) (lf 14967070879) (lf 14967070879)) (node (lf 3277079) (lf 101166881308680) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 126453166194790) (lf 7453232293481722200100) (lf 1318945)) (node (lf 14295867589) (lf 1008918473160097844) (lf 14295867589) (lf 14295867589)) (node (lf 1908841) (lf 1130496975293464602) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 7453160222693544607756) (lf 3342663) (lf 3342663))) (node (node (lf 58827831877675) (lf 16643981370) (lf 1044949473900167206) (lf 58827831877675)) (node (lf 121510062301325) (lf 954868679756480570) (lf 121510062301325) (lf 121510062301325)) (node (lf 202317388120112) (lf 114361021407280) (lf 202317388120112) (lf 202317388120112)) (node (lf 3187075) (lf 6493947549655459119124) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 1105948) (lf 8560009907512451268628) (lf 1106053)) (node (lf 11068532859376786292748) (lf 126457528238156) (lf 909828291610361904) (lf 11068532859376786292748)) (node (lf 14966972619) (lf 1035944469373550650) (lf 14966972619) (lf 14966972619)) (node (lf 2056403) (lf 1130514569895690302) (lf 2056403) (lf 2056403))) (node (node (lf 112159649513604) (lf 9329000476) (lf 6493992586751244533782) (lf 112159649513604)) (node (lf 65425170161687) (lf 1008911876090232860) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101272265) (lf 112158642618444) (lf 15101272265) (lf 15101272265)) (node (lf 14093884496544902398014) (lf 82468069883912) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 32437539397651) (lf 1008911876090232839) (lf 936856484967907354) (lf 32437539397651)) (node (lf 141300197744825) (lf 8265123224305089069100) (lf 141300197744825) (lf 141300197744825)) (node (lf 123709622460577) (lf 1130496974353940492) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309863) (lf 1071961172301299720) (lf 3309863) (lf 3309863))) (node (node (lf 2886000675) (lf 868380) (lf 855785095276511268) (lf 2886000675)) (node (lf 57729259970569) (lf 900819985864540214) (lf 57729259970569) (lf 57729259970569)) (node (lf 59930564976683) (lf 137999447277600) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391835) (lf 936836692818788364) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1089541) (lf 12886040640) (lf 828755799856988180) (lf 1089541)) (node (lf 6936768500368374268044) (lf 15033253984) (lf 8781560002974881234992) (lf 6936768500368374268044)) (node (lf 1745107) (lf 136347898544186) (lf 1745107) (lf 1745107)) (node (lf 16712130791) (lf 138002669584458) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957193) (lf 3892740107) (lf 8191147084731138834454) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 1035944469373550620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825607806998102042) (lf 1035947768177016922) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3416479) (lf 1044923081459761160) (lf 3416479) (lf 3416479))) (node (node (lf 15944730714125) (lf 1035940073810214988) (lf 828753601639006240) (lf 15944730714125)) (node (lf 1597507) (lf 981884780365135924) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 101165002874900) (lf 15504007363) (lf 15504007363)) (node (lf 3359031) (lf 118761215164424) (lf 3359031) (lf 3359031))) (node (node (lf 11611185315) (lf 12885426228) (lf 936845490656772134) (lf 11611185315)) (node (lf 58829979639883) (lf 8265042165009354391606) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941709) (lf 1130500274633703462) (lf 1941709) (lf 1941709)) (node (lf 3359079) (lf 828759097855049740) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1105927) (lf 868363) (lf 999900282278887444) (lf 1105927)) (node (lf 1450033) (lf 100059182432284) (lf 111063023042630) (lf 1450033)) (node (lf 12544308436063486509076) (lf 9150566950839874437184) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 141303956054201) (lf 765688905285599240) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10403111059) (lf 100064886734902) (lf 1044949472826425366) (lf 10403111059)) (node (lf 11585104751532957843482) (lf 136347898544156) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690034719) (lf 138001460928574) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162383) (lf 882796790993436680) (lf 3162383) (lf 3162383))) (node (node (lf 6375858207) (lf 119853881704459) (lf 1044936279357980704) (lf 6375858207)) (node (lf 46734412161093) (lf 954868679756480564) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273252903) (lf 138001058545686) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408193) (lf 7010429357724455305228) (lf 3408193) (lf 3408193))) (node (node (lf 7046750245) (lf 123157516910646) (lf 936856485773213734) (lf 7046750245)) (node (lf 1495254455082893380) (lf 9150566945342316298294) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 16040902862) (lf 138000118366250) (lf 16040902862) (lf 16040902862)) (node (lf 3391859) (lf 1044949472155336716) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1269899) (lf 105562444922908) (lf 8560289130689348747284) (lf 1269899)) (node (lf 3959873587) (lf 1035927976698888220) (lf 8560262132181328658494) (lf 3959873587)) (node (lf 14967005335) (lf 1008916276150272072) (lf 14967005335) (lf 14967005335)) (node (lf 2056429) (lf 882786895388639240) (lf 2056429) (lf 2056429))) (node (node (lf 14228299922) (lf 116557292929082) (lf 828753601236353050) (lf 14228299922)) (node (lf 96114251527134608588390430) (lf 94566456180780) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 193520556818520) (lf 138001863180296) (lf 193520556818520) (lf 193520556818520)) (node (lf 3195163) (lf 114361020841992) (lf 3195163) (lf 3195163))) (node (node (lf 53328528777233) (lf 136347495776267) (lf 8781397866791225835556) (lf 53328528777233)) (node (lf 7822338331541218279556) (lf 981901273039798324) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500755017) (lf 1130507970409906202) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195211) (lf 6272586616372495335436) (lf 3195211) (lf 3195211))) (node (node (lf 90068884478223274941366282) (lf 116561118134336) (lf 828759099868315690) (lf 90068884478223274941366282)) (node (lf 8707854109071898132676) (lf 105560230330426) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958515) (lf 1130525564072607792) (lf 958515) (lf 958515)) (node (lf 3416479) (lf 693635711173345300) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597573) (lf 11543863340) (lf 936838892378947604) (lf 1597573)) (node (lf 97318390292621) (lf 119860995244116) (lf 7453340386469849055280) (lf 97318390292621)) (node (lf 123709085556937) (lf 1008926169741606970) (lf 123709085556937) (lf 123709085556937)) (node (lf 1728691) (lf 1130531062570352702) (lf 1728691) (lf 1728691))) (node (node (lf 253969) (lf 9060728860) (lf 7231871356900223533078) (lf 253969)) (node (lf 11437512780695877238806) (lf 105561572507676) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136903762026697) (lf 9150566961834990714964) (lf 136903762026697) (lf 136903762026697)) (node (lf 17248821441) (lf 999881586956746760) (lf 17248821441) (lf 17248821441))) (node (node (lf 50031738707987) (lf 105560230330379) (lf 936859783502839834) (lf 50031738707987)) (node (lf 106115557171361) (lf 1008900881645305900) (lf 106115557171361) (lf 106115557171361)) (node (lf 8302034753247350751392) (lf 1130511268005314572) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3244331) (lf 972885277557686280) (lf 3244331) (lf 3244331))) (node (node (lf 6644129827) (lf 11543199788) (lf 1044936279626416164) (lf 6644129827)) (node (lf 119311039013061) (lf 1035927976698921014) (lf 119311039013061) (lf 119311039013061)) (node (lf 109412288176133265261609034) (lf 1130534359092019232) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539291) (lf 7453223273088327909388) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630585349) (lf 14228185172) (lf 7010555462912068419604) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 136354877866086) (lf 8781695110963702595632) (lf 8707709974640019669132)) (node (lf 1794259) (lf 7822338327135587500096) (lf 1794259) (lf 1794259)) (node (lf 16577781943) (lf 118761215451224) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473609) (lf 112159514787892) (lf 909828289865531414) (lf 3288473609)) (node (lf 9076653868811560468630) (lf 1008926169741606940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 1117012562812010586) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3547567) (lf 101166075904008) (lf 3547567) (lf 3547567))) (node (node (lf 1279038238836817932) (lf 112158642372619) (lf 936839992695898144) (lf 1279038238836817932)) (node (lf 5033746499) (lf 100064014286900) (lf 5033746499) (lf 5033746499)) (node (lf 15235326117) (lf 1130514567077117972) (lf 15235326117) (lf 15235326117)) (node (lf 3359035) (lf 999917870841004040) (lf 3359035) (lf 3359035))) (node (node (lf 3691307043) (lf 14630469684) (lf 855785095410728998) (lf 3691307043)) (node (lf 99740291233317385855918090) (lf 8265060179407863906358) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7449960551) (lf 137999849930790) (lf 7449960551) (lf 7449960551)) (node (lf 3391851) (lf 7969786150348663422988) (lf 3391851) (lf 3391851)))) (node (node (node (lf 581639) (lf 16644137080) (lf 882786895523250196) (lf 581639)) (node (lf 401453) (lf 116553870114844) (lf 127555697705030) (lf 401453)) (node (lf 121510599237829) (lf 1035933474525855808) (lf 121510599237829) (lf 121510599237829)) (node (lf 1153058410315055288) (lf 882782497342062600) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14161240211) (lf 954863185889493046) (lf 6272613645666841002010) (lf 14161240211)) (node (lf 1564735) (lf 1008900880973856812) (lf 1564735) (lf 1564735)) (node (lf 12913153249393756454942) (lf 138004682154094) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293455) (lf 972868784883023880) (lf 3293455) (lf 3293455))) (node (node (lf 14966595743) (lf 119855828156506) (lf 8191237162221244547104) (lf 14966595743)) (node (lf 11953868503918762827780) (lf 1116998268757737524) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 131407277777063) (lf 1130514567211335702) (lf 131407277777063) (lf 131407277777063)) (node (lf 3547567) (lf 936830095748923404) (lf 3547567) (lf 3547567))) (node (node (lf 3288637449) (lf 12885426234) (lf 114360349933606) (lf 3288637449)) (node (lf 114912724082885) (lf 9150593966940080570422) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976937) (lf 1130525563669954602) (lf 7449976937) (lf 7449976937)) (node (lf 3252619) (lf 6493929535256949604372) (lf 3252619) (lf 3252619)))) (node (node (node (lf 24740957921293) (lf 112159514787868) (lf 828747003898052630) (lf 24740957921293)) (node (lf 12282388627) (lf 112155286781980) (lf 972891881875374148) (lf 12282388627)) (node (lf 135254427451542) (lf 1117002667207360584) (lf 135254427451542) (lf 135254427451542)) (node (lf 2105565) (lf 972858889278226440) (lf 2105565) (lf 2105565))) (node (node (lf 1237015) (lf 119856096297018) (lf 7453250302382673575962) (lf 1237015)) (node (lf 12886466718) (lf 900814490588217388) (lf 12886466718) (lf 12886466718)) (node (lf 123710025212121) (lf 138002265882632) (lf 123710025212121) (lf 123710025212121)) (node (lf 3375389) (lf 104465953177608) (lf 3375389) (lf 3375389))) (node (node (lf 10625756950164884652048) (lf 136348771008632) (lf 7453250307880231714852) (lf 10625756950164884652048)) (node (lf 12027628456416746422278) (lf 1117009263874179124) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 991337) (lf 138002669191194) (lf 991337) (lf 991337)) (node (lf 3342667) (lf 693631313126834188) (lf 3342667) (lf 3342667))) (node (node (lf 11544125578) (lf 12885770304) (lf 855785095679164458) (lf 11544125578)) (node (lf 8707854107422429315212) (lf 981894675969933370) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974899) (lf 104465953628222) (lf 974899) (lf 974899)) (node (lf 3539325) (lf 8559982885914686996500) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 286727) (lf 3506559) (lf 828750302298767380) (lf 286727)) (node (lf 26941055131661) (lf 123158724870216) (lf 7453367404769078444074) (lf 26941055131661)) (node (lf 7449731147) (lf 981896874993221690) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 13960151157) (lf 679987) (lf 679987))) (node (node (lf 80999653353768227677749252) (lf 119856096296988) (lf 6125039690877872898070) (lf 80999653353768227677749252)) (node (lf 11363716796102272647188) (lf 7114014748) (lf 127557308317766) (lf 11363716796102272647188)) (node (lf 66526963769429) (lf 9150566957436944203852) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153058959399813308) (lf 720658405899026440) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 100615985488019) (lf 136347495383051) (lf 909828290133966874) (lf 100615985488019)) (node (lf 175926223028272) (lf 8265060173910305767468) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345490641) (lf 138004682096648) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522845) (lf 118759604551688) (lf 3522845) (lf 3522845))) (node (node (lf 123158188531870) (lf 12885426204) (lf 7231916400593078714404) (lf 123158188531870)) (node (lf 48933166964805) (lf 1035951066443415604) (lf 48933166964805) (lf 48933166964805)) (node (lf 136904835915977) (lf 1130493677161185312) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391829) (lf 6125039685380314759180) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1204363) (lf 12214951990) (lf 747678906701889556) (lf 1204363)) (node (lf 103915728511141) (lf 14228111444) (lf 909823886718713904) (lf 103915728511141)) (node (lf 123159329734856) (lf 1035951066443415610) (lf 123159329734856) (lf 123159329734856)) (node (lf 2023543) (lf 1130534361507938372) (lf 2023543) (lf 2023543))) (node (node (lf 81605370723245044590002182) (lf 94567328596012) (lf 828755799991205910) (lf 81605370723245044590002182)) (node (lf 135802505339063) (lf 109959619084316) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232909905947) (lf 1008922873220038740) (lf 52232909905947) (lf 52232909905947)) (node (lf 3219847) (lf 909811792090447880) (lf 3219847) (lf 3219847))) (node (node (lf 86871821664394) (lf 105561572507659) (lf 8560262112390119358490) (lf 86871821664394)) (node (lf 141300197630113) (lf 1116987273641803820) (lf 141300197630113) (lf 141300197630113)) (node (lf 1859683) (lf 1130534357749841932) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 127550328717320) (lf 3457325) (lf 3457325))) (node (node (lf 15235080355) (lf 119858310889516) (lf 8781695104366632828964) (lf 15235080355)) (node (lf 127557845983428) (lf 8043645207327418089526) (lf 127557845983428) (lf 127557845983428)) (node (lf 1941613) (lf 1130507971080994852) (lf 1941613) (lf 1941613)) (node (lf 3342687) (lf 747674508655378444) (lf 3342687) (lf 3342687)))) (node (node (node (lf 10000375941) (lf 14630871130) (lf 8560081965106489327636) (lf 10000375941)) (node (lf 7449485359) (lf 819749693805658140) (lf 1071961177267748926) (lf 7449485359)) (node (lf 48933972369429) (lf 8265096213702441074752) (lf 48933972369429) (lf 48933972369429)) (node (lf 1693419988264583256) (lf 1130534363923857512) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1812127763) (lf 9329000500) (lf 936856484699471894) (lf 1812127763)) (node (lf 16644513974) (lf 123152416636956) (lf 16644513974) (lf 16644513974)) (node (lf 14832853197) (lf 1117019159881777254) (lf 14832853197) (lf 14832853197)) (node (lf 3260681) (lf 972867685371379720) (lf 3260681) (lf 3260681))) (node (node (lf 4228128799) (lf 116557561544788) (lf 792721500045443104) (lf 4228128799)) (node (lf 13624713411) (lf 119852807700532) (lf 13624713411) (lf 13624713411)) (node (lf 129757943185572) (lf 1130488178931875862) (lf 129757943185572) (lf 129757943185572)) (node (lf 3522875) (lf 5682263784414951669772) (lf 3522875) (lf 3522875))) (node (node (lf 100066766635142) (lf 1032244) (lf 972878685722574886) (lf 100066766635142)) (node (lf 927853687049044106) (lf 8265096208204882935862) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523735119) (lf 1071947978631921702) (lf 8523735119) (lf 8523735119)) (node (lf 3285391) (lf 114361558466572) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205138888510980100) (lf 94567328481308) (lf 114359141974036) (lf 9740205138888510980100)) (node (lf 12886352044) (lf 100059450884124) (lf 127557308973160) (lf 12886352044)) (node (lf 972894631594852500) (lf 1116998269160849472) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1007723) (lf 693635708220506120) (lf 1007723) (lf 1007723))) (node (node (lf 46731190509573) (lf 100064887128118) (lf 7453205266386399789082) (lf 46731190509573)) (node (lf 34638576148527) (lf 8264961094718503436332) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321423) (lf 137999446966280) (lf 15101321423) (lf 15101321423)) (node (lf 3162391) (lf 93463186325512) (lf 3162391) (lf 3162391))) (node (node (lf 14966579351) (lf 123154631311456) (lf 6494001601647080685604) (lf 14966579351)) (node (lf 13758963909) (lf 109959619084340) (lf 13758963909) (lf 13758963909)) (node (lf 1108013067185963174) (lf 1130493676758532122) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3211591) (lf 6124994649384040972300) (lf 3211591) (lf 3211591))) (node (node (lf 1333122666856742920) (lf 15033172026) (lf 8191264187117543702566) (lf 1333122666856742920)) (node (lf 121510062301381) (lf 1116992771602710582) (lf 121510062301381) (lf 121510062301381)) (node (lf 1657385143260479536) (lf 1130507971886301232) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 3473785) (lf 6051225691885624573972) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548883) (lf 100064618266635) (lf 7453205263087864905748) (lf 548883)) (node (lf 26941055082509) (lf 13422805064) (lf 855785096081817648) (lf 26941055082509)) (node (lf 14027448523) (lf 112158642372666) (lf 14027448523) (lf 14027448523)) (node (lf 2023635) (lf 138004682702958) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017453136196747268) (lf 126450682527751) (lf 936836693489877014) (lf 81000834017453136196747268)) (node (lf 30239992635415) (lf 918839882200645660) (lf 1044953874765250648) (lf 30239992635415)) (node (lf 15101272277) (lf 1008918475173527628) (lf 15101272277) (lf 15101272277)) (node (lf 69826438225983) (lf 101165136265224) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 819742003734659206) (lf 900825487650652224) (lf 7969849208440028119066) (lf 819742003734659206)) (node (lf 106115691421873) (lf 918828890439909420) (lf 106115691421873) (lf 106115691421873)) (node (lf 123709890961569) (lf 1130491476795719692) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277089) (lf 104458302767112) (lf 3277089) (lf 3277089))) (node (node (lf 2617548835) (lf 14630469660) (lf 7969786163542802956324) (lf 2617548835)) (node (lf 48933166964745) (lf 8456585268) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030211084363) (lf 138001058627616) (lf 61030211084363) (lf 61030211084363)) (node (lf 3539285) (lf 7231844329804901122060) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597587) (lf 12885426183) (lf 8191102047635353419796) (lf 1597587)) (node (lf 130304007577741) (lf 136354072559706) (lf 936859784979234864) (lf 130304007577741)) (node (lf 5704933395) (lf 126450951569466) (lf 5704933395) (lf 5704933395)) (node (lf 8523800679) (lf 138003608223814) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695879) (lf 1116987273641295883) (lf 7453277321781414592534) (lf 1695879)) (node (lf 100617327796375) (lf 1117004865827602460) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696389844703002650) (lf 1117009264277127252) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293443) (lf 87965628104712) (lf 3293443) (lf 3293443))) (node (node (lf 981871590588432522) (lf 1035937874786959432) (lf 738678304516898848) (lf 981871590588432522)) (node (lf 9445602264933595480224) (lf 900819985864507444) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1892579) (lf 1130494775867523092) (lf 1892579) (lf 1892579)) (node (lf 3473717) (lf 999910174259494920) (lf 3473717) (lf 3473717))) (node (node (lf 1351717) (lf 11543756844) (lf 828759099599880230) (lf 1351717)) (node (lf 58829174317131) (lf 864791192469504054) (lf 58829174317131) (lf 58829174317131)) (node (lf 893005) (lf 1130525563267301412) (lf 893005) (lf 893005)) (node (lf 3490145) (lf 7453250294686092181516) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221666949) (lf 15436144742) (lf 909828289731313684) (lf 13221666949)) (node (lf 4228243495) (lf 1035922479140667420) (lf 972885284000301124) (lf 4228243495)) (node (lf 12544308436063486623764) (lf 954868682575216704) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 136905775325369) (lf 720652908340805640) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10403094675) (lf 8456142859) (lf 114359276191766) (lf 10403094675)) (node (lf 32439015923739) (lf 126452293746716) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 137998776573974) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 792724797103849480) (lf 3244301) (lf 3244301))) (node (node (lf 6375596059) (lf 116556688949259) (lf 909828290536620064) (lf 6375596059)) (node (lf 1017928978064244931) (lf 8456192052) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1892455) (lf 1130496975025029142) (lf 1892455) (lf 1892455)) (node (lf 3309887) (lf 6272559594774731063308) (lf 3309887) (lf 3309887))) (node (node (lf 1035927981061849222) (lf 112162400469046) (lf 7453340380972290916390) (lf 1035927981061849222)) (node (lf 1679437) (lf 954863185017077814) (lf 1679437) (lf 1679437)) (node (lf 69826438291535) (lf 138001058709546) (lf 69826438291535) (lf 69826438291535)) (node (lf 3457393) (lf 882782497476739084) (lf 3457393) (lf 3457393)))) (node (node (node (lf 352267) (lf 100064886702108) (lf 1044949472692207636) (lf 352267)) (node (lf 3691421747) (lf 954863182198259740) (lf 8191237178713918963774) (lf 3691421747)) (node (lf 16577716441) (lf 954873080621727816) (lf 16577716441) (lf 16577716441)) (node (lf 1007725) (lf 792714901499052040) (lf 1007725) (lf 1007725))) (node (node (lf 10182981046450943836164) (lf 105557411708939) (lf 6493992588950267789338) (lf 10182981046450943836164)) (node (lf 69823216705567) (lf 918828887084318764) (lf 69823216705567) (lf 69823216705567)) (node (lf 1008928926708908190) (lf 138000520839176) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293463) (lf 855780690384781320) (lf 3293463) (lf 3293463))) (node (node (lf 35736342749213) (lf 1117019160485757030) (lf 936839992964333604) (lf 35736342749213)) (node (lf 117111747289221) (lf 112157300195380) (lf 117111747289221) (lf 117111747289221)) (node (lf 8121032807) (lf 1130500273828397082) (lf 8121032807) (lf 8121032807)) (node (lf 3408201) (lf 936831195260567564) (lf 3408201) (lf 3408201))) (node (node (lf 58827831894059) (lf 1032250) (lf 8191327237512327004198) (lf 58827831894059)) (node (lf 130306155323533) (lf 981890277923356730) (lf 130306155323533) (lf 130306155323533)) (node (lf 974965) (lf 114361021456432) (lf 974965) (lf 974965)) (node (lf 3219847) (lf 828747003763834900) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 229387) (lf 6125057704176870785044) (lf 1138821)) (node (lf 11068532857727317475340) (lf 13691076684) (lf 114361558761520) (lf 11068532857727317475340)) (node (lf 16040714443) (lf 116555346772026) (lf 16040714443) (lf 16040714443)) (node (lf 2056371) (lf 138002669486142) (lf 2056371) (lf 2056371))) (node (node (lf 918828891447050372) (lf 136348502523932) (lf 7453223278585886048278) (lf 918828891447050372)) (node (lf 65424633159703) (lf 1035933474257109020) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711950553) (lf 1117004866230616140) (lf 16711950553) (lf 16711950553)) (node (lf 14093884496544365527102) (lf 909809593067159560) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 50029725442067) (lf 1008911878976176192) (lf 909811792090808346) (lf 50029725442067)) (node (lf 106115691323553) (lf 8486484153190006341676) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345441441) (lf 1130500272888872972) (lf 141302345441441) (lf 141302345441441)) (node (lf 3457321) (lf 107756837699592) (lf 3457321) (lf 3457321))) (node (node (lf 3422871587) (lf 16643981340) (lf 882806693040783396) (lf 3422871587)) (node (lf 57730333745161) (lf 954863182198292534) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030076801067) (lf 1130514567882424352) (lf 61030076801067) (lf 61030076801067)) (node (lf 3440987) (lf 7969714092754625363980) (lf 3440987) (lf 3440987)))) (node (node (node (lf 872488965) (lf 13422878792) (lf 7453250299084138692628) (lf 872488965)) (node (lf 8707709976289488486564) (lf 136354475212896) (lf 972891880533196848) (lf 8707709976289488486564)) (node (lf 14698586323) (lf 7822320312737077985344) (lf 14698586323) (lf 14698586323)) (node (lf 2040055) (lf 1130522267282505802) (lf 2040055) (lf 2040055))) (node (node (lf 2214731789) (lf 105562176487476) (lf 855785094336987158) (lf 2214731789)) (node (lf 9076653869361651925142) (lf 116555346771996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066907) (lf 1035947769519194202) (lf 122610245066907) (lf 122610245066907)) (node (lf 3449251) (lf 747687700647411720) (lf 3449251) (lf 3449251))) (node (node (lf 18143888187405) (lf 112157300195339) (lf 7231871362397781671968) (lf 18143888187405)) (node (lf 4765294659) (lf 1008906378532012084) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 1130507970007253012) (lf 15504007331) (lf 15504007331)) (node (lf 3408183) (lf 122059750096904) (lf 3408183) (lf 3408183))) (node (node (lf 11611185285) (lf 13422362676) (lf 7969786164642314584102) (lf 11611185285)) (node (lf 58829979607107) (lf 9150485880549023481910) (lf 58829979607107) (lf 58829979607107)) (node (lf 1941677) (lf 138001058676774) (lf 1941677) (lf 1941677)) (node (lf 3424615) (lf 7231916387398939181068) (lf 3424615) (lf 3424615)))) (node (node (node (lf 73735) (lf 1138794) (lf 1044936278552674324) (lf 73735)) (node (lf 4362477615) (lf 3892740124) (lf 13960151110) (lf 4362477615)) (node (lf 119311307530437) (lf 981890280339488832) (lf 119311307530437) (lf 119311307530437)) (node (lf 136904835801273) (lf 792710503452475400) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12013723795) (lf 864791193073483830) (lf 8560262110191096102934) (lf 12013723795)) (node (lf 11585104749883086422042) (lf 819749693805723692) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825498701903) (lf 138002266234954) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211535) (lf 91264163037192) (lf 3211535) (lf 3211535))) (node (node (lf 10805829787) (lf 119856096428122) (lf 855771894828744736) (lf 10805829787)) (node (lf 97926090784102505085681668) (lf 981890277923356724) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 56631493189671) (lf 1130507970141470742) (lf 56631493189671) (lf 56631493189671)) (node (lf 3440961) (lf 7231790286609372577804) (lf 3440961) (lf 3440961))) (node (node (lf 3288653833) (lf 126456051843126) (lf 7969876236634862157862) (lf 3288653833)) (node (lf 1495254455082893324) (lf 981884782781349942) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1958094) (lf 1130514568553513002) (lf 1958094) (lf 1958094)) (node (lf 3424627) (lf 8560262104693537964044) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1400971) (lf 109960223064092) (lf 8781695095570539806740) (lf 1400971)) (node (lf 3959840803) (lf 100062672109596) (lf 114362363199556) (lf 3959840803)) (node (lf 135254830153938) (lf 1035937872572366920) (lf 135254830153938) (lf 135254830153938)) (node (lf 2056413) (lf 81368558239752) (lf 2056413) (lf 2056413))) (node (node (lf 116558232961156) (lf 116553870163979) (lf 747682205236772890) (lf 116558232961156)) (node (lf 96114251522628260181950494) (lf 864785694911365164) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1585320401457315872) (lf 16844898312) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244315) (lf 972874282441244680) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293661) (lf 136348770959466) (lf 6494019616045590200356) (lf 53330676293661)) (node (lf 43435608825923) (lf 1008922871206674484) (lf 43435608825923) (lf 43435608825923)) (node (lf 8121032807) (lf 1130511268944838682) (lf 8121032807) (lf 8121032807)) (node (lf 3244363) (lf 828747003226963980) (lf 3244363) (lf 3244363))) (node (node (lf 90068884532267570048622602) (lf 119859653066816) (lf 7453277332776530870314) (lf 90068884532267570048622602)) (node (lf 8117504253868195217548) (lf 1116998268757737530) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1007735) (lf 1044931878425788464) (lf 1007735) (lf 1007735)) (node (lf 3441021) (lf 7453178241490100633620) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1138823) (lf 425991) (lf 8191093040436098662420) (lf 1138823)) (node (lf 130304007577771) (lf 123159530176596) (lf 8560145030894435418160) (lf 130304007577771)) (node (lf 1008921229322191048) (lf 1035947767908483130) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1126035161941164210) (lf 1130534361105285182) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 385041) (lf 8455946251) (lf 7453232285785140805654) (lf 385041)) (node (lf 101717107957927) (lf 918844280247222300) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904298930377) (lf 981901275455766612) (lf 136904298930377) (lf 136904298930377)) (node (lf 141303889002688) (lf 720660604922314760) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 85231410240267290920763402) (lf 105562445267008) (lf 7969903251635556663322) (lf 85231410240267290920763402)) (node (lf 106115557105825) (lf 1008900882987483180) (lf 106115557105825) (lf 106115557105825)) (node (lf 9445746397716005191840) (lf 137998105100300) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3260715) (lf 1071964470836232200) (lf 3260715) (lf 3260715))) (node (node (lf 11208532131) (lf 105564659515436) (lf 7453340379872779288612) (lf 11208532131)) (node (lf 128107132035269) (lf 100062672142390) (lf 128107132035269) (lf 128107132035269)) (node (lf 109412288176133265261609002) (lf 1130494776941264932) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3162463) (lf 936838891842076684) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1409392645) (lf 14227767307) (lf 792714902975676436) (lf 1409392645)) (node (lf 8707709976289488437388) (lf 15436071014) (lf 104465953243198) (lf 8707709976289488437388)) (node (lf 1728707) (lf 8265060184905422045248) (lf 1728707) (lf 1728707)) (node (lf 2023607) (lf 138003609157726) (lf 2023607) (lf 2023607))) (node (node (lf 3288604689) (lf 116553870114827) (lf 1044936278686892054) (lf 3288604689)) (node (lf 136902151184567) (lf 119853881704476) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029609626) (lf 1035951066711900256) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3383707) (lf 855774093314916360) (lf 3383707) (lf 3383707))) (node (node (lf 1279039888305586188) (lf 981901276059746388) (lf 7969741125347505913888) (lf 1279039888305586188)) (node (lf 5570617411) (lf 105557411708980) (lf 5570617411) (lf 5570617411)) (node (lf 15906709669) (lf 138002669142036) (lf 15906709669) (lf 15906709669)) (node (lf 3391803) (lf 1044953867785797640) (lf 3391803) (lf 3391803))) (node (node (lf 3691372583) (lf 15033172020) (lf 882806693175001126) (lf 3691372583)) (node (lf 99740291233317385788735498) (lf 918834386655871030) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523735147) (lf 1130514568285077542) (lf 8523735147) (lf 8523735147)) (node (lf 3441003) (lf 8560081960708442816524) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1237127) (lf 1106046) (lf 936856484565254164) (lf 1237127)) (node (lf 4362477613) (lf 119852807651356) (lf 130854232637510) (lf 4362477613)) (node (lf 121510599237781) (lf 9150620994035402981440) (lf 121510599237781) (lf 121510599237781)) (node (lf 1121531562716496056) (lf 76970511663112) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 7748434236364146507923) (lf 981884783653765174) (lf 828750302701420570) (lf 7748434236364146507923)) (node (lf 35738356244535) (lf 94565113954348) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913288357932668928030) (lf 137998104625160) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3326223) (lf 1044926379994693640) (lf 3326223) (lf 3326223))) (node (node (lf 10671579287) (lf 119855223881739) (lf 114359947280416) (lf 10671579287)) (node (lf 13490495683) (lf 105561572507700) (lf 13490495683) (lf 13490495683)) (node (lf 135805324288167) (lf 138002669158422) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178821) (lf 7969660049559096819724) (lf 3178821) (lf 3178821))) (node (node (lf 7046832165) (lf 13422362682) (lf 972868784883286054) (lf 7046832165)) (node (lf 121510062301387) (lf 1008906380545622070) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449976881) (lf 1130531061228175402) (lf 7449976881) (lf 7449976881)) (node (lf 3375481) (lf 828744804740546580) (lf 3375481) (lf 3375481)))) (node (node (node (lf 42333143965709) (lf 116557292929052) (lf 7231817313704694988822) (lf 42333143965709)) (node (lf 100067571941522) (lf 116553870163996) (lf 999913479639646276) (lf 100067571941522)) (node (lf 135254830153878) (lf 954875278302806092) (lf 135254830153878) (lf 135254830153878)) (node (lf 2105533) (lf 999880487445102600) (lf 2105533) (lf 2105533))) (node (node (lf 10256632915856606773254) (lf 126453166161978) (lf 828759098794573850) (lf 10256632915856606773254)) (node (lf 105565935550622) (lf 9150485875051465343020) (lf 105565935550622) (lf 105565935550622)) (node (lf 123710025212113) (lf 16846028808) (lf 123710025212113) (lf 123710025212113)) (node (lf 3391773) (lf 107764488110088) (lf 3391773) (lf 3391773))) (node (node (lf 87046201075363972919820304) (lf 11543085084) (lf 7969759141945038684196) (lf 87046201075363972919820304)) (node (lf 98531217785703672605851654) (lf 116556688949300) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 860233) (lf 972862189759823898) (lf 860233) (lf 860233)) (node (lf 3391821) (lf 7453178237092054122508) (lf 3391821) (lf 3391821))) (node (node (lf 94569476931722) (lf 136352327729216) (lf 909828291207708714) (lf 94569476931722)) (node (lf 8707854109071898083468) (lf 1008916274136809530) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1007699) (lf 104465953677374) (lf 1007699) (lf 1007699)) (node (lf 3359103) (lf 6051252713483388846100) (lf 3359103) (lf 3359103)))))))
set_option maxRecDepth 524288 in
private def p35787 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35cc9c880c727314e56039937f00c2158c18080b305160ac49af9393272a35cc6f282470802355402c80c7272e02f49cdc0a727331b64082c6ab0dd604129cbc6150c1633fc2088480a72b35540a58d72a72701b40378d6ca70701240dc533da67a4e0a9c5c07326694e063f686e6a67b4cf4039937f00c2158c0a0816902ca05840ad938b00de09349c981c705464e029c9cda31a96359c6c38daf017e10349acc05926b14ce605393390d814e466aa8e0d00b21034053538f80c24e3615181c6a71701840e382a31b9d4e263e386f8a70f07741028cfd270b0934037866d080e166458c81f50e361a9c36b80a7017e35942548d9aa7070c041518da5270337940ee8cf0a6fb00b49a880310cda02c40b48165079a35446a58d471aba3584102859909522c6299ec01b0cf219d4039937f264f08dc04945638cf219d42b1933d00e64c9c9b9937d046e4dfe0d18200a6fb4dcc9bb8e0ea6f7153c1c15379860605ea9bbc31105460bea9b9d3271b6237240e98d06a6d30c0c14582faa64f4cf42b182291bf64c9c6e481d71a0d4c9e030819f264e071a9a3c14b01fd1a8e35186e702014cf699e80a9268d4cf6693856326e24d946ce80b700d64dcc6f09369268e02b40b4816502c239146b18d850266031c02c9325267a4d5405382491b92071c14580ff0dce1ba435186a70e121bd40be8121023e134c0f78ad2a68f158c9a39370a6d3158c9b89369268f4d1c17e53699a4e158c9b893651b3a00b49a88d8502664dcc6f086790cea08f40cf8dc90492016c01880b7267a01ac33680b102d205941e68e451ac638ec99280c709524da29bac7ef0de94dce693856326e24d946ce80b7267a01ac101866d043608046d8802d006201049a88d850266021c36586a30de64dcc17e80b102d205941e68e451ac638ec06384a902414dce2b1934726e319e433a823b047e4dbe03b81a104014db61f08e40a6d71fb43b253698242029c37a93678fde1b5a9b2c15b062e0bf22b1c5631c1d1de637c87c70ef14d8e384817ca6ab031c02c9354a6c302fc0bd80a726721c229afc66d025701d40955337a66e04cc0398d26a647185c305805f00c20ae499145638ac637ec1888264a6bb056c18982fc8ac74d146f08563040a36c41038d2700924d6e0398092a6b3031c9abc0a726ab1b649a9c6ab0dd604029a8c16126554d3e066810ea69b1bb43e38712a6971c2c9a4c7ef0dc54d1e1888e0ea68b01dc0fe52d587c20f2238ac07925a91ac63588714a687200c3dec7f50f794d06152810ea67719b499d533f854a0c4c17d533d828219b40a181451b0a358c723c0752675158e2b193231c8d4cee06a812ea6731fb436a5337826204cc6a28d27266b011c0495325881238ca991c0ad0601391e2b182fb1a0e383c1888dfb03ae07746e48b27961236c2591c0611613067c0e345639a0e158c339860b1612391c32d82a303b63722586c46101ed2c262b193230cae383a3e7c5e70d731ae43e745638ac626b42b693230906198c16e89af15ff18a434992a30c85158e2b18aff1c8e19d430985450c1615bc2b0866d15f622ac5908b1706ce0d7c9928b0895ff15ec72345638c2619d42a28e470c162c3457f857916464c9c2b14b0d916219b458d8b2706ce0d7c5865333803a00c40dc53318d264cbe3ff86bf0fe31fc43384b0d961a4c961e583b31c754c8e9929322a65b19dc30a836908c54cae336932980ea04ba952c62925494c9e1518e0ea64b0a9470753238c2a182c23e5321892e147a979c48b0af64bca1b2c3650e77133423146bd8d7a1cea982d3050e794c7e249865ca63b06940d3861e8d771aec3f4531b8c5615d43215319823204e298bc6290e594c563f093138fea1caa984c67109f24c243f953118c721a6c15f865ca61f18c434a530d8d7e1d4c184530b86120a6c3a9873590021cd2984c7f50f551cb633286948d6f1cb418486b70ead4c1e3ff930590021ca2976c28525af19c496b872c8d6b1ad43f992eca6071884323530184de070414c47d78fae18223c4c7e50f114bfe3cd87b10e894bf63c2879390021e4a97dc6b70e720a6a97cc70125ef1f9439652f58cca1a442f287ff10021f22979c6430f5b13d43f187e50f594bc62a292ef8d02118a976c5af0ce107ee0d0822103f54bae33e86850992062c0c2815b06554ba606880f0a5cf033407852e59e6a3ce41c68f22a5c718dc32f52e185b21a1a96fc0b103094b763b592db8f8e1bb296cc0ab015e00ca96bc7e50fed4b5620a83cca5a718dc32c52d18cae1282967c15903054b3620c80b2a597183430c847aa59305640c2479f8fda1e7a963c0ad030d4b1628492c388221092960c32104d511fe23f860f08f1146628c85110d0d4afe28384ff0d0d4af667e84a91a0514060ae8183030a1a742808686a57301e41a392b8a5770574284841109dd4ae61ee840f07894ade33883070fe61fd43aa52b5895a19c43c992b390021fc2958c6710e4e1f443fc52af8c2a4ab62dc92ab89961a1a25ac66909b212d42038690a55319a41d984b2a54f188431486650ace15ac2b685bb254b191434992a38fbe4a8640087fe82530374094529f8c4216042458648a53b18843168646887710e421d8032a53716c412f85eca53319ac13a82df05a14a5e0d181cea52b16bc1ea529383820792321c6210c85) (ReplayFast.packedGroup 6 0x35a4154847d27ae35bc6b982ef03c6360c668865727f61cac52153fba8324f5c6b78d73288635d40eb8d6903c6360ca01855d0ba51cae520941b0fc21fd4395940713854f5e672943d27f650f41778cd12832185c305944b056e0afc52189eb1482270c13882850e661d743f593d6a8970bbc69580cd289635a40e98d67289b0134078544ba8320aa46b9543da87a0bf40b281691b0235cca0882caa893021ca23c7210f4a1b4aa22c22904c9510e1519365287150fea07875685df270ca1f82ef2883198c52189eb13fa0b84982543f85de35cc67281dd03a635bc6b49377287b35d4a1dca4313d60b844fe42ef99ca50646b982bf01c2334452189eb10aa270c52082ef0fea1f849ebc57d28350bbe138805719a2506414586630e561cfc14182d305ae06c40d981d305da0bbc0fa8d690e3a0aa43ee8d470dd64f5aa1ccd6903ae35baa1bc9c3286b288c0748994a8670e2c6bb46af8e42004c3d286aea86308a4134542f8c8a50b633887e10fea1fcaa15c72f0e2f1f4438b54298f8e1b6aa0cc9eb283227641758a42a84f175c6c254258cee19cc9f68520a847175c6b146bb8d761e32a10c1dd1acd507e18882faa83718a43225419a832380418081611ae55066a0c941b060150769a9871ca83750640b0816502d23604a0882c6a833502c6ba935f058e03f40b194111c35505e0ab935e8d571aac6da47958fea1e52a0ac5830a8d504e3168645053207641835411899e19b43058615148628b42698a35092e11ea986c263060d1cf6986873ca81f1f943f1540d8dba029aa05cd75149a355a3c3c7f50f0d5026312940784e20a12a02c3cd1c294fe61008dd0a7ef0c0c9fc93f71865500e6c2866d18661a3c6c09401a57635f29ffc48f08c94ff69fc8bf4a7f70c446b953f9a7f20b7c1758c64a7f32f941708baaa7ef0b8c5cf45d18a9e17429fac27105054fce03a81fc949b057c52653f180ea19b4067812ca7df09d417582d2a7db104c2eb47ff90021ffc98b46e38dc61fbc36153db9ada16646bd499d84aa4f6c456899d27d94f6e4ce93db27db36dc0eb8cf0a57b4af467253dba7b60c04158860b0c2a4fae24093e78832175a9edc60b0c2a05949f35351882602ca4ced3db26a24fac151899d1ad14fae9ed82550d564f7c18053e9881236f29f3c16909014d460b09351060200b400c82a319d606e49f2c1dd1b3d4f8e2eb86aaa7c3033c9a8533581524cd2696cd2d27c234240988d0ca7c304dc0998d2a9a5b34b46b281351a1d4c163129304a7b74d749ed81d7279a339c024804d19be338409b897ea683017c0b29340a7b74f6c9a881d719ca267633689a7133a04644bf53df8162175a9edc02d27b54f7620085d6a60b09c498253db83724f329dbd3b71a8e050c6a446a784aa1a9a9ebc0ff018e030c69545cf80b61b6c38980a70b9e070a590c1f5014e4d9c38d47198fda1c62353c5630d56075c353840b19ed1a9e2b186ab27ae075c05f805b048e22b49ec8ced00de029c36b86a70e364f6c12e86130c1633dc2ac856b16414f6e0ca806f048e080c9b881f50b3233f496a8cfea7b301dc0fe937104464f329ebc6ab26ba075c67353d58cda0f249de83cf27a700dc04453d18fba1c429e7c0c727854f360e881d719d11b163ee86c48d571aac9e4c165054a0c02355c8ad270e4f243368d4d0d5605140a98d891b8a4aec6e0538780d201b40378d691b6605849c353c9817a33aa355c8ad1a9a01642b193c5048e029c36c86ab0dd64f229e5c28b27854f269df93c780b204029e2c40b1b794f0e02c939aa77f030406393bea60b0a0c98282d2a783200439e53bfa6a235a29dec66d00f20f2468f83e11c554eee05f80bd19cd4ee63128283262a19129dbc145029635929dac6170c16056c9ae82b906014ece6df85591c511b363f786cca76335a42ac8d78a567182433892b30fa54cbe9978694a75f188499793168d7f1afc3ff872ca75b16f465d4b258fde1c6a590cb2516414eae0a18133014e02249d4c6d50fda1b2a9d3cc310b7e30ba592c5bf16494b5620792d4a74b101c2058e288d671db405386b30dbd4e8e36c80a6a7431f743b4539f80b601746de5397831a08029cac55927194b56039866d25a94e4633c86730c2e182c15c833305f54e3619e8382a70f4cac0168200a67b102c6f4533b8b320cf425483be949b01d499d48ada67a4dc49a28563149a22b46e74de58cda10346ec92bb1bb922b62b1933d149a19e4339806f1bca22b419982fb05fa0a2c158814102d205849c848ad9bca158c99e8a4d26e2056c180828b056234646aa8061270e052c06380590172081c126806f115a02cc200939a915b01e445685991c094e1e9af8d729bcb158c99e8a4d1bc94e1603c937d881e02ca526d371268a018433682a326ba0c040e380a9016205040b48161006206340cf83cd26fa4e146c68d6f1a2e368c6e58df51bd604cc254820b14994e1602c938d270e4e1410282071a214e1e02c93871b554e363368d151b4235b46c58dd71bba083c09984a914994df60b280a9268a4df46a7533d80c24cf40cf938d0ac619e43399395028205a40b2816102b60ccc17d828b272d4e669cc80a6a73b1f74375539780e64dfc9cb8de4a723091c6aa8d8f1ae6016406380bf01fe4e449ccc6eb0fba1b629cbd3931aaa33c402c8247017a)) (q (ReplayFast.packedGroup 6 0x504058805700da4e446c6946528ce06541668ba305e21d2c3a687dd0f8e1c442e781c30ba236729c8c1d303ae0a444e482cd1b464e4419086a3023229a29c8cdcf283636929c3c223006a4e446c881d71c02379c1909386a77f16646e8539181fa00d411193b503ae363ca288d8c9a5f05740b48d90974f2e9c1818223006a03f40eb9387276a34ba9c3c26b1bcd1f563fa87d50c112e9e11180fd0c2e182c16e82bd174d4d5610181f29a5f09ac6c64d199b0205746b24ba78522272417089da8e2719b4a3582df05c63092351c66d174e315c1758bee844700d46c4815d01fa51da01ac6a3006a088c3898d190516507c6db4d198e261a8c01a822302d237149f493bf270e51e46b480bb028202c402b94030fc61bb409987c71a261b6ca2780a71b660934a214713806a1a8c111816d01fa02c46da93e32721088e38982231a321bb43e386db017651e40a0805703ae06fc6b7806d014e37c499e93ed1bf534660a081d328f2015c68c8d6702020304061944d1a5534660a080c702011c4e111828b02d2507c706871303a63692389d4791ae601b405d8141016202a402b941b284a373c0bd935504921c3c05387c7080a102436893d51c09088ea3c81d7044635bc6b983112905088e0a081d70176015c03680c728061f8c37681330f8e520c36d871303a652041888d192862369201ac6a3017651e40a08057006a088c0eb8d2f1aea379c06394030fc61b9c09987ed27a6346c3608067286200ec6d34d2f844600d407e86170c160af435194790162184c69783ad0bae36149d8856b28a716fc5f14d2f828202ec12781d302da02c402b86790cda19cc03680c728061f8c37686eb0f8e1f74a4186db0e960cbc05382f10bae0b3408c94850b822f4a111c03528f21a8c0a080571ad236e4063940328a61f8c3758d1302621f74697874b266a088c6d9824b290f0b34178403582da03f4a3c86170c160af4351814100ae00d46b48db900da031ca298d13291e04c469793350406088c6d9824b059a521ca188d9f032250740f95487a8f235a46dc8db3059a19e4339832f27fa2fe49ef85bf1b91088ea278223290d523ea298d1328f235a40a080a900ae512c1668db30402513c0d09487a7ca36d2a29d4791ad201b435180bb028202a402b813302f6512c38782cd0f8e36cc36881fd040600dc043544b818e01b4a2946a38606512c14582fb290e00d61488e1727a651e46ba80c70176050402b803500ce1a8c3604035815200d401b803d1a36523470853f9815206340ca93f8a7a70e1470b93d31c220e2c70953d3a8f235d4063806d01760504058805702021b9c3f686cb0e12523c0be84f1083e0f3c1f593d31a35523e0548131026634dc68d8047291b0fac04a548b87d6107aa43c30328960a2c17d8db905be0b8c4f75453823e4d4e9a986f6a8970c0c05d94790282015ca418d6900da500c37386ed0fda1f1c36586db2896029ca458d9f007607746da8db704ca514c10194871a25522ea3c8d6900da0c0c05d82571b6a50c41328d130406522601b9486a90751e40eb948304d635baa41c14103ae02ec02b806d28061bb43e386db0e26520aa43c133010d52166f0941b1b61520e0e9826b290305040588da3032a092405381c3267a153ca3fc5db1bf551f612582411bcd51ee1298de0a6f750ec5848da0839f02c405680a90cda38541e68e1300620cd49bd81cea8f3058c52694778c1618542404b09815a2c22593c28b015a2c9a718d46f1b520784718547587160dfaa39c54f039151c6181826aa8df02c42ae85daa8db1034992546b8cda2f5c1708b98a8d31f1c3a654679b16506c6c35465817602d46c394311a1d518e181946184060992a2fc4091ab551769bc8264a88b02ec05a8d651a1a0c84a225427a73a1bda9b3c013014e4d9c352536f8f4a1c826d1cda326de372a36ec1950dba0bc417a82cd0d1e509a36ec74b0e9e1f743d287110dba070c053854f081a17649925459a8b23612a0dc1a12835516e1e68daaa8b30b346f05457879a37aaa2ac0cd26811db63a8876ca8a7513c6d9824b1b725146188826aa89f01cc10e81fca89710049e294438bae37229d4d3a9014d510636b80a6a87b372c1668de6a87701dc9bf5429a87e0c2aa12c13328623462a0dc077043607fa9c7c19f271d5046166811ea817015c05a808700ce501e36286cea807031c07f53fb859a07ca9ebc06f03e5360ea1480a69a831884a0d464785c20c1a1d6c2ef282e0bbc6c1816302c205040588647060629343368a43145a270c9eb83ad28163584269868f146a50946b143ad85de01d433683ad018204b21d6c0bb0cda28b442a89eb1486015c177807528320a2c33b861501fe1b9c37687ed0f8e1c2436d87e30302134c0968e1b005e033c17683cd1a82029c71c8137286a0eb46928469142e0fac71f53d78cda28b45218d911b36134c3478a35284a36726c1d35f05dd3346401873f8fea1cfa3f1c057017605140bd80ff0e574e7438646958f8e1c7a323d43b13fa191c18381dd2882270a323c66d145a27ac52182ef149a19dc33186730eaa1d5c3ad87f50fca1d7439f87e310120b4c2fa85fd0d2a133ca0884d3148228d432384830a3d0bbea0c86790ce64f5c6b782ef19ca075c6b98d69054635d4197943a85df33949eb8d6f2832182c30a81d71ae6) (ReplayFast.packedGroup 6 0x2c9a0e7c035287622b446c85c128f24e4c0a080b10152015c33681cf041236146ce945902b205746b18e45018e4c9405386d70db21fbc3ee86f50ed204942548e3b079a38cc19a834706fa0e2c713420980ae51e401a85c1115a50ec46c81cf2726050405880a90cda082466785990446029c36c87dd0ed2165c57a8d7b079a35e466ac335068e50cc1be4597844602c405480570cda1a3c2e4834302ba365c1e68d95066a0d1c1bf838b1b250d0e05880a900ae19b471c83cd1c5e0cd41a385968447088c206834295eb0b342e09479006a50ec9c9814100ae182c30a80a70db61f1c3a682f70516314ca1d86790cea2c246c38237040a2bd2667c60b0c2a362c629c15902ba1202104d39302820bbc9fb828b0412362c6f281590d134f3c6a7420982820b34619868f04121c6c3f786d7014e088c1a1c40b02ba38ba104c25903ed073ea1d9393028219b433180639a5e36446ba8cd51c3e374470d815900c6355c05380c70dae1fbc37a871b0eea073c2cc84a9077e0d0c65d8011024a0d1434481f5059e082495941cf8282018c05386d90fba1da49e581ce8b8f00d4a1d8dd128f24e4c05880a900ae19b401d8191002607d419a85992809170613180350162175c45686730cf205b4197825d28762364a3c86750b8e17046c28de115da08dc0cf8035287651e4a2c8d85028202b402b81c71c1e0a2c15482f11ac61d2c06381048b8300d405880ad015219b40ee85c1038e4dec9fe8031033e1664a2d45c1a8f200d4a1d93930282015c2e080a70db61f1c3a686d50fda1c24336828b05ea0bc42df82ef18a604640bd45c7a8f200d4a1d93930282015c6ba8e1f0b82333c05345c18b82171c6324ccf83ba1b646d38ccf0fba2c246ab86eb0516500a99bd3a51c66100c71d4e019c36059c6ab4dbb8daa029a6b3d2d51c292bb618282cd15d9333e6d38e0105522c2246cd47d048a374201ac0b10bae00d2031c4091c2500d601a816500c61b7636e825104a636e236ecdc9049e387a031c8d9006a05640b286dd0152018c6e48d9d1c3e39146678de1040206840e98db0999f51e46c2806d0282015c99280a70dae1fbc38d86f5016202a433682cd032a07cc1019337023e048c00184a91c760f241e793ab051b349c96a8e4080c7236401a81650dba51e40318dc51c3636041468ddd059a333c2058e2e999f0a346ee819528f236040368141016202a402b866d014e1b5c36c87ef0fba1c6c3b481f90b3238e41e68e2f066a0d1c2ac8597a8ea3892146c0a9040206840e98dae80c7236401a815902ca050402b86790cda19cc2068597065e018c667806d014e1b643ee8769051a36ec6c48db91b7e36d43478d669b77075c0e98da29acf0c142548c56999f51e4a1c40638b2e51e403194388b2f103446c9479028202c405480570cda165c1d68d69199e4e4c9ed80a7079a1b649d88d79066a0d1c3ee8d770ed251d2667d479174f506c0e98d668b2f103446c803502b205940a0805700da029c36c86db0fba1f1c3b487a300c60a342cb8d91077a365a2cbc40d11b2050402b806d014e1b643ee876900c60a3436d87c70f461b543f686cb006a05940548ba70d1e165c2548dd703fa513c10194891a412e9e03680a91ba207f4a2782032912346a2cbc14109c10ef634784a909c10a4e3368dd11bae1a3c2548cb6851b02c405480570cda0f340188335068e08046e98db3077a3752031c40d11b2050402b806d014e1b6c3e3874d0db21f743b486d70fde1dd438d86d50fda1b2c01a815902ca02c4054866d0c26182c14683c9079a15ac1e7833505260d1c96a8597174e018c68f813327a92e9e0368dbb1a2600f4099808880c701b402b855906fe018c1c593ab1a39165e02b8d891b2a364c1dec55928e90a4e01a81591b321b7401a81590ce619dc29080a901620594206814100ae01b405386d70fde1c6c3ba86db0f8e1d3414686d50fda1b2c70b868f059a0bcc6188c2d02ee4f542ac8dc0851b01b420681410cda198c1468db927f2335470a84a90b3230840fa8cbb077a0efc1678689174d0a3633686630d1e0b3461282f7186612a425385970b2236fc66b8293051a4aca2e8c66d0ba2364246cc03502b2059436e94790cda02ec05e80b51aca36446cd8d9d1b1a343c6cc944f25aa362c2e8cd97059a16642548c20806b00d40548d4d0ba2353c10081a103a6352a2e8c0350162508c01a8d4d04921b746b0945f0ba251e46a3806d199e050402b866d0cc623646ae84a90b3232ec61086890d1e0b3c6ab93b51a9202ec05386d70fde1c6c3ba81f5077a0efc5d3c5b306860d1495948d98ba251e46a3806d016202a402b866d07920f346ad83cf005e007419a83470ab2356401e838b06fe1d943b387ed0fde1d7c35283570026111406280f31a511b7601a94790c2e182c0b48167057a355c6a38d4d03ae074c6a88d4b2836353c16693df1ac61b740e08ba30b922e7a36ec03502ce35340eb8d5127be51e46a381691aae074c6a5941b1a9e0b345d386dd11b230c25d3c6130c1615ac61748d982ce00d49ef85bf1ac51b76309860b0ad51746054818d032a08046a742238816365201ac03504462e9c9c380fd0c2e182c16e82bd0522093ca3c81410162015c0eb81d30ba2359468c8d731ade359c190941b288a236436e8d6c8ba3074c0eb8291049e))) (q (q (ReplayFast.packedGroup 6 0x34e636c87dd0dd61b543f687091a6e018c01a94790282015c0b593771b1e34e40bd9369280534e669b8ccf006a02c405680a90cda35842548d5d079a34941a38d589a6f040466793df28f200d4a1d93930282015c07e81651c02374470f824d014e1b5c3f7877518a64cec70a4c53a8f200d4a1d9393199e050402b810127be387c6e8824d014e02c405680a90cda0f3469283471c2104563058615022a314c2e381690b8e0594a3b4d318b8e0594031803526ee333ca3c943b2726050402b80a70db21f743758da11aa9171e0808ccf27be018ca3c803528764e4c0a080571ba2387c6c8824d026204cc0538d371a361b5ca1893350fde369c10186a50e36171a270c68f09c1040601a93df28f250ec9c98ccf0282015c69980a70686073c0804d2d82ba51da1a1cccf27be00d4a3c80b1015a02a43368e25079a34941a38d7682030d0c01a943b1bb20404a3c803528764e4c667814100ae4f7c69980a70dae1fbc38d86f500c60b3408f800d03e634a610182689a3b118425043bd879e0f22080d479006a50ec9c98ccf0282015c9ef8d33014e1b5c3f7871b0dea018c05680a902020ef46968d1d059a4c94092800d018a07cc69c82030096024a68ecd8b026234c21dec101068651e401a943b2726333c0a0805727be34cc05386db0f8e1d3436b87ef0e361bd403180a91a520b341de81251ac6003468e81f30406024c6914d29868600d4685d43b1bb1040601a943b28f24e4c9ef8d33199e050402b80a70dae1fbc38d811900c61b643ee86db0f8e1d341de8d63022e1bac6a381671a1634a40808d489a5304c46d08d289a1751e401a943b272605046d08d4f1a16352c99a8daf83224d526d0c0570201358e0998d8b1b0e064410581f29a8f51e41a1811905ba05ac6a38131026634fc06680f11a3b00d4a1d93df1a66333c031947927260504056804f008e34549928d1c9a8f00d4a1d93df1a660b74667806328f24e4c0a080b1015a02a43368d9d1b16366c99285d11b260d1c1e643bd806a50ec6998141015a067c9c34343a8f200d4a1d9393199e050402b93df1a66029c36d87c70f461b643ee86eb0daa1fb438483431c4a4dec6f08dd71a8e362c6d78da11ac60ef26d0c33d0daa1fb43af8063006a50ec0548131286234c46d080470076379404a8dd3079e0e2c1ac537ba7be0d0c7129479006a50ec9c98ccf0282015c69980a70dae1fbc38d82cd272207cc101937aa7234f7c1a18e25059a51e401a943b2726333c0a080571a66029c36d87c70e9a018c056818d287634cc9c3c1c7051651c4178537b84d2018a992c057014e1b6c3e3874d0db21f743b486d70fde1c6c1c5833706fe153c0e481cd031a0a2c0f9946305e1389601a943b28f2383e1d68df9a7b636121dfc599077d3796054948c9ac751e401a943b1ada050402b8d629b5f00d4a1d8d8b28f235b40a080571a2a04cc6a88ddd1ac7059c6a7940328960b7c0bd4d518cda1a3c2548ac29a8f05040ae83bd877a3772699c24b28f50d0e66793df28f200d4a1d9393028202c405680a900ae19b41d583c9079a0f7496a83cf068637846e982531a4a029a1a1c335003a00bc0188ccf28f200d4a1d9393028202b402b824b014e0d0c6928d771a3a00dc69793ab02b2364a697c4cf28ed349636c87dd0ed20cd40188057071651cc1bf4343a8f200d4a1d9393199e050402b824b014e1b643ee8769015a34940ae947306853496a3c803528764e4c667814100ae092c05386d50fda1d7c3658d251b26343c01e838b06ae022422280f31a5934961258ccf28f200d4a1d939300ae34bc0b38d811c4a34cc6924d2f8496333ca3c803528764e4c02b8d2f1ab2342c6a38d33807a4eaa697d479006a50ec9c98ccf0282015c12580a70db21f7437586d50fda1b040568d2f1aee00f41c580669a5f500c68cc28b038d333e9ef8035287651e40a080570816102499b8d851bc2158c7228e4125aa387c0ae81671a4e0b346ce8d630266512a593d3771c19165e9bb8d5480c700d4a3c81410162015c0318d6f0b2e379c0b28169115a35446fa85db28de031c2a78df91bd20e44204810125ba0e022cbc0630162165c99e85d71bf5165e03185971bd12bd60ce819b0b664aca2e0c24b059a003c0088125076e07e22cbd479006a50ec9c980631b96092c0a08057014e1b643ee8769016202a433685971bf20e442e0837f066a0cf4a2b45c18162153c2a8947e8b2f1b6c3e3874d0db21f74375947900c635bc01a943b1b960b340a080b1015a02a402b86790cea51bc6fd81cf1b1a165c6fa81671aa2031c07f944b051604c40998d331a2e2c2411b93348b2f50ec6e5824b059a19b43478c2505ee12a41458deb079a082601881c6839f182c30a8c5280c702c42eb85c128f200d4a1d93930282015c3368663115a236403181cf006a50ec45688d90b8251e49c9814100ae19e433982090446029c57a86d91aca362c19787dd059a2fe45fa87690b32165a57ac15d0b8200d4456943b11b2073c10494792726050402b80a70db61f1c3a68af50d1e34646ee82cd05e20a2c58481dd1b5d2bd6a3c803528764e4c45688d90282015c05386db0f8e1d340e782f505160bcc57a81dd26f52bd6a3c8035059a2c24a104209a8f200d4a1d93930282015c6ce945902ba391499280a70db61f1c3a682f103ba) (ReplayFast.packedGroup 6 0x2946e28c531c8a015c717840700da053412982f7814e1b643ee87692729045e2ac8382822b355404383b10203045c00940a598a600d417b80a5186204543a680bb016a04046b188ac8e9b029462982f71862045469e824d00f251b40a7806d00ae19b405386d50fda1b2c3a688ad1bce385c6ab8100877b081c1de474d98a6029417b8c31022a00d46858e1726ee382a08ac14f00da0b343a680b5022a0a323a6c24b00c201e4a36803500ae029c36d87c70e9a34946ac868f05e64df41318df09ab351b41258057014e1b543f686cb1bf601e4336828d1c82355e103840f077b0ef46aa4d25a8da015c05386db0f8e1d346ab868f28e20bca618c2f7006a30c46ac80bb017a02d40808d251ac7342c9b28d988d571aac6db4d5998a651b4036814f014a30c469e824d00ae029c36c87dd0e220bdc01a8d0b1ab238aa685c0790cda342a6acc24d006a015c6e08e17032a1564180828b038530c6629860b05ee184c2b580a5059a355c3478c309aaf19b403c80351c82342e20785978b2e0f32052c0350c1618540528d0b2876374418082b10901342e62980a51a7a182c309856b1a1616fc2e293a702322b3269ec5631c3d34ee3f683598ebe0d62692cd1725aa37c2685cd571a751abe6e481d71bf5029617b807918a651b40a7806d00ae19b405286af00c250ec6ea8d33014e342c95c840f1ba634941e640a580f200d405e80b5014a080401180b3081e37c4a278d228d5f314c16e86dd0c160bdc309856b28da053c0368057014e1b543f686cb0d5e1a3c69e8d57823230c661985bd1861355601b808a9a7b182c309856b1a772b4c2de8ace8d5f01e4036866d1bc207f41008203006206841e58db1079e4db401d808b1a4d0bde62984a91c7634f46eb824d28da053c036805705ee029c05d80bd1b2e37ac13583211c090bde62984a91a7a375c357814f006a015c36c87dd0dd6352c70a830105fa0a2c69d82f71b7d352e36d87c70e9a38ec126814f0c161854166868f05e60c0c1358deb060a365c0c4851508ed351e71d86130c16351a69ec4a91a79351e2b593b3186134f603b937f040236fc0d081d31b5534ee0eb8e05062237aa629d3ed18a638fa69cc3111c190bde158940305ed34de2a785d29a2f02f405a8d169a1b01dc100802319b5314e9f68c5295db081c5764cdb80ee02ca629c2230d5f12a471a45d1801e0df22cbc02501650d0e102899c8447105c2eb406380ee0804018866d082e0f3201ac0b128f2018c05a80351a1a35f496a85d71c49073e28a8424806b073c01a41019c36385c68d84a91acd02966ee8d151bb212a496a8dd6806b018c05e80bb006a363405293771b1d029603180bb016a343c6cc92d51b2e00d4a1d8d8b27be36742cc866d1b22029416683391842364c1d883eb1815029603180bb016a343c6cc92d51b2e00d4a1d8d8b27be36742cc80bd1b1a027ca3c93931b2217441668d9b02ce352406380a51b0e067c1149382814b015c01d81910d5e07e2031d479020235e40809479006a50ec9c9814100ae0294031815902b605741a18597014e1b5c3f786f51ab6375470980c702d70b34092406382d6088c9ef81010162018c2e3cd95266e04cc9de40638b8e00d4080816b02d20d0c031947928764e4c0a08057014e1b5c3f7871b1c260b3462946df8d1e28c2104c6df014d02960809479006a50ec9c98141016202b40548057014a056c0ae8e130686165c05386db0f8e1d349ef820895eb0b343318599095212ac2e08c3303ee07e41dd8cdb0d162bd217bcd6109523572104d43b1baa0b343368e331c5e12a43478e2905ee0f341458208814b05ac052822382ce05a40809479006a50ec9c9814100ae356c11180c726a50d0e1a1824b1c250d0ea1d8dd48447356c6ea8e13018e5042052c16b02ce0d0c9ef80a504463672052c035287604046ea80a5022e04640319479272605040588131026638cc20393bd1aba34f46909431266a36ac101819103e634c638e87dd0dd63682667c7dd0d510d0e0b58169006a50ec1a18ccf1a5b34cc6aa4ccf823204040319479006a50ec9c9814100ae029c36b87ef0e36171c629cd95026204cc69d8d1f28624cd46d78da88b8f00d4a1d81011ba90d0e0808063006a36540998d1f286238c20b5c34300c600d4a3c816b26ee040470145978162175ca368e2e868700d4a1d81011baa05949ef8e2f1c260b3471981158d1e27ba080d479006a50ec9c9814100ae4f7c66781011b0a35b41a1824d014d040608093df006a50ec3368597022a171c6108d2d02d2374470f8c530b323852696cd3728ed171e2cb81151a6e04040a080570b8e34b40b4944b1aad34b62cb8d37199e4f7ca3c803528764e4c0a0805702d6158c69680a7049a352c0638d4e9a5b171c2cb8d388b8f165c69b8ccf27be045c2e381691a9634c22cbcd371a59045608a8d370202333c9ef9479006a50ec9c9814100ae351c2cb80a71ab251da2cbcd370202018ca3c803528764e4c0a086d70fde1bd409080c70b2e355a6a3c1151a6e040466793df28f200d4a1d93930282015c08e8d47014e352c6acc1691aab37441268e1e9a9700d4a1d9479028202c405480570cda05ac2b1824d1a9e37742548da11bae1bb41e687c7066a0d1c3b5837d0716374a6a3c10102821b643ee86eb1a72133c0b48da11c01)) (q (ReplayFast.packedGroup 6 0x15c05386d70fde1bd400880350cda198c7228cdd1c82355c2078d4b059a3084712cc25024a16542cd868d1c47032c06492b29a6f05340368057082e104c71a8dc11c560cf412780a70db21f743b48d370705387e33686130c1638662ac856b1c2332dc2df8cb49c1b1fbc3ba4e0580f20f222e8c5d10249366633686130c1638bc719856b0d1e4eb465b4d919b8a13846e44d138642060a687c0110cda38bc6de8e330d1e30941668dd52836074c6d44c019b66513c689411386fa0e0419a833d1b864ecc71d40a59a36513c6e84011806a02940088113017602f405a8d6319ae343c9b282fd00e6366418884111b4d044e089866d014a00d460084ef1b2238ac281860b0c2a11f49e48e029bb7175c69e4d918022384c089c0a50cda00d460084ef002201b402b81131b22175c69e88ad0816379c6ed8d63048e0e3c0a18e01814e1b5436c87ed0fba1b043b48067000a0df26c8c11318020044052806d00ae19b46c88d3d081634440cd87690fba1b6405381430236335c70092bb03ae3622700c60b0c2615ac6e08559274d358e3368d629bb7385c2818e189b2330042eb4d639c2e4aec6c841138cda029401a8c0109de004403680570c16185408981010b2e175c69e93371b5609346f280a71bb638546b18e349bcb04440a193b71b220ac41804ddb867a018401a80570db21f743b483830a9e374e0e480291b2536aea1d866d09de182c30a8dd91ba2358e2818301056211f2089cc0100220294036803500ae175c69e840b1b5634443b487dd0db2029c0a181130b2e365c6b18d908b2f19b495d93651c2d044e0088c010bae34f4205806d006a36ac02b80a51a221da43ee86d9014e044c08d81430eca1fb436583ab0b2e334c01b808907662a1a688c40b0cda00d427780571a220cd419e8dc3276612ac1c04dc38cda36be03c83cc9b57093412886dd05fa36cc18880771b4f4c8c0594d11881619b401a84ef00ae0df41c1838f0ab23442600c011014a10642088e17180237c44568d9b83ae3702600c035002202942088e1705fa0c44705419b848e09446da4011814a19b400880bb0336369a57ac2910b322e7a146c4111c55066e0528011017602d46878073017a335c66982cd006a19b4309860b15ea13bc6c985d70b2e0a342b592d5079236646e083e50a0a15640cd83a31801364e03080b295eb029420a8af49a1f19b469192bb1a1d165e33686130c16175c2b585972576365c6ce8d890b3230ba2cbce351c8216642cb4cd78cda363495d8df099a719b466692bb1b16513c6874ccd9a46513c6ec4c539bc2513c6934af5802202d405e80a1014a015c2088b271c6a37c4691833d289e376404d87ef0ece1a2e032837c81371bd438d87750135165e309860b18a637020cdc38f0716388a008c0a5006a004420a810180f219b42cb40118022066c714810100220b341da89ea8b830c145fa419b88062bd499b40118202092c0a6806d00ae029c36b87ef0dea1c6c3ba80110336026c714419b802202940cd85d71c65066e20c8e3280230404125806d029a015c05386d90fba1da436b87ef0eea1c6c37a82cd014a133c01a866d0cc6364c04d8cd7033613bc255801106f912ae1c78e370a0638d2008c71b00da004419f81f90b224ad20cdc101049601b40a68057014e1b5c3f786f50e361dd46c9809b014a104471a409b859a092c0a6806d0cc612ac2e08599077607e448281f718660f3c2d9800d032206740cd82030d16047c04292b3199a334c024809a9b2702946c993e71c75364e080824b00da053402b80a70db21f743b486d70fde1c6c37a80a50b8234ca6acc38f1c8534ce01a80570cda2c9c277837d07060e3c2a785db1c82140c7214b27882210647204101829a0294036866d020201e420a83cd00622c9c1008dd50816088c6f04b278cda105403c83cd00620804336841500f20f3419a80571baa2c9c3b487dd0db2029c1118d32820302949f393371ab2094c0a680a500da015c05386d90fba1da4080943b1bae37546c3d43b067a361c593c03500ae19b4277837d071e2c9a6c3c4111bb104066ac8253029a361c0808d931b3636f26d3cd95257638aa6cdc1d71bd1364e129814d1b2636fc0eb8dea9b2701b408a81171b6934466e185031b81045e03b820103424f9208ac33d00ae029c36c87dd0ed2045a080c07700da015c053941b289e07f41008203031a040471486d70fde1a9436a87ed0d9601b402b8da91a3e00ec08a410180da015c05386d70fde1a9436a87ed0d96344401d81d31b7e344c19e81009a231b5c3f786a50daa1fb4365806d00ae36ac688833d006e040608080869b0f094c036814d00ae029c36c87dd0ed2375c6d98dd500ae4e526acc0a527ce38ec99b8de100ee4dfc16e86dd029a01b402b80a70db21f743b48e33006a19b419e8d59071e390c7208d678822140c2774d5980ae0df26abcde100ee4dfc6e481d3290934e6122824f1b692c9e6ec85031bb52bd69f68e348e9b2bd459340a5814a1d34692c0351a1638fa3a6c0a50e9a02ec05e8d9b1bea4b047064c538ad630be2ac8c2e8e9b314c0528e390e9a386c6928b279b8a2c9c4564d25814a2bd657a81d71be92bd601a8d3905f91d3662980a51c8a101c0368057029a094c05386d70fde1bd438d87750e9a50ec57a8ddc986307e4006811e8e9b) (q (ReplayFast.packedGroup 6 0x3140f98203040e081435185c907051a8e6a28d270d5e36c2344c1172876373c6ea8117287637646e885971bc2155c03680570336032446c80a70db61f1c3d186d70fde1dd400886790cda19cc34487130d460cbc95d8c1e8d1350ec036828b05521a2260fc4e11a49165e2ab806d00ae066c06481172876236405386d70fde1c6c37a8597183e385c20985db0aba078c70e4c1f802201b433682cd11fa049400680c503e6080c103820527da34fc6918dad0d5f01340494597a876376420985db0aba078c6ef41178b2e066c08b86af059a075c6dc46af8c16184c2b580c9002219b46108c25183e17243574117833632d408b8db2996b075c0cd4557829a050c6b185568b2f4fb42cb4b17879e10822cbcd9b033703240088df10336165c551cde9115a36d46fd86790cda184c30586750ab215ac65a8c1f03a6368c0f4859903da37ac58b92d50475165e0cd82dd019237c42dd84131bb5066e0648de90192379c0a6806d00ae2a8c6fd8253014e1b643ee87690dae1fbc3ba8df1002200d43368cd92876372c2cb819b071e34946b38df299b337ec6f8874d08223442551c0c927da37c24aec2cd05222e62355c1d70d551d3630586130ad619b46f38db51bf637d42e8c68f0ab232da2cbc06d00ae0324a3e80a70db21f743b486d70fde1bd40f48011287a17420cdcde70b3637ea089c6dd03364dca064c0350192100408985d728da05ae2e38e2e8227100420181011a16175c99b4101820238d2064c113006a03240a68de526ca165c2ab40c9822650ec030801100da00d402b866d01921d349b282fd06020c0c14582b102d6175c2b18aa3049a029c36c87dd0dd6257468580b300e6255c2cc88871b2e04cc6904aa3806a362c6a780c701661f8c03981331a2905ae03680571baa05ac12680a70db21f743758d5a92bb015ca018d5e8e9b0324089943b00c2004401a828d0bae363c70b8d3d1a162574059428d851a37540b58e131c5e166e33682cd0d1e30920b5ce33082638aa064c11300da00d406482dd06020a2c158816b0bae158c55180c71a5e1d346d5824d278505ae0648113006a0c04158943b002201b402b816b0ac634bc3a68411082a376471a824d0b3512ae25580a695470324089803506020ac4a1d801100da015c6af8d4f1a1609346ae859b814e0efc255ce0d0dad05ae30586151ab10326089943b002201b401a80570cda03242eb8d2d014e1b5c36c87ef0fba1dd43b4859b154605ac69284ef020234dc255833d077e34ca551c06d00ae044ca1d80c90bae34b40538061002200d43368d1f059a23f405940c9822650ec036805701921a3469680a70dae1fbc3ba868d022650ec008806d1aae34942088415164e0efc71a468d8832104c71f40c9822650ec008806d006a015c5518d2d014e1b5c3f787750192166e6e88e171a7a342c1df8e14819301b402b80a70dae1fbc38d86f5099e044c0308011006a19b43318d1f059a30846129325024a1a3c3468e27001a032c0648cdd1c824ae40f98d4b0b5a166c9594aa380da19b43318417082638d470b8cd9154637624aec95d1c29363ea1d8011006a19b471981011baa0b346108d878b3238a20b5c6d90fba1da436b87ef0eea1bd4089943b002201b401a80571a4a04041be8d37001e05aa692c01100da39146ee8d25077e38e26add4031ab50efe19e83be9ab310642404d57a876377420a8d378db21f743b4943b1b0e375a68fc6db0f8e1e8c00884e11aad2a8e166824b1842309405385950b361a3436b87ef0dea388c0924557829a053c70d4113806a044c2ab84010bae158c2058e2b1a164cda2abc113006a0bf41889323002219b42ab8aa31b82342c2eb80b31b7e158c03b89570b3236ca551c113006a0bf41888e030aae044c01a82fd06224c8c008866d0c26182c2eb85630ad615644a980b292c319b469b4711806a0bf418893651b1d155e089803505fa0c449b285570286363a2abc5570226158c01a82fd062236dc01a811305fa0c44181936500da015c12880a70daa074c3f68d8f1b4a1c24a12817a8aaf00d408982fd0622104c7054113822600442ab85d70e22384a4aec66d00ee4efc4ab47119a7a387c6dc45578226385c6dc80110cda184c30584131c2615ac69b8d3c8227004408984010aae175c38885c78cda100401a84ef00224cdc715807907924ae495d8503083a38842e38e2d07262a8a388c03508164cdc6858e408aaf4f74a368e4508163662089c14d00da015c2ab87110bae1b7405386d90fba1da40898d111b7a155c388814d00da015c01a85d70dba029c36c87dd0ed2044c68886d50fda1c2433684ef09e238ac95d8d9502fa074c0998da92862347a089c66d006a13bc02b8e411c66140c6ac81128e23004433686130c16104420c8b27051a38646e04557802200d433687110bae155c6e28dc90d1e25744b080b28aaf053403680570e22175c36e8557014d35460998d508aaf1b74008866d0c26182c2b58d990aae34de2ac8e108aaf1b5c3f7871b0dea0534008806d0cda198c7228cdd1aae0b340ca8c21184a04940f98c1f0d1a032c06485ad0aae4aca388cd370dba343c0a6806d00ae029c36d87c70f460044309860b0ad636440a6806d00ae029c36c87dd0e2202ac008866d1c62156460f8cb7059a0bac3478ddd272e070a718c14d00da) (ReplayFast.packedGroup 6 0x16c20380a70db21f743b4800d272a33da0cdc0c7033507ce0068d0719da339c2cc82cd0b8104be08b812f076a01dc10081a1001a4f34675412fa7be00340978cfc82ff15c497a412f822e04540bf8035076a0b3433692bb022e34e40a6806d001a33ac14992bd1a06016c0ca8405025e1fbc36b8749014e07cc1308bee83e7017c166814d00da0c0ca43828b021e030409286f90f8e1c7c12d81f2877f003433692bd0aae337a0bfc00d19d619cc33c8117065e04542098d390cda0efc27784f102fe00d416685d10a0600343368ce71a020c145fa8bef07662fac1f5841d19ea2fa41c38cf68ba3045c1da417f80b619e433a823b02fe0ed40068ce715da337a1dac00d19dd05fe0a6806d0cda372c68a8d8b026602e4182817f15322a4c38783b51b05165e36d80a6877f19cc33c8117065e0ef6006866d19da33bc67392bd059a165a177c3b315dd045e006811719c907f60068d07257a340c673859b19da513c6a88cde822f0f2430581170162175c309856b0c2e07f46df8e3b2766198c05885d71c764ecc30586130ad619b40b38e390d1e351c65b8119159d07f608b80b10bae182c309856b273e01b40548617077e0af42e8815d0d120bbc0f4941b289e07f41008203031a1a2c3468dbd1a9a36246008d9f067a031c0998041016e004c1de80868d1b00341488ce28d170034675800d19ee337c6738559026629d2344c00d1a0d198e15e8d5d0522514c5f042ef801a33b416682ee8ba351dc1dfc1170162175c0b383be822f045c1e4c00d19e5045e08b80770402008c1e48115079b104405943c982d60efe30586130ad600343368ceb1a0e33dc95e85d11a050ef666786ce866b4ea404542ef801a33ac6718af51a0d0a4e30b860b057a00343368ceb19c633cc95e895c822f00d408b8223051b37e41774223801a184c3058ceb19e633f468382cd0b3215ac6178cf682d74fb408a412f8e361bd4254800d0cda198c6758cf3199606541668e2503f1045e9f68d7d0bae4fb401a8e171c6a1a34166866d0952279208ac00d19fd04066ee8de10c26182c6ea856b02d60a4a01ac00d19d9004608085d6801b00d49af80350022045418082a3001a35ca08ac3bd051a0cd2064c057014e015c36c87dd0dd6346407f4011802200341de8d748023032400680350cda04541e6943b075a088c08b81470022105427783c9149a35942848d7c822f19b403c800d006a182c30a8117077e35e208bc66d00f200d430586150d1204bc0068057022d1a260068057149a045e6b793931b0a02f420580a70db21f743b4811719aa370a1e6c0c9022a19b403c80350c16185419a83bf949a04be097802f079a10542404335801a50e208bc00d081e35f208ac115077a0cd208ac117022a50ec1de83be8b8f0c140bd41158192045c36e83bd266e00343368d851af635a408a8147002250046b2411580e200346b780bd02290f2600680350cda182c30a8151028e00446a484ef0a0a11f21d6d47d11b2372a080c4131af9032608b803502020a34a1d80c907590a361468101006a032419ac00d1af10a3608b8101001a00d402b866d051a01e41e483cd079e00bc19a8347265635dc6c293b1007a0e2c20583831a761d92064c66d01910efe0068e0e8203040408b943b075a0ef601a935e875b00341d680351afa361468593da82030404055800d075a00d43368411164e10546be8e35025e166401682011bb10406305800d006a18541468d0b02010a3608b803526be00341d68d851ad22e9c9ed419b852203fa0b5cde10ab236ca08bc5d727da00343058615083204066be8a4d0901032603a812f004202ca052d36b0d8100460a881551ac229346c0400d806a004400680bb017a02940648d171b1a37c40398aa308264d746d340c9814a003405d8710814b01b4008800d0142029408b80c91a7a00d470980bd016a04046858e15077e1ddc3ee8769067a015c34540c981920296008800d017a045c05d80a51a2e335c6e5807326fe1d346f440a58022003405a8117017619b46298cd3014a05aca1d86df1bb905ae00680b5180202ec669811718a6004408b86130c1615ac4b08d0e820319b46f88e171c823334166859b184238fc2cc8e35082a040208bd3ed001a02d405e8df11c2e3334064c2cd002219b44f2400d819200340b581170ac622b40cd81d7278905ae00680c9002219e4336867302d6045ca36819b077a0a341668c21184a173472292bb065e36742cbc30517dd0a36006811728da34f41468e1a8aaf081c578416b801a032408b946d0336155c205816a8aaf378403b937f03ae37221dec00d28da390471f828d8816171a0cdd33d1bf5045e9ee800d8192066c0068117115a1aaa08bc00d006a0c040cd8117048232d49f6828b00da37041588d5f018e052c9e1411783364fb46ec807726fe366a006c19b0192004403680570aae045ca1d88d9014e1b5c3f786f50e36165c34483bd1c260a3446c855700da19b41668c2111fa049400680c503e6080c1038205277a361c35143bd8d12165c2ab806d00ae066c06481172876236405386d70fde1dd436a87ed0d96004433686af1c2e34f41df8e1500f24b5420783bd1a351abe34485970aae01b402b819b0192045ca1d88d9014e1b643ee87690dae1fbc38d86f5002219b41668c21184a23f4092800f001a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d463a887a68ec71d443b147a38f8e1e8a3c8c7c70f211c3e3e3870e8d4b1fbc35247618fde1d82338c7fd0ce11fde3fd86708fe71fcc33847db8ff219c23ecc7f70ce118263ed86088fa71f6430446ad8fa61822009c6ad00251aa635480128d4b1a9400946a18d42004a3d2c2cd029a092c178477d818e01649a3474d82861d323bbc62527e91dd631b931e8ed3013497441fb80ee07ea1e2c0790789025e0398096838f01840e343c780f20f1a1e5c0790795072e03081ca839301840e441cd80c207320ffc07703fd12f633684bc897f19b425f44c18cda130225dc66d0975043e02f810e812b01cc04a409980e60262094c0750251049e03a8126825b01d4096474f875605aa100c07704011c8603092968e37003468146fb801a33da36fc00d19e91b660068cea8daf003467446ab801a338a345c00d19c10bce0068cde820b003468240a78d16041402f82f30d56440477991b323ee3eec036814d00ae093c1668195016a07e438d87210fde1e9436b870b0df6029c36f86e7229204cc091810f02ce1d3c91846ab8ed21dd4355868d032a075c1228eb10db23982355c06d048a46b476c913b1f520b3405e8133006e081c35547698e4e1da43bac71121f11da62e88159048a017c0a682cd0e96043c12281950182166c0eb87659cf204d4730474b80de3ea48148207018a04d40fb83bf023d17460ac805f269d0bce08282f3220246cc8fb806d029a0b34127819503f21c843d286fb0e9645243a685d120811d3e268817c8e9b01b40628131023d1d2e02f8159021e006435142f385e61c9e34691ac8e270fac21046f58e5e1bce3e8872685e7041437982f30dea1c460eb8ea68ba303342e846f5832a016c037824500be0b340fc871b0fde1b5c38886f5019a043c0eb8167029a09147588f2f017e029c2048f208e2309140ca80c50b3604c40eb8eb08deb075c73c42f380de091402f8ed921f244ec05e814d059a0c1437a9029019a043c0b391e705e61be63f7871b0d290bce02b86d70e161d2405382f309ae060237ac1310d5e05ea379c10502b2017c087801902b2024a375c3ef0a31024e03980950126060c37585b905b208da351c073012a024c0c286a303051bb6a1a8b4a8dd701cc04a8093030a060c2dc82310d3a4aaa373c05f02b2043a36fc06d0182033408f813520811b762dc82368db7126496946d98172081c09980028dab1b5409981311eb51b567c98135201d000e03782cd03f21c843d286d30b36000c043459b80de0534166859b023d1abe037870f0e161f1c3f7871f0dea30c2355d44903ed1a8e34e82d92559066e0a6805b03350416082868a877b031c0a586c10fda1b9c6d0412580da0492082c105077a46cc8d68ed921f2427c166814d018e015c122941d0d2b01bc0fc81f7031a0644101938322d917060a68057059a01bc12294030dda1bac3e387dd0e3e1d2c0fb8259290d0ef61de85c08ba3011c07845c18b82093c036814d0ba20b340ca81f90e361fbc3a4948706620c0c16045d18d1a47da082c68b020a0ef48d991ad1db243e484f8fa9048a01bc166814d018e081c69881f6820b1744345806d029a1a548d991ad1db2427c7d48245059a015c0638207020a07da34ac14d00da016c127869523ee42bc1668195018e07e4082c1050e391a56127805b029a01b434682cd032a07e438e87dd0dd6075ca018e968d1b075c774468ba39e4874331c1d71e21174687c85c19d4e075c8804125824a166e1df81f8879313bc21e84c0877f1a5437c43bd852242bc0eb8e96875b1e943a74331a42a0ca60eb8f0285df0cc433f8328851b470c14890bc84b71d443be416b82025144008412f8fda1bca04dc021005a071a008c1010022505c0068cf3001a33f404d812f28760eb40088071149a003467793bb19c601640a893f119c2030c9af81631a0610149ab412f8022293430b860b057a19cc33c809b065e0b0208bc0c301fd026e1e4809b28760184008800d19fa33b40b58d07022a045c681868f0b32290a08bc07502c60f3204dc011282e026a080c00d19e1026e1e48011149a185c30582bd022250645268075001a19b46758cfd19ce338c02d824f00e2051c148816b1a0e101c2cc8ced27e6506ca278201040633a466f802d016e010419a932b0766058c5eb868f1a05004604d810128760044146409b87920ef4166825b01360404a1d800d0cf219b433a8cef022e04bc1778bef04b22bc46788237033e0efa177c00d27ce4af2097c1010cf219cc19583bf00360bba08bc00d0cda341c097811685df50ec17780730cf219d41df819f264d0efe030860b0c2a071c15493ea85df00346778cfd0cf219dc33686750476337c1df820725762bcc57883fb05dd0ef6080943b0069096e04d81f383e609aa0fec159016507ce006832119e1026e0068cf3001a33f4080809b0ce619e4197943b001a33bc1de93e703e5026e1e48557020207f4a1d800d0cda341c67684070b320b34610809b0fde1d9c67b8407067a240461985c5070507f69f3800d19e6155c0b581fc82030404111c00d19c904061e4825b020219b4097d2bb0229045e0068ced257a166c6814101822e00340808ceb27b20ed2080c12f0446040212dc00d04b633f22abc00d19f9096e08b812f076a096c149c00d19cd096e69c800d19d61a240a6806d017e) (ReplayFast.packedGroup 6 0x15649e3934d0385314e1cf922724420cdc618d3c70e4f4b6c00942f18a824882130c2610e4d024e0ad809284c3029c1208c31032a314c0e881d703b23b0c7538f31009208e41788ba704ba07d475394551d2e01242ab871d273a1df4145826126b608ce11982310d0d2e9e1f680948e5714ec30f42f184823a9c73c8131017e1cac74b82a505e22e9a395c2410262050c06280bf199607d412c872b02f5332e38e82f1273a0a2c3be4315862a0b2a65bc3150d0d32d69e087f098a730c40eb8f2a8e571cac9e34c31800e43e2617c75d26c5307e28184248da7112c07745c1a78e509c09042f182861c7c38782f102f50cc60fb86e085e30c0c17d4239800e029c0eb82f11d62075c0ca824104720cc41898c1f28aa0b040fa8e9705161c740a580c70b8108e61208c1f03ea4dbc36982390172398260fc2071cc10bc60eb8eb10662075c0e882f097c3008c0dc4ba784ba07d2178c31302b6155c76182f11e552bd608f83bf03f10bc632682f10a3206224b0c3ef012d1d2e0a580c7278d08e673087651cf200fc043423584721a0c11a464d809208c49ad43bda69a1df2003c0a715ea44ec76c91c3017e0ef47d48007040e04cc01b9455010e427c36780c70c990ef676c81e323d2077405f82410779098618a8260877b470c8b6874b077a40a4a2a909f018e25848f28657058e0b2c14583030fc525860a18be10d821c240be84f109e6478c8f3841112c2019c01e91d3073e522a4b0c3850726107c1f591d2877b45b43a58039018a470c02b814300de0ef484f82a518020e145d391e508e2195c8f38c1f12c2476a600c0390286019c363870f26f20b025d3c38f23b50ef601c80c52386050c5d38039077a019a5d3c3851802479432b8ba7183f1b8438480ef02fa111427884a0980300e4062814317c21b8438480ef090a05f23a5c049238636fc09882a7205119369ce87ee854f1da4078853b01a6187c153864d058d001e12080bf1f52081c0998b27028601bc814874b018a00fc04386cf0d961b44372812f0e321c3c07780ed024207d40be842b0eee001c394875d17df1e4c26884ac97c3031c5d3d3810fdd2d2e1f58096964f01040c88aff810e511c0fa4af5814e4d748e14aed8d9e2a8e9ce93c692c310243ae46638ce21d6c184434b86960d2430f42f1846626ac12f89fc84c3194c16141f7a7024f1a053c011014e07dc3318261220247dc7dd921d032a0aec820824b059a0a2c0a681f90e3e51a4178830306623bcc0e9918b0596257631c804d0ed24b9c15e42bb826a0aea480c7f711fb1ebc27a426183ee098434646a38842482234ac7830fed09860fb86630022029c14586950e22065412186a30e3e51a40eb8f1103ae07440ca87a504b209847308ec300061d943a4c0cd28991a560fb86630022029c1458711032a090c351871d273a075c78881d7029a1a5474b46a383f207d416682071f99198e0fb8011014e0a2c331921d220247dc779824b059a06540fc871d0e3e4e749c481d32316012435191490e9a41043be92e7215d1a8e779828b243a44040e9918b009200443a481590d451d260a691f7059a092c0ca81f90e3a4e7434a90ae8cc707dc331868c8dd7109437584208127011c04946f98c7e0af2331c1f70022029c37c8663032a090c14581d71d623a9c18282cd0f4a07e459287488df3198c14580110df205640e881d71d86012404946f9832a090c0eb8ea71d2e0b340a680c703f21c742e0d39d01fd0aee062859a85670acc30882ba83ef0044053828b21f2473c8d691b3059a092c0a685c11f52081c0fb871d0e3e4e74a3487a506060c1489d8695259e427a34ac0c701fd170687c91cf029a46b412582cd23660044053828b1db2170489d830505e21be43a445c1a1f2170484f8159029a0b3412581830d2a0c0c38f946905e1032603080c88007092c001433580d60cd246cc665265d173e12885ce900302dc9d5459b8496166a3fec06f27f5138620684e08ff710149c647f98cca4eba3fac06b28151fce33292a4822f051408b47ef828a36823f6c06b1aa91f9633593048fbb19ac9f747d7809a06e23e8c66515fd1f1e332930e80cf015c03345a58cce16922d0c6670b41168e33385a28b3f199c2cf459d8cce1672258c669096112b633484ac823f01b408f408b80d6022a047c06b011d07d603781f4824301b4090437f80ba0dfa043c06b010d0eee03883ba86fb01741be438380ba0e0a1c0c05d0701048e03681228387016c0e1410380b2040a07fc05901fd0ee603883b8811301ac044408d80d60232143c625050d0a1631282848513189414444518c46114222ac62308a9114e3118452889f188c22742838c4a0a0a0fcc06f03f1191631086448d23199434842d18cd60b42259c669096512be33484ae85af19ac16b42d58cd60b52169c66b05a519263108648889b188c22646938cca1a4a34bc6650d2d07de03781f68f831f943eb47b78fca1eda39cc7e50e711ec63fa87f28eff1fd43bf46ff8fea1bfa354c7dd0d511b963ee86e48ebb1fb46dd46a18fda1a823adc75d0eb51d1e3ae87468e671d7439947078eba1c1a3d7c7b10f5d1e6e3d8879a8f1b1ec43c647838f621e0a3b9c7b10ee51c163d887048f771f443e047b98fa21ee23c0c7d10f011dc63e887708d5b200435647b590021eea3d3c8010f69)) (q (ReplayFast.packedGroup 6 0x5f218fc15f021d0be62988032851b054414880fe83fb10f426184e30975066e0678157024d032e093812b01ba12ea003c22d0d0d000e00386e10006032c77480b51f5e074ca18917c8197000c3708007019602d40cd8af51efd048e023938b02462e9c11685190472062a0fcc515084d066e00180cb016a02ec04f86e1000e0a347c982f903363f347e2945503fa3db20cdc195059a07e438e939d03363db40e987491f390be617c93651f990be60ca82cd03f21c749ce819b15fe2c9c17c428d8006032c003828d01764d94a28914e851b000c06580bb0dc2001c146943103a644c2146c0cb0dc2000c04f800703a60d7438f8195059a07e438e939d033650c4593909684730c9c18f868681973a9c00186e1000e032c3d240ed886a118a065c0ed1e06515474b80c70622065404e80ca824708bc4b040ed9cf23c0c04e80c5032a0c441468e9701972a8c04f871d0245000e0038003019651448ff40cb800647fc00190fd24060534370824f019601b402d800703a6076c8be920b28623ebc076823906ee066c3a490a886ef00dc37492db0d9a1b1c2cb808900ce10041e783850d4508e6099823922860c841658769058218e415e40eda2fa50c47d790fd029a093c02d9037018a04d41bb819b215243f48be94311f5e40dc09a806d164e450c2cd820328ba04d406280370e1a1c2c36286e50d9a4dd403380ed01de022408f87770b660d541ea87830e61166e01b87f5010e0e1436586d10eba1c3c200817d241213c42124377806e1ba496d86cd26921b1c04480ef00ce0d542a09206847304cc593914281973ba4001c6e1000e000c065859b049206541bb94511f8a09ac18b914f026634a411c437783a609ac188835da8624662065c0070d1a44340658141028e05548739121220e0c84375911c8197000c34680070dc22bd4886837721ce076c89181d321e63dfc01b8249032a032c03386c10d861b1c38c87610e1e07d4101945d026e02147fb804d0fae00b42a080f9222611141ae40cb83a643cc4ae804d049206543a490810522032c0fa820318031f5c5f7c02d01e125768738f7f006e09240ca806f00b63fdc09b8239040651741c2870b0e121b343ae808908020f3c210911c86ef443488381d321e63dfc01b8249032a0c844ae837700ce1b0438c812292bb0c844ae4377a20e3dfc01b8ff706ee2c9c840437784920654037805b0522030c07f86e925b61a942cb8377222d2bd60e9943121e51d9618d86868e23501c044468d800e1a340a6871115ea2c9c920468d80061b840e98249032a01bc02d80070eca1a348cf92411f9a00dc5f79159026608e4101945d0e1a1c2c38486c50d9a1d74033808908020e141e7842124e52fbe1908bef20b62576165895d05812fbe09a946104710be617c8fc4964f05646894aff9eda0aec7f147658d1a1c7ea18919e8d5f059c08742f98576413a001c00705f2000a2cdc26b0622441a17cd4511e05048e0918264851b059418882a505f107f60ad83170492065417c828b0efa1ba41328b250247080c0fa400380063a9a065c71d273a040a001c6e104920654037805b000e07f414687110eca33e467d8f111d620b342cd80030d5e07e4065820d02fa1c7c592938928821fc45f781228ecb04cc758428d849206543b28f11059a0aec00181f91cf2080c38f9469051a09923b2c07b049206547888765059a07e438e871f273a51a40cd828d259e3a5a0fec6e104920654037805b03fa1c447888e61059a01cc0fc871d164a4e74a20819b08023a5c02f80b302ce3cbc20685d71e6507f63708249032a01bc02d8f111cc20b340a6807303f21c74592939d2882066c2008e9700be07f257ac14d0296430a3d2c68d1e211c460a6814322b11b8637080068dd714240c3428d86060c843d2828b0ba20a32370d1c328a243e48d691cf0d1b0b344f54329899a1a1a178c16907990a9e0be870f002507de248843506c9024e19b837c800f024c003921481b305f404480a78d9a1c2a003c0070652024e053809303ee46cc88091f71bd63eec12480d9229204cc05b82f123163bcc3469041009a076c15392328d1b09240ca8133006e02dc178814300da016c16e80c515ea0b3c37093810d421d743468c0106ee489a346c28b054a03fc85742f184162c9a06cd1f722023eec77980d9208237ac0e981db231648cc02682a681b309240ca805b03a6076c8c59233062637ac17890af054a1b9c16480d901ae18dc39542f1826a0314036814b006e02d455186cf2746022420083cf245e314c2104239806e02d457f41f78126029c00381f70e22075c11c426184e20b4211ccee9032a090c11c82f104860654130423984723982178ce611d2e00fca2a8e7884c302fc73082070266332c0fa4239817e04cc1038afe83ef001c388800704721a32003d0f9000e46b2049c0a705ba01cc2ab8261236644048fb8ef300b60654124806d012645240a180bb03a6076c8c5923305e207dc857805f02ca515482080c502622bd416786e10eba100405941f78286031c8c5804901760b74153904102622bd416781f70dc31b8438480ed02f60a0c9898755060d193602f816501650bc601e82f08127440403691f70492065402d815b06264cfc04990af2082052c0638039245e074c0ed918b2466193462986eb08260be491392350516) (q (ReplayFast.packedGroup 6 0x1dc00180a9004e005c2548775030a03cc35e88188c0b1a6c3028775103a07b40548027002e06140798dc5111a134c45046058d3602a4013801711521dd40c280f31bcd170e24c8da0876f00a40e342e98d36218c0548da90d0a0c0413cc185065908366ac84f68103125c6d0407d90c6369403c881d05d2083443788e11082365c46e8db10c4219ac08c842b0fe21e4c3da87a5095e101408c8db1101a01cc034807700ea239c0f683b71eea41ec6b5807d0102054c302827904ee167c35285c3288121066ea88df023201dc03a90fb03da239a106cda510c620741748db910fa08342d88dd51182188433586710e662104a04420d8c4201cc03b802900ea046413a866b21f63ddc83e820d0ce21d1c1698291038e43d243ecdd5111a221c6f8886300f201dc2da887d128e22526f8c4c910d224e413a862d0c4219ac33887b10e661f843bb8285260619140d780e1090615b423286190a8d36e640e88631be2215c0f685ad04ea01cc013801700ee35ac7d6813501e640d269ec2eb1a79251e0f683b323fd1826304878d08990ba61748818927316b444a43658f5e13ea174c827103a218c6d2862d09e21884335807900e601a403b80750b621fdc3d887af0fc24c0c245836504ea07b46c590fb214e3eb48ff82e905ce01f40999359080a13e21b2c48300e601d44a389311baa10d46dc836512723dda70ed0071fde04cc7a94e1ba626502270cc2851c2f1ccc3f593029c2b01cc03b85b70475384e13782849c2318ec23e4e0f8b5a2412689c4c91a2524e60428938908321046ea88469c073ffc0998f4a9bf7188417587f29a4b34943384df98c5a18ac4724df5a5ae1dda6f9c7e126261dda6f8c8690c5a06cc3bb87330fd6377a431c863058d37ae3168de18c4237826f4d40f1bbd379e443895703da371603b8dc51bce04cc09a90029bcf371403980771e9e04c47c44de5815201e418080109bc350b46efc57d0c8936e66dc889499c3188424387f70fb21e346704ddd8856113a431cda510c6124c21a863708f9375603c8075098a3752431c84110c6209a6cbc1fd11bd210640c882301d22102431c819105a009c00b80f10052071c6d2886304ea01d44118847050a04643948fd91fd24f0414882d290c736a4013801701e202a4261818501520c0443182eb1b2d376e2278dd9850a375e399878e9bab10dc2604dd1802e00a40dc4dcf84d608d26e5c7db0d7217926b5c66b00ee01d416b8d6b196937263dd87428f9f1f3c3ed4dc580e601dc03a8f7521ba04dc7f54dc184d608ea6dfc52f0c3d36f6666859e9b7716a42d789389b7304644ab4db58cd61ec26c5c66b1b15365e03980751b2b36546cb429b8c5a0a6a6cacd95201204d47c64db3a5f620126cbcd9721c136663998d988d7b01cc03a90df1eee04dc7f7429b85364c0c35e87ea9b6316b44734dad884a0fea6d5c27125d936a603c807512cf10f42604947928e121c4b34da78c5a09d416f930a9b4b009c054810e9b471aec2274da18c6e19726cfc13702623e026cec6b90fb5339667287d886671a141994d9b9f9204cc8a94d998fd619126cbcff1026e3de26cac13102663d526c8c1351f2d363e0d181c89b1b012c04b4d8b8b5a07b43f893c105a106a60d481ab0c3d36260cf81c89b0f016c0c786a09b07101c19e8559070536062638cd69afb05840934d778c5e1a4a6bac15b01650b3e33582cf0fa91ffe3ff87de9ae710ac2574d6f80be11fa6b3c5e71acb1ae43f3459b8b360df26b1c6990c6e125c160865c9ac312a41dc4d5f809a03da6aec5990775356e0a580c7023d35663d787f68da7011436946e38726112c03386e301dd355e3aa83089aab01649ab4d5180a200ca6a7c19104164f5a6a6c54b0b6a16dc04b4d4b8482064410281f49a93102c2a8837e9a8f05149cc81028bf31e6c40387990f7616fc2ce85f90d213516247849506e934fe97b87569a7b07b42df92049a771ebc4034d398d361a1a69bc4c908c503ee067812681eb03ec00c80f49a6716fc3494d318b121b6a697c4630c321512696c7bb0b4134a621b84629a4f126c68a4d258e0e04f2691c5b70d0d348631287da9a3f1f6c35c85ec9a37012c1f28d19868e0dd268bc78d0fed3456262843708c9344e21a93fe8b4316a42d04d11886e11a2687c2e105a9342e2d787d895eb16bc57a4d0786da11a2682c63f0901340e31f82b69a030da467fc43508cd33f634e851a99f709bc171829a99f310d42324cf786da152a67ac74125ee5022679c3510a9933c626784bc8b4316fc2d04cef8e0a1fda676c7ab09e933ae1b492f099d3134c2584ce78f1a1fa49814ce58f12113a671c62926053386a07844f0bf64c0a66fc5af07ad337666e828485f314cc17c4cdd8bfa4c0a66cc4370975335e21e84bc99ab50fc1844cd384be0852667c0e9027933363dd87da999719c42fb930298a71fc413893c105ad2c9ea16864295ff09c416b4af580e201ac1eb4961a81e1efa4aed42d26051fd6036806b027705dc09d47d3a81e4c0a3d2c42b09651c7e00c81b88e3b131c26046eb8ab61ee43e946e580960252370c0590ff64b7407f46d1826e021a351c3d100860cd2346c03d07160dfc2cdc0a500cd148e20985d48a3b13ac21e84ba8a33057c06a8126896f16e41fe4377896e04a21aec5230cfa1472053c087014e) (ReplayFast.packedGroup 6 0x175c79d4f9d87123c6a79bc0af00c2109476d4f218b76201c2b48f31070a02bc0308f21084a3cdc7628f350b1611bc29d856a9e4316ec40380610aca3c827cbc85b26064c6c3248627109e15b469e4f318ad20e1405784251e613e4e29785469f1b01044004edf8c32183423e4dc59b8a3b7a3b9c64907361dcc3f44f31900e02bc0308edb1e623cd42458f7d12de15642ec8f3a9e6306bc1c288071a3a3c6c1c48f391e623bd47ba8f898b1614bc2a54f758b6e09a2798c06103a23b6a4bcc4b909dd15a61c2880700c215a44bc8d1d1e623dd41c58d1903a647527c0c06d10013dd60578061084a074c8ee4f3192f2120c27a87ab2626365a4bcc979071e0e2c7988385015e018421291eb24fa37962a081d3234525e64038f811eea122c242896f1292383c46489790c4e18fc4748e131bca1ca27bac3851ee93e061c288071eea3df6245848512923de631d8e0e9eeb02bc7be4f318ad20e140578f311eea0e5c1ca8f791efb10949424f79900e02bc68e842524ed3dd61c280af084a4a1a798c385015e0e2c1c88f31084a4a02798c38f072215a41c28807015e3474212928e9e433c844b74569870a02bc798856907223db6212906e8ad30e140578f6c8acb15a430685649e630e140578f311edb10948334f33899a33e2798c3851e5f0e2c68c905f00c240ac795c54103a64072790c7ad0c913be677c8397071e497277cd259072249a2779d2571dd30e2c9264ec3870a34626b5cd531ad503fe035803701121b3c365939d0eba06fc07f4eb19d62439409a8f909d6304dc0988f7c800f0fc40034e9f886a13346834e618c521a42727c22d04c93916148824f1a8d390635983829c7f0b8498b4e3b867a0ee271cc14b26b138de0568021265138d618682fe901f0154148824f101e351a719c7e126260a0a718ce2f1cd239240998e669c5f38bc72781351d3d38be09b81311c99379e6f38499106d38b624c8de69c571b049b5837c908318e415f88409c53098c185468d866e1a32713c0611dae38968b581dd2361388e0308edb22de07748da4e2184c6235a70fc1d103a63bda6fac0af015a017c6fa4e0f80be37e621a847c9beb11f421e84ee9be309ac91c4807900e379e6b780af015a017c27786371b7310f423e48fd8d363682418c021002a03da403c8070906212442f87a98c5e1ea2403c8070b06213a403c8fd1b72201c31b8840900f2094424885f090620c417188070f8d36e6056806100be0acc31c884105f923f6424885f0906193c47e8825057e20c46dc8d3d109e18bc403872c91fb23f442f47a989ea1ea46f2d2a11bb7171434848fd8c6223f4403869091fb01842dd85690b8a213a403c8fd100d374e17187c71b9b0c1c6e3c75b101137160e88ef89b730b844144db1a6260a126d4c5551cd9365e41087771051362e8238e6f03b6408a6b8cdd7281135ae0308ed1235e07748b44d5383ae074c8c14d3d80c221ba68cc0af084925f60a5814d261525c619b838706f9256e98e81c692af10fc1a6861e8a3b09240e143c1898e0f0428e45c18296031c09885c0929b205441e80e91041251e0308dd2927310d4498c63f0c3d23fe34e92e091cf17ec2fe8dda91c310f424048a78b52134c45386030bf616749a18690914f134c2d485f9114d237e3148642901b14bc40648d58a8e15140288d1891871f6c3c083da916718fc23b48a789a612b234ac695252922562de85290b3920b61af836b006509fe171830880fb01f413f800311ca2254416866b05b201cc03b85b711ce08ec45985a904aa18943e7427f800620b433582d900e601dc13f85b712da08f446185a9035e1bae3128df484ff20b413a8863000601f44538029038e19ac16c8de5015601cc01380770c6607042db85d511aa08f413f88410a82162429d861f0852237c2de85291b8e1baa46fc93111bb3b448df838b2381235631b88a780fa20b400182d910c602ac03980770b6e175411d823d04aa06bc45348a9a356470c2cc91cc914f00a40e388a712e223ac4bb81c10b7a4732453cdf90c8a1f843f393130e2e1ddc4599293118522562de88e6910f15cc4b8407d8afa01f42b6857f0ae625c4497887d8d361b6a03ec82d10c602ac054807d0c6a0c042be88eb12fa0bac4bb85d70b7e491a437c52f0acd01f62be88630ada2104416866b00060b64039807711d609d42db8977047a23342d481af0c4a01f2423c63510831a6c32d41258b6e08f203ec7d925ee0a0a001c00300fa242443188d50c5a369442082dd1bbe18b431088a71c1e01dc03a87e10fbe1cd43d886690c02199c6e68d531ae20a6412481950296031c09248418006218c46a88a71b4a00a412e81c704d2209e85591af0522483a40ec4cf09f11af6310848b12b901f600188d510c61a6c1db86370cb6160c47f88a7015601e403b826904ba07048d991a9120a17542cc91ba8007218c001869d0102209c03e80ab015201dc458830112fa175c69e89768007209c13a807d00061af44bb88b10b5a07b46ea895b1ad6046444d46bd80fa000c4588827129a25dc35e897c901b16142a246bd8c4609d4302c2eb1b150ba61078fac8007218c34d877500061a6c335886305d222346d084831102188c433893912010ba643180a9004e005c174818501e61af408c884680070ba4431860512ae1a6c1db807900ea)))) (q (q (ReplayFast.packedGroup 6 0x17c16d8e7b203e008c1c2865725a211640cc402385b603fc80f81e700462c3414b8eaf071314547914297852e3ab428a8f1a852f399428a8e6907120a5c75a4e659f5e39ea586c02305b6407c75585151e09008e16d80231f5e39c24b7cf01081202bc3b683830a9e15642ec8f0c80470b6c0118faf1ced0fbe289868701e702bc1f784208047079c267816d203e0b6c0798023070a0e62418c0610c76159a079c021002a143426480f31cf520a602f8e988047079c07f82db203e20a401186870a2639fc73d4829899e017ca3b43998cf61a044148520867f35942f2402380460e247d78e7480470e6419f86850cf21a0c00a80230cae06e447f82ca87331a0c1c2833f0cae3e2219fce7f1d010b6e80f81e7099e0e14030833f07320e5416d91c1204e25bc8f042db867e407c4188b0d1cca0b6c7d7904c85b7144c286800d1f5e1a1c73c82db001a1d947334e79801a23fc1358e6783ae40fa732cec3161b0e641ca833f203e079c267838524ae419c943896f8cae017c010801501ee11642c5863b090120c619f83851eea2004414c0af1ccd20060eb9228873303fc19f806123a2076c1cc47fb8a5e15121ccc0ff067e407c924848324f60e6432b877110b61f9c32444518486200219fc3910716079c07f901f070a02bc19f87fb1de6109420484508ff7079c1c2901f01fe0e2c1c8833f081202bc228842520be03fc1c58391015e0e140f3901f08120cfc228842525020a5e26787fb052d11460a9848309e2125c247885b107a19243f0878708a210bc21593c7101f13743a886f08ff7017c31d848108b220c219fc48300be42e4866865710b619243f0931310425024414428f80aa02ec405885b101e0a3c42f42978cae25ba07fd01f070a02bc0128015067e03fc1ba8461052e1fec1c8834120dd1fee1c28025002a0dd423080af1cf60d066a2841e852f00541c2802501fe407c817865706ea115c0f384cf00be0666240863f058d03fe80f8021002a2c3407f418f80be05240a98e8681ff0f3c0f3833f081240bc80f84cf015a018402a829709960d040a9818f03320e44837903107ba0fac28a8f63202a03fc0658ffc8333054c20480af00c2015473d8e6d03323a041ee83eb0a2a155473c8e491cd21fec05b93a1274609442eb8e82831f079c19f901f205e0a5c27884091cca39ec0cc83eb0a2a392473480b7031e15047354e65a05e0a5c2658e650a823f6c0308fdd83ae077480b4fdb80c2408c790c1d32031399634583e59eea3db21a0c4cb0d160e1402f8fe51e6e144c34383411f5a3f721a0c05f1cca01840eb8fda852f0cfc8178385203e0a5c1c883410d160e1468c83e520863dd47908f6d84d61d9619187649e43117496843e580c2075c8154341815e3db214bc0af0681066603580711c920f9473c418f80c239b40c7829700be39940a98055274608249e8875109be3c840e181d105220662790c0af0a9e17142ec8e82867f0cfc8338f21203d3f8602f86190c1a120219fd01f03ce3b0c790850d0a2a02b40108015201a3f8404a8127067d3f8673b805f1fc2054c0309027099e02b402a83cf07ba0fac8328f59080a03fc0658ff481ff02ec07f502fa05e40d4418502fa05e0e140128015206a0dd41ee81e7015e413c21281fd1c6e210c2548feea06b40bc1c2901f08c240d281bc5151a3140d60578d13084940be80f8f2120a140a61c783871dfd1aee35d844c81ff031c07f501f83ce40762678d6e8fa3191498a8284851f0a3c3e8500f815e00946e1935d0021400e34e8687063a147a7f8d257071e49927f1cfe325c93fae7f59279072e49ea7f5c393072a4a2a7f1c38f07224a3a79bc0af1e6d3f6612a81d71c4d3f3610182da8a0f1a741c78df10a0e09ac91b4fc98ffe35027e2c4cb06e93eee0938ea483cf079c7d7c021002a03c27d6c31b04d534de21a8d369f53138c9944f8d9b32384a7bec207041e3ae279bc3e908410d0e1a180349e6302bc0128dc302d5385e70b94089e5f009400a85b506e93cae93f851522b93c8623088309cff123c4184e73a4de51449124e678b6a10824b7c3850b1523a626680ec8e2f17f41424569852249c20f3c1e720ce079c73b906b070a3b0c2819069072615a482e433f9fea0cfc80645698a12403401280151a26138c1ba8e3707d63fd419fc33f1eb1079e1c280af03ce0e441c7856920e241bc60f90748ad3079c1c28f2f070a079c1c5838f0ad103fe09980fe8ad301842b4902f20c615040e9901e8ad3344c03084e30ad240ac795905e8ad3009400a85030a124184809837507d638dc7af8ffb067f04cc40a41e79cfe079c19f4341884a39ea19fce71067e0e341c38e7b1d0239d414b8849070a0154012801509c6344c2b492b90a820dd47348e791cd60f3c1f58e3700e2100c7248f8d1ccd0cfe73e87170a0639ea14bc0611cda093c12181999ce6514473741978332065c356428f8ab209449d193a10706003c1a0833f27860a5c14786430d5a1f7a2b4c5091cf5079e278856903ce1c5e7618e7a80131dac9d092db274600249e341e789e215a41c280af03ce109479141e78ad2201c7988f210906122c1c684851efa25244b78e0f119218fc474828903821cbc38b81e69e4315a41c288071f523eb479b85591e413eb62dd80610ada15442b2858112dd3ea61c280af084a) (ReplayFast.packedGroup 6 0xe1405780ad00be009400a847f0d520dd468a84ee8e27022408b8387000a3c6c7f181bb070a0b6c389885b0d3214940308edb0a82250676292c11003074477a4713822e008c07084891a2620f2002c023022e022407080050ad20e14057841f0d53017c23f8f33099e201c4a08485091225a2002c38701860e1402f847f099e200427187131d5a05149e386e90de21b343b686a900091c4e1a08e370e25200642488070916216a389ce2f102900161c38385015e018476a8005109e15642ec8f1e800b02bc2a783830842001419e83cf127e3c641f08e5c8d53017c030837b109e3de431d883d08fa122430c885b0b06159a08bc0230186022407083850d523acc0a2811706f6100c79a884f278e3cb47bc86e91c6a20f43668f1d06aa011441d893f07c2398a08bc0230d52202c75980611dba06ec044811705223c4c0a280611dba030ca288ef704861b3e05f8d54822f202c0a280611dba030c1c28055022e1ba4367939b016e02fc79a8e631dee0d0478e8337008a2524a278eea8d9f018476e8243049e3bdca288f128d531b3c79a450f861613ec3d78758837706ec78281bb00c23b44044850f20523bfc78383370d521bc4761850312de3c22354c0890a1e06ec1c290291e0e40dc0dd802300be3a3c0618eab028a4f1a287c385015e109428783cf004606ec1c283411cb200fc02f8e8f01861aa4755814515da24fa354c5150ad1143e01180e1070a02bc012801510010d060578712837701940dd4317804a00541f88aa2837702241c8806103763bcc8e2926703a60e5a0ddc08907160e3c0808385015e01840dd924f237e074c0eb9197242209a4135822b084a06fe28688fe837704041c281bb037a15046b541bd9e6e02bc1358421084a09a41f388fe83770e140448391015e009400a8ef90376498c1ee8340837702241c8802300c2472c0eb921903a6467402f90bf01863be401c838500aa01c4201833d03761ba481b9155022e051435481bf274506ee02f90bf00c2472c02a86a5129206f40dd92012736086c0a2815104ca455418b9244872f15048cd4395828a08be06193c6811f054c9e34089811e08bc0448385206e495a1c4d43f0c91023e047822f01120e147f885691a3108be044808f258208bc287838924560e5c91680612362074c2a091888713143c1178089011e01841c48395072e39960eb91e09c6b009400a83dd257234541ba4389a5820e22400c41f1a260dd21c4c54107111f8e10780868a1f023c0448385206e4b043f1422f8112023c1c2822f1fd640dc198422f811202b40c2808f0112200411786fb015a143c28b8e351c9f1a1c18e81829c6b023c04492c10a7e0e22713c25f061520061c290370d9f3b0c2b4c5091add0e5603081d723bd0cc693b8395250d08be942839324ed02260478023011245342b49147066208bc00a8094845f09a411786fb1eda0fb48af433180c244e401c8f91016a0cc440086cf010e080c5f081d3225d200602f908d0186018489c939d051a51448ab4569811e022403081d7227102260448569011e1f8e030880123b915a67138089011e008c030805f24ae477486780c304d60c0c18885690fc5389e0448023015a0084098812722312a8e22e837487f7131c1fd4297815a00840934089815a017c0448145028e42ec8608297061a0bf214bc2971d8502261c280af01121092354d39d0186045c0de86a887133f6471380f383a64622044c08f00460e24079808887df030c55140f381e620521ccc50d07dd02260448297852e2052044c08f004602ec01c870b0d9a0e14057833107322c5c0444be1802a2f82586c76504c90e6634286830df601847e18fa703ae3db47dc4331815a0084198438989e2023c01180bb015a00840be80f30663049c7584297815a0084011808f01e63ac499484c3026e0e1414b8f371f9e0e4c7e9850307310a5e37d92bf0d0e144c6b740f3826202b40108015012a132c1f583e101e60a5c0fe9328852f1bec1c2911107de0e4c88d40f3802a4d6c09880ad00c20084118812721e2074c87b408f8df6008c1c2805f1e023a54061808f1e4a0cc47578145278e4e7438683891e46143414b80b7017e397c77883ef01e61d9472742978a1a13c402f8e95028a1bec0be8297026e0fbc72f4389870a0e2249fc137127d252603781950d4924fe05b808886630e1419883899a323c8a198c08f07123c92047c385015a009400a848306621114242844b1e2e0dd449f808f0996061249fc05f090602b40108e3510923a947d4847e811f3cbc37d808f0d0e0c94963850b1add023e0568021063a2c347dd805f1d2a030c9e386e90d9a009400a8375079e023c49f8e5e811f00fc09a8fcd011d24fe1f58f2286630384056802112920cc49948ea4866303844a483311cbe120c00a80951cca3ccc49f811911e93996799887e9c6b3abc09888148663017c74a80c31c6e3a940a583311c692526241805f1a2a11fc26784e3100e25064a0848b129138d601f813501dd2c3602f8e95015a00840a58fba85b7009400a84c91f890a5e02f8e95028a030c0308ed7015a015414b817d0e1a4e7408b828d051638d47874297815a00840988fba81b304dc06c40ff8c3211a2011c385015e008c21280fe8333133421a846881ff0b6c78280ff05b6066479181e79f3a3ce20ccc1e7099e)) (q (ReplayFast.packedGroup 6 0x17c3558061026e036405383cf04062c345f0801503ae077484940158716017c01280151a8a42b20c7c1170a06145402f80050112008c1c28e871d3a063c0f38aed032e392a0f3c40900be00541a08095052e3a4c1e783e11d0a0cdc74b80c5026212a41dc87790241065e02f8005022e022428a85031d3a063c2048e8700460e1401f80b7026e017c0308e8b00aa06fc746824328821b343f180871d12080c5f04117800a20a41c28089000a004c16d800500be1aac0dd811707ca42c208bc00500be01840eb90a08027017c414838b218d00160448005022e004c1c58197051e0de48ad85051e56054c0f34379851e00140dd808900260e2c1c88117032e4a0432b806123aa00340a281d703ce488c93f8f7509fa361a147c00503760224009838b0722045c0cb92810cae008c24180e1070a12847cb84350fd211a43d7856906f5065e0028385206e0e14057819708490a362668468832f008c00980890716045c00280c303760e1403084f10a26140c2868197028a02ec0f391d903ae2a8c4b741e789e2008c009808907220e2c002848301860384204808f1a261bc424b883d0ea2216c38984dc832f018489b81bf03ae4512009c117000a06ec0448023070a004c0f381970941079e07080ad0042005421a8469099a13140c28815265202547174197870a195c68c81e680270014009849710b5004e0028483022e15ec32487e70ee21f8498987df00460384689883d0c42202c061808900c201541cd8337008a0d54224883b0b6a217c31480131db6140c14740138cca4a840cb801325b6023c146872c851f3f846cb854a822f001424181bb06a20a3c2b6865710b61dcc00281bb051e195c241838500be045c42484a11f2e115c3f487af09ea0b1c2678d04822f13c408b80bb004600140dd828f0cae051406193c7273a1c340c083030595045e00281bb051e195c2b68351090601841bc811710b61504297863b0ad619242dd87e70ee21ae41cd85eb03ae07748954117837600141478385206e1504252856d06a24b0408b85071c4512961c281bb051e00142a0903700c2250476d4379870a06ec1bc8005094a0a3c32b856d0906008c07080ad10b6213c31586430fd21ebc1bd82db1a26145c7978e4e894b00140dd828f0cae15b41a884830112008c0708025002a216c427862b0c861f843f387e90f0e1dc43d7839b06f6344c6a2888b107a0f740fe8843085310ac226437b890613ec4244379a01e0a4a147c00506f2124c0dd800506f2193c14783510906017c41e84971092201c2678481085211343c387ab09f50de6405828f070a0d4400284830046030c0448025002a216c31086bb06ea128472c93030fce1f7c3b8885f0cca391469e884f06f20dec2ba839b007212940a981511f911296278806100aa4f1c37486f10ea21a94726903707ba140c8a0916522c2065c25284dc9c9b018402f91ed22c6065c28284290901391642d83850d76396400284831e5e4c0c3f093130c1a365c2a346bb851e00142418e4510923e5c1b2c3650fd10a3e002802301c20e1435d84f11c9a128474f86bb000a120c7268f970fd21ebc3f3877110b6188427883850942115c0a28351011202bc030805f083e13d426784091fc21204418863f109e217c2ba866507360a3c8f64e4d8d7613c41c28351000a120c0dd805f0c9e201c26784931fc21204797883d0a8e10a4226878f0e66365e0d78d968d7700144248497004621240a28351000a120c061808910b6391441e93c70de21d4472c8e4d2606102435d84dc9cb3189c3158d3d109d3936002802310b6202c0a283510906030c044806126061f9c3ef87712542217c39686910b76102c12985651aaa213c05d8551073539166f280229c6b1a4495193029be300fc06c4de581c2344a6c3c765059535ae365833d1b0d35666ac84fa8d9f05143674aed80da01ac056802115da049c7264aed80da01c400a8297012a0f8475341bf9e6202bc1358f75084a06fc134496f828a030c4b7939d0e1a05f40c08137060609ac7db4aa389e2051405d800d002a0d044b7939d0e1a06040e9830326b609ac119918692df023c1468e7291170e2c1c8806122b644f48b1854103a644ca2b4c0890722001401180c3070a15a422e83170fde009400a8375079e00e403086e90d9a24fc7d58fd503a615047cf456981120e441c58005090606ec01180ad00424a0432b8569098e133499491150b8204c444b887f0e27192435dc42b0d7515a600281bb01120e2c1c892810cae01848ea80bb0906008c02a8015012a3f4403581371116225c32487e90f5e13d42048e4503ae49b4a2892228a0f074c8c6411784aa01840eb91ed1c4615048ea4005870a045c0448005071e0e2c2b4927d05b601848f581bb203a141c2928713258248da389c06103ae47aa283c08903ae141a2b4c11700460014044838b00720e3c06180e100c201542b4880b203a1c4c68984e3107a217c42186230856199422687850f2612b42578403067a052c9e386e90de24dd4352876d070618bc29681970d5a44fc13b874c92d304dc0988f828e270e14044838f071600340dd92831e6e0b6c80187128ad315a408b471381120e3c03091ef03ae37c208bc385015e1094002808907160e3c7f1927d00c237948f540058112008c0708117070e001478d87130d53) (q (ReplayFast.packedGroup 6 0x10d47254fab8c5218b45f248bb917617dc3008e189f5305dc27b47018c4a1c0438392f70ce218041424e4b8926392a7d3c49308c53e7631e85370c3d3e5e33387d89177188445d4f918c422572593c621164d2a8e0bb8aa29ef3038470948bb9d361f642fe88ba9eeb18a43158c929edf05dc13f4f6d898a10dc028804d08d13dae2d687b09e6318943d84ef99df24d0c7984ce181d23382796c7331e593da60e385669ecf200c7984f378c563a6a798c5c90c5e1a42797d2f71e5b17f41414f2b82ee361a6eccdd908a91e9e3d387de9e4b19943148e9a9e3f10f44594dbf8c7e36fa719ce3325393c760bb89be9e33121c74d4f1784de0a0a77cc5290b92167256dc5ad0b562b6a1ecc08507b11e0e04287f70f060f62779c4871dd703a46ed4ec3800a236a75ac04901293ace0bb86629d5f121c6ed451b881e146a6edc8e71bb5361e1718d869d5b181c2294ea78222335a74ec7310e661e3433885ff08a53a6e312895c9a2f345c22a4e3384de38ca74cc52f1d2f18ec30f4e95881e1092749d3150c913a3e6d7840f07fd3a362fd872c9d1705dc4ca47d38e8218a43e94e8985b234e2743c0cf01e1066e0cd851e9d0b0014499490f800a243a741c2e3129139fe7c4854c9193188431288c89cf300b410047bf9bd21efa73ac57f0bc939ce0b683089ccf1a643434e63a8524c0a3e4c7b50f91397631882e30d25396631d84769c9f18ec2b54e4d8cce14a431587d51af5392e31b84769c8f19ac6d5c6251b550d36a0493151a8106ae1a683470a8906860d581a10a8d35ae5ba8d6b16f539162b78d6d126f24dc4024e378c32183423b4e258af6190a711c367101938061a885449be3057c7234de7835e152a6edd3030e271f8498987870e25365e303844e9b2338cc3244d878d6e384a6c2c665111535ee3f086449ad735ac5bf47178f621f643f092f70e2e19126a3c5830a5e351a3bcc779089d1fee2c187fa9af3345c2294d778f7a1f2c2f24d6d8c5e376a6b5c50716ed35a631b849908ed351e31a856098bb171462e4d458b8a32a2692d2f705113466074899898f3110430f4c7788561e9497e844c98a703a455f4be181aa12025d3c0e9130d2e3e30c810b01bd2df60858b178882037a586ce1315db34fc1854aa3861650fc32249798b7a32aa4b7c7ff2605169629485c90b4925861b3854a9293335494e494186e224fe0db854a927b412c82c868f20a924dea078d40918b1d0445dd2f70509229e310862316f9228e2e28d76912b055c059488b8f621f846a0487780b2351a42ac0e913211f9617087e4907719943d887e111bd20a600288ba901718a46f047fd8b4216a466647f384c6347a3f6c00510ed1f8e4b085a08ef3375c144477382ee04e23a8c0e902ee404a391cc270b9230b2389c44f0dc3181c14246d18cd6314a35dc62301d23492354c6650c522572327d42d0c9117e628c84808bd719943338b8e8b37121c4e2456982ee3562053c0b7014d147605b8df08a2f054c370451380b62522286c3911f39141e2df88a68a0b16a42fc44fd807e1b42270c24b0ff912960aa84e088a318843f9408982c60222224c5a911290fce17187c6863f035418f437b816a1fb2031c06d00e235ec6bc806f1ada50ec6b480631b0a184c305837a87cb19b4096802f025602c46d781610021020634c808086ef058c1bb43e3808e2e9a076c49101d90f5e036806f15fd0dee2ac856b10a108561bd821487331994334895e86f721542d3837b0cce1894038806b0fb61e041eb437b8c4a169c038806f0b6a24dc3338ccd0b4224f210ac2150b6e09744514215918a16dc45185a700e201ac03782150e461ed42d088ce80033804000800b0b350de60cf81ca868317b46b28648862f187415c42db883205a42774297832a1472147c2df02ee40220f3d26324d6166490041bf8b622c420dec9691b2243aa0ddc1bb18f216f463d41bb8b8a16fc63b41978c7a14bc2b0418f886e12f208bc16301f503ce29b803281b338940eb80f2811310544bc40558c761582012c60d0c261864011d31d039100560c288ff0305004e42484871bce216a002c05f002601840028089004600541c790a3070a1aac869838b219206f40eb90b2802b017c07083851d360e1c74c8e930682392c3548d6f00be142474381371029004e002801500260e14057842500be02b40c2908e8027005402f80050d5606ec0448023070a0184012803907160e4406c818f0026346485083e5022d004e1e7838500be018402a84c71c6e004c1f383df213a3dac83f90c5037e01ac20184512159004e1e7806100be004c85090d51ede420c1f1854100d624fc06290d11ad642620c7c0d9070a063c18b83ed0025063e1c280af084a017c3558061002642841f98f6d022f075c85840d9870a0e4402f80af00c2107c00990a121aa15040e99098804b001402f80151d863a6200ac005037602240118385022e063c1c580250d060052012c0390a1a140c289851509e2017c35580af0d0e0e6479b908b21963dac05d8149162e036200ac5030a2a0e14030805f002a00940a490a5037e075c85a402580be02b40109091029e049c83c40158a2a017c1c28061002a421c0df81d7211100561c5838500c2017c00a8025213a06fc0eb90ac804b017c03083411ece06fc0eb8f68802b02ec01c850d09e2) (ReplayFast.packedGroup 6 0x213c31b88c90ade217c6c285a910a535966b286449b47368c32150c98a5e0184864515b84aa0caa7e6c57d04ba16c47e651578c6e455a4a0c5b9128133de2da8cf689fb02dc27e5131898644c289bc5b7226d4566332912a9a531314694497d8c42504a1fcc14312f9002602c800887ef0fe434083f695db2bb4a044d178c46345a8abc4970cb145560749408a29b4c64840d2f92811335666a864491bf42045da47ff8ffe237a8a4c2010479451e039807907f9451603a80790981450e0858edea283042c23e513f82160ae287bd0c121ed44f630e8d02a277183c30880de909b21342458838a273133c28f4bdd85c227222b3c63d0acd2ece5d98bdca26f14cc0da8546834306841004bb7976e319a834c63f20d144ce8d28f3f03a647c2109c1ed042544c62718cd68c9f1604327499d876a2674179512f84e21b5a895c66b0cce30ca891cb730eee303a890c6690cd6309288ec363087211a27dec5fd0e593ec60f4826098f318ec63c42e9a3ea0ba48bc434780f20d1a498c66d12613e867d091f91f7a082c8c74fa19f4208141078fb09f433e84103917e8daf0b841694343876a00441a186d6a2370b2c15a511985be2cf2498d0c1087a24c21e4c3c9097d26769a2899d040e00d238fc02d0e3d0d1e1a3803297f72fec5ff848918252fee2438bfa9077188441d502b879614c41a3854a86874d141a14dc39b8600425d9d02b09162eca35bc6b70505129e39f87d5094e0b4a453c625114d445e6fa8d6ea22b339c23b51138c6233ea5dbcc3505be2f9a5dac2e106111b3e06386ce97672ecc5da8487176d43e631e90c10c3d434686890f89ddb0b845ca42198b6608626a9ceed1d7a354c8b441e5836607925fdc48b17f544460d98776a21b05a423f5107854211f287bc63f18f125763108be312b9430613d910696970184860404b80962d2a239c47308da187a726c6211c993bb687b8eeca20f09f401951018822107a83dc62920f543f69069275059a449a71ac6291c6943ee1658100a1f32fdc1758bac8e471c8c61450f783ba074476850f39e16438690c81d7239531f64168c6f8c7e110413e861e8df331f48708c6e85b70b6c27781670df143c6459863f0c3a0ad2368c6250da12f765ee8bcca1cb121c5cb4c37986e30ec626848518b530de61b8489090e30e263ecc7d195e121466150e18912121c63a50cf9cba433c34950dd85be27ba776d1af1aa63bb2000c05d0001435602780f6a1a72fb41758ba4a1a30b8c867c2e1174143360868d04a19731542698c5a81a30344069861ea193160c31a8566a17742ec8d781db1dd9431e138826f1735431630f80d708f9430e17088a29bdb37b468f50c180be02b417e82b2a17b16bc68f502f8c8a350481750bb83b2078c76850b984c61f3a49bc9371cc142d64d28489134142ce5118489141542c62df89aea15f11f43578476a15b133c1f950ab8cca199c65650a985c60c1a6b3c5bf1ace237a853c2c10cb5418683087f0a14b371c349441b883602ca7b3c7b11ecd428e1378e9b2143120c8498464960b07dc58250038cce400a29ac63b0c3e03ce29a80f286c30d84234509f8c0e12ba4b7c62912dd42762488cf880ab186c02a50998f2635ca84bd0610e51424e070900ea123124c67c508f8b0e1b6a846c6230419422e2fd84ae9b2f1f6480787891b2d197e24c865e9c4f1ec43aa8e26a113189446c85fd201d421e31788d8963319a43338b18a1070c24840cd3f050941fe29486330b7a41f60e0855a8b870b042e1507ba6064a8c34947bf8162107a224c62b0f7e112283cc0b108451aa631086a890fb162443e5075882a3812837c25d0bcd41ae1a88f88a0d310fc30f50658b7e3f323b3d3490ecd418e12f87cea0c31e4c257505d8cd2199c642505b905a151282ac25f0bcd413e1b585489ad71ec4401869699cf10541e34b7b8cce1ec25bac5bf04be3f325b7c52f00a91a86137900e86b31a841ac478b8a5e15221eac44d07aa1e043c54b038c5a339c2144adf95be16cc2d58b1095bf31fc2d68b0295b72b6c5b78ade96d32da45ba8b7b076635aa826c5bf0bc9410e00d803106e91eb626986290f5a4c0a65dc6671975332e6658733050618042fe895ca08341042d585ad160d410664585b3163940fe3348667193540de318869298df329c2458c6e837f16a40df503584ba084a5eecbdd090a2eda2e8c5d108f130de61b8c46a05f18ac5c64c37891630da815cbc709122ed2814ca37141a12145124a07940e121c2458a04940f281c2448a1e9b5b01cc03c80ab1b5920de002883697c718a4316862b17c5407e31087b0a03b14a42de859e970319a43338b80867f16fc19f50178c42193a5b7c5b316dd403e31292eca01319a43338bd299971fac6654e8f9d1e0ff2077c0ef269605f2801c7f10f264aa27fec347078d3fc63148e189fd716fc7304fe58766141a7f1cfe30b5616b45874fe3965216cc64a4fb98b523ee27edc5fb09650cfe19f88de9fb316a42d88b189fab160c32f4b0b8b522c2a7e9c5b115d13f466e686929f9f06cc1414fcd9ace35027d3c4351f4d388e2da8e229a4b39741718dcc999b333422447259a4a1c927e2c0e90ee532ee332866919753f0e0d98f169d3718b474d4fbb8f621d541854fb98b622ca27dbc5b113553ebe1a383ca961716bc2d88b0a9c97)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1962443c65503be07840ea8ece90f3076475b486981d23ab4807486785c2482a408c5ab20051b560bb93188d6710d474b45d581d2403a1dcc5b507710f264608869117a231c1d983c8837b06f47fa43c980f201cc03a86d50792439c09b8f7e879301e403980750daa3fda001c57d00050ee6266836d228d0ede6e383f286630da407641b98cda02ac054807900ea0f220cbc1db03c6408a03ec08507b5007e13888de802f15b41c883308007000c0cb807d0772005c1358e14802f007c03e826503c2078c02b807900e601a400b8077005201d40dc83b72306462c87791891f3245dc0e482a90546100c19e8391016a153c84a918506fe052c12586b2877301f433f80a903060ee22b2ce031fcd15467c290d9026a3ffa1dcc819002e009c078856d00e601d444883910db620e200fc07d0582007a1dbc017005209940dc849a803f007c05480ab076e01f42b6826b077101f62b6884110c6211c03e449b83b6078c0f09166832f24244bb8667000607842d486eb119903de33581771f7502369d0837c8007065c01481c90aca000c0558027002e15b42ea88870c72023434c90e10936196407b88110aa214544338878902315fc497408d8ada210405585d5005207240548073004e005c03b88e50aa648142668187037203e404688111155154e2da855291cb00a40e480ab0846154448d82631de915462a888e51dc1154e6d68367228d15462a9855123b923962aa8f288acb065c2b2800290cf01cc03a8e2f1b5222422ebc1351f0d15962b6826b1082221a0cbc0030ada065c05585d6800715b42b28002902301cc03b8075102223942aa8ee71d82219c73b48e580e601dc03a8ecd1d6e39b4433c20b1c5e219a001c07d04d6000a448ceb11fd1204672f85551ca5000e00180a90601023603980771caa023472882051cad0236103820b1d75000e03c807300d201dc03a800311222044475897712463694484895305be3a8c7728e5b1e223bbc74881ef03da07c405c8403067a052c063808d0b2e4d9c1d9938901060482448c0030ada23944b188911235258e014852f0c6a3da2472c96311ca224605585db0052072c44891ba91cb02ac2ed897311ca25b42df82e31e29258e05585d71a8d254e03b80751dce3c3c75248918aaa3b6243cc8910af221e2001c07300ee000c2db82d90475159600f80a901560edc2eb8564926b258c4b6897312a63f9449a4ed98156176401481cb00f23b6403b92351dc215444b652359d9a16647704ee3886a123c23e4eb9826605f272ace551d72083c7714f0f859a3c3a8ddcf290aa63b5a7e6c5bf1f9903fe266836d01fe33da38ec6670b561ec2221c02f08861c748dd84ba927f16dc1b9893ea467025411e52318a6606d467b522f8cce16a47c850a585c242945da516585c245945da522b936248a64e880e91305489e0ad8d02a44b18b46cc8f16a3c3478403340a5814a0df2911c3eb0dc933563168cd4a443121c519521d84e207b416b507d8c62199417593308c6718cc83e5215a39642fc148924483cb50ac0f2520b8cd64ada749c0e12812120c74951f9822e12ea8d0cec5071e46828dcd1f919f145ce33487d8a1ef16dc2a34ec9899a0db42314dc5a1ee00ca32ac6551b8a3b2232ac65503ae074c8c84655a2e607748dc427384e60a1218ac655062948261208596a40f19b4262868681df030c0a280eea40b1a04342823aa40710d467c8463009e4b9a581c487160547fe68984c9091e47e60278462a3df18b46ef508b8c4618944dd4f77a11647bc7bb51f78b6a1532871c0cf01a612f2845c1371eed3dce09b81311ee5403691f85552379402e26992a10f26422c3485001899a11aa6e3cdc704fd3e3e31187b089371a6424d86589ef73dec09a81311f1d3dee7bd813721c53fa67f48f589f173e2c7a64ff59ebe3fec09990129fe73fcc099900a9fd340340998ff49f173fa409990009eef3e2c0988f76a3df04d486f4d659aca17b28bdc5b11a3d0ede1db80b2807700ec0334fa18b6e23fa7bec07b1f423df475d838f23113df61038f7d071e45ea8f4c02d03fd479e01b8086a3cb034407851e387ca088a8f0c6c70f2212328edc33d08060dfa8ecc03700cd3ff62078ffca3ab02144d651d389063e428e7c27505a546ee0b18126a113199484451b38b6e15128d6c52f2829068e0d181c69b9b228c1318dcca2b7280451c817713311c9e20684f4853b016402d829c8a370a748ad80590e4d1396272851b0975455e34c91568cbf18dc32f515b85320a740a893c68f431874308847a89bb137409093750f4137ee2e2856f1bf534ce69982dd22b546a6220847c9b0b18846c2519f84ea04ec16f86fd27820b4a6bbcd770b391c5638a8476a3370f8421150e18d32127c32c4db3a5fe12ba1dcd0bb21c1096e2ac855324b908263188db30f8d023619e840300ba01c40a582092882096c59286cd07724f5c08c808ca3334c740e5519782a608ba4b8c40912e10df6201833d06f9461e0628143024145fe04a801d078d1b8e01c86e2a2fb103c1f08095003a0f128b2d1650ea9063e262818e8d2b16bc34a4ff184e23fc28bcd307281145b631b8920a2d70b7c8b051658e7e45828b1c0e91c253de67bc8466a2c309c4169515f82221f728aec38b2501232605780ad092235bc27783691a51214e31b885b0c76) (ReplayFast.packedGroup 6 0x392400480011a12076c0f08f4d1e963d4c6c98b23033e0aac1548401053e00841a58f570d1a3d6217ace4903b607847a68d891e95094689b8268834b06947a88f630826000412882919c2a3d32128c55d128d00ee209803a834b3d8c2098d090a4606940d3c42102063d4c13587650b7209a20d2c55d1e9a39241c2839f1eae00f47a992c11e92041c0d381d31e95040e21084cb0849028603081a51e9900867a28f590722028404e810300420e0403085551e99040e3b592db02060a2c728409b9caa3d22010c0011eba000c9a88f6501663d642078021067a3d6a010c3911a9100260008027004200bc7ac83051e8e0024200840908063d847ad8f5d09720f1420d8088801300247b08021004e000419180b2801300b40048f4d1c5e00247a6802d075a153c0e4400981363d14128829100123d52128cf5905ea3d942ac83ac801300247a8800105160ef2004c09b1e8a054c00480c100163554016806f04a10c160108027000202cc1ba83051ec90dd67ac83751e9a156404d8f450002115c252800b075a3d441488f55077b0ef47a944a586ea3d342528e151ea1129604d8f4506ea3d342528f5305223d5422b8001077912962528f5888af3d641ba8f4d0ab20a2c1d6cf5901363d140608021004e00040598f5d0822103c7b085171eb50dd608883ad013600b41ba81ca875b00b41d68e1d038d0eb604d8111227600b41d6800b1ea2071c135827d056e392419080bb1e910eb622b8f630aba0eb47ac8f65094b102c04d8f4500da052c06080092785115e04d81110ada0bd489d80550ac2186406f43bd86220bfa1d6c02d1c5d0dd613e8b168137000404d8f5502160c02191c4111eb906960ed8e4881370bd406a8f4701363d34010802700023d940598f5d0822103c7ac8f611eb612a40d2425184023d3a0d2cd83034a129204dce5301350026128802d038e094417a8f6504a6002217ac2f5060b104c7ae42f58042009c00080b284a33d340108f5d043709447b280010826336a0d3c6c3073e3d647ab833728363d3c0ca85130182506c7a794511eaa1b0438c800104d2080c0b2c4e1024e3d1a0b0ce571e91041e05d806680033d747248f59020e3d540b08f4700da056c7a480bb02d23d840b28f4500023d3420481d71c723d441248f4f03a6506c7a54107820e3d8c0008f4d028202c4127821b1e8a057c0b381591e8e3d847a4806d01760bd47a89471034e1c2419141a780023d3402d8141034d0bd610d8f4502b23d2405d81671ec2041c7b1814101620c1417a8323830213c4279842507423d7a17ac21b1e8a05647a480bb02be3d1c03681671ec200047a6824f00b6050438481a7834e1d7210dc0011e9a0a440a0810300023d34148824f028202c437792db075a1ac40e981d71e963d447a9826904d64b0410d83031e923d3c17a80bb00de065414b85cf0a9e17647b241078002076c7a6406583520802007c3dd0841002e05e8e48801338747aa40019c9200046c481cd1e9607746a88f5100123d12000c0011ec6392402b81410a9e15742af8f651eb2102c0058f4502ca057c0ac8f551e8e3d24129806d01761a34a208f57164a003c0e381a3031a3d3c270820304ba09a47a8400f815a02a468481c51aa20abc083834b1e95002e0008f630aba3d947ac840b1c92002c72481c7033e3d2c0ee8f51001309ac7248f5303ba3d44190831100123d22005cf591eca153c0a0828b02061bc43b6838107060194005800f2786094c12683bd1ea9000672481e103c63d2c7a98f5116460aa41518f4500024b047a441cf82ca44320d3c4091eb106963d1876a81931324234403b8742073a004c0011ec6392405d8f55028202c402b8d0900120a2c59181c7034607347a98f4b003600c40d381a51e9e153c2af855d03ba187c7ac8f651ea2102c72d868d0d8a3d5c01d8385071e3d7c7ae845704d63eb41ba832304d24abc212400980023d8c72480bb1eaa51bc7b28f590282094c205800910ee01bc0058f4f0706153c6c7400180024f7c7b240019c9202ec0648f4702c63d847aa81e11e963d6405d814107221024000824504963d44a0d8f4e8193397c7248f59081603240f0819f1e950326063806d0282032272fce49049a091c7a78f51283607847a54e2f8516071a1dece2f1e9d070e1de81c29cb701bc12593a299b7092466d8f4e9aa3074c7a982a91e990d2e1a58d509caf09ac72ac3211ea5394e1548f529ca3076c0f08f4d16463d2a717c1a31c3b0a8c7a94e1583ae3922701c3dd1ff9371e67a91609ab71df4a138d5a9b5b16142db8f889b5349f41c58f34940f281c8144d8b8916287a6a3c98d1322121c4cb4bdd9eee38725dbc8c721ba2802463c8c713b525de8688bb689df43444bb82e109de0b8c8724977a1a6121c5d482eb17e125ce2438b59090e03a454a496d989a2a6c0748b5c92c723045134953934a25fc074899a925f03d402949239eee401a475cd8f1b1208f2472c2cb1a05237e46f919d2396074c78548df91be076c0ea8ebc91bf45a40f08ed0919b42ec87948c797ba272a460cd19138d221e1f6910090f307540ed8eca89df0b841718b9a837313bc0dc80b2832f362c0cb8e8103ae40c232ac0db024d065e0cb81d91cd9126e32a8887093621e432a888709363aea45ec2e31dd922ae5e78c1b05be313a448c6370926)) (q (ReplayFast.packedGroup 6 0xb4275bc5a914ed3a9e1708271050a007c394817725424f0416982d1022212f42678a771d07164434b4e578d0a38d42d48bda9c6b138c6774c33938633045698c3317ca32b4137817701d20b7c8414c978a3211ea646c4cf1d4d303616c82ca88df18dc901847c86f32dc45578c0d1886323475b8c96849f093c12591aa851f1a141bc836d06c610f41478d151cae106c67390e2851f16bc1bc836d0d0a3b641b1843d0cf2120c14784ed08de38d430f865519ce259a71ac4cf06da14bc50b8a1b143228542e48e34851f1a14758843d09021a1466b811105b2123c0c5837908c2120c1b68ed90b5e18fc17d89f3139e286c4c58a1913c2284c741828f026e467a1bcc43d0d0a34a423483790c1a11bc77043798d0a0cc476c843d08d234a475883791dca3b9e33c893f23c93b96297858a86f30b6421e86790d0615342a282270ed2183429782cb05720de44664ee1927e438c0784cef887a33bc66b4ed9887a3b3e31b8fa72122124c1b992e708f93b368bc8e3e9d7b04c45da4ebb85c225ba75cd15b200d3ade0bb801e9d6311c428c8cd69d5b214c6fa4ea58d0a438c72b419ba262138c0cd4cf1822233c2032c6110c2e18740324e5f9c322d3a346c68d0981036e06d812c9c77050c72f44438b6241521e1c3c30885084e2d6821289cb130c2724887880638ea27fc4ff110d0d862668360933b4dc44ce4ea3816a476274ec40f23353a5e09891869a0312446804cd9898a3362748c43523fd129e33584a68c13188c304441985b2452216dc41905b5332e3128cca9d17188c74e4e7d84f63e72407c80f045d39de31086251705397e05b8eb89caf03c407a804f1a510c6610391e6861f0c3c18c8686862f183c18b4da99cae36a41c783871e35395e942927707263c8a72ac4cb0b6a10741b383f49ca73a2c4fe487982ee143a3d9c8790f653946131850e9a7734ec7d4452d898a0cc21acc52d06b139262e28dca9c8307246c485330a8d2c8e31a886f16463e4a49bc5bb126d38e62d785e48ac314bc9f38560835b07140d64e2f8232418270ec52f19ed385631a8df38b0619626e4c5df060d364e2d887d89b0704448984d67a87e2ed26b0c583108135762d890349aa316a46b34d4b81d204e2664ccbd02322b52662c5bf0b8a3312663ccc70b7a33226a4c5bf0b8a28ea684c413084933ee62780e915392c860378b2099df146423c45d18ba2147a66dc47d019a42ba649c57320fd0a1e13882868573008c15c4c8989264c42607c62319c92c5e3168aa78c4250ba3eac66b04ea1f52475c7cd0f6e18ca130c6250cca1ec43fc8f250eaa13cc184415184c21b5c0a88d4a8d7f18a413887770f461adc39484f30d7d231e13886650d0a428243cc75b17691706104880310124c4c39f875b0b82502243bc63105c609bc31286650f6219c446c900f0e6e1d543a384d319f617065da85c10dad1e8e6f98ce28f070e84213475d928224c22aec55d03991c661b391f68ddf4c5c40186e38e7e1e5484f82d28d63411473e81d720591a36093812d02c612ea007c407001d193e03d820705d1173e4c9859f944203a44e043f787fe131c6d783f68abf0f141d145598d0a19fc99043c5881e0f12291c0c50dc5145e2028d60830f02a40c344e183da083a252c59f1b920b4222bc5450a623a3a20dd1f912cd0efe6779318877b011c04a439f873e124c522439f948613341cf8a1b098a0ecc518439f873e0ef42488a0e877b131465d83bd0b52117424183be8803120c80b43bf899a131464486210d020efc3fb8b270f3617ec2598119181d0efe2b685750a8a14bc64943bd898a32ec24185ab075b1884327439f898a32ec569839f09222a9a1cfc49315aa18842668ab10b56120c3274381a1a22f9a1bfc66b1f210dd62d78d8486df189495b434b869647cc8d381d31e850d2e43c8ee103c245d2195d14305f10a361b7828c864714bc2c2904e860b18a451842f7805e007407842f5a4422882010c0211f7e3e8c1028fb2855719ec341832a853f2844509848714310a4679e8f410d1e3c4a115c4351d91087e0748d7108a9086e2d987828423084437a8282841f16a480e41a78b7a15c42f241a58b6e152a0b2d3070f8d058696b8fc282a30efc09041258c36183415a40a190a6445a04dc8c7176e0b8c17589dc804300848fd820b2321008610782072301003e19c8d5c801712641654009881e003a000c00905220184004800b1c92015c0008f5d270a3d6c0388f5908060cf40f181dd034a3d2c7a98f651b124e3c59182a9048e153c7aa8f4502a23902004cf51014200847b18d091eb200247ae81a51eca09ac0d3839f1eae0cdc724839f1eae00f41c2840b06fe1db4364809a8207108408184250b7223fa007c39f001d00267ac800904d600840928f4d1eba392472a8f490176100405780ab00ae00040d283cd081e086c7b28f611eb6052403882f6824b09a43428681004202842008f6311d60594092816082cb068c591823c824b392405d86850d0207143468f570a824522004c2690802392402b80090002080c092826b043e08ac7a78f4b00de06447a992c106223d247aa80bb028e092ca06936f02c904961358d090eca3d4a04dc107013502860508f4d00423d740d28f650ab23d62050c54f1b12363c135826905b20492010c0210a9e0bd2010c0a10006) (q (ReplayFast.packedGroup 6 0x1eac40185fd04e21a44391817709f1087e8ac821f183609c44b1900e843f18948ac816515a6333456741658c4a03a43fb900f0f1a181c138844f1806121461640df81d236aa029c67f1a61007633f801d1a6213dc27184cf051e16bc16c805302ca0a7c3a0856d043e037c1198c3d180a2aa40bb868c81bf30fc06f8c08846715b410f8ef30f8d0596029801d09ee138c26781650c7e0a3c2d7843d0d0a451416c9137065608ca1bcc5a918fd08ce14f87c706f23dd498187e90f5e08cc4f9432b8cf21a0c4068dbf1a7a09f4416423381be3ea460440df8eba3aec29040538d0a0f0c00e84f702ca18fc147843d05b219e43418e230ffe0d9c119854b0c36014c1ff809106563ac406f432b89c610f48a28ead0655014e1b383c309da138c21e91450742014c756896706560f844974233803a0d9c33c868502ca0f0c27b84eb09c618fc21e91450cfe1a0c11981b70a760fdc49883a11be91ffe16c816509ee13b400e8e230d0a0f0c21e91450cf21a0c3ff805312ce0f742a68545036e231402f8eb10655231630d863f01bf0b2c06f40538c7e014a3ffc01d0d0a19e433f868306ce1c6411983fe8fcb0b846e640538a32195416582b8803b00740b2863f087a014c28c847c80a7007427b84e3099e059414785af087a0b64342867f12ce014c3f28da106e318fc33c8ce7220e255a029c685051e03d40b284f709c60074756843d228a0f0c19581b706e2024402947e5831603d41658a070f8e44248a9813120a51f1e53e8a8f14b62ac43e38aae86570cac49847c784e21f1a3e9c3e11a3636a23e3c6291d76386460280e914f91d765a18ebb16e5007627b84e3051e00742504741955e0de66408b7101d20de2346ca690a43323c5588ef31905087e5a98b4316e62dc417087fe81bf36fc15c401d8d0a13dc27184cf051e16bc21e82d90d06201c06f8031005e007429883c30d1a23541a386570f06152c11389f304c6485a06fc28f01ea13dc27184cf100e1a14758848302ca18fc2d7843d228a0b6433c867f0d061484860893105f236fc15c80df0cae044425c821f035e08cc29e83fd0b52270c6208c0b0fca325210fc6830a9a0d442d489c3132a288c10f89ea8a431a1475884f702ca18fc21e86790d0600640db868d235a148430d82b919ce195c1b891f68a430b6427b84e3099e201c342848302ca16bc21e91450eba284c4c589f30a3b098c43c44f782ca10f43428cd70a32341214ac7d3225d05960b28483051e0b6414a87c7118a13dc16f82e114f622ac0748ddb0702125c07a818b22b60b0480344f785b216bc1478165052a23143e382fb0d0a3ac4241867f09ee05b44ea84f1226207f427184970a42044416280f522c242dc825874112c6051428e940f1f82338c61983e11781275627b82d922b613dc46287c705b20a3c0b28295087a128c34289d502ee31748b08111097a133c2e0898298bb1f1c4c18c338e7e1d543a388091b9239724eac271094627542e084cf0292335c088916b0e821d1c97b873910120a148898e5d101f103440744f785b20a3c0b28295118a09c43e38483087a128c34283090eaa1d64989873f0f5e0a148b08111226212f426784f7186603a456585c114e530ce65385c1178d231646289b094d3359c67148c585b20a3c0b28295090629a446289c694d305945348497138929a616c818b137e26040b287c702ee0b64147829505be0bec160914a8f8f0b643e389b4918b18c4175868512de4c0c26787e119ae1cfc8af47c785b20a3c0b28295090610f434287c705b223144e5493d8b06429a462c2d9051e059414a8a69127a125c63390d1118924f63428a6919ae044414782d902ca0a5417d893d189e2a7468c915b175b42046a5493d85b20bac31887dd0e8e202434985bb01ea0b045d2893c94d30a3c07a82d902ca0a5417d84e3058229a4175904b174b2e9c4fa4a698316313c68c8eb8918b0b64147896d175a09c43428cd7022223148e747c78f8e29a47758ba48f8f18b49818e170fc21f7c67d873f25420bac3ee8cf10f8d0a563428eb1052a27724e4c65720290a5614a89c9136530a65458c1b1de630d24e4c9ef041227244f38f2b13090a5617d8483092e0b1414a8b2b172e2e84576c2091bb50a564d980f504de08247ef904b052a0b8c72f8c348413261407489e282cb0a3c16c8aed02ca08243428e3518521bb62d486ec985308842d48c3313863cac54342218b5230a2104c5a917e9059657682d90d0a0a3c2d78e571d0608241758c3d16a62a3c67780e9099e0594a04420995da0b6472b8e8305d609d421e82210c1a3b7c104847684430a3c16c868505f6395c5768e8305d619fc71a8eb70d063a9c69883670586152c2e98221248e47f42c88c5c9d4f0a3c16c868505f6395c5768e8305d638d413a843d1d4e18dc23b847d0413133c07e82089d6f0b6433f863b1c4637cc753c2c3186e490a741c5a918c9395e147868515da2eac2518cef099e170427185a91865170616f82750b820fca728c5a915a52bb65768bab8b52270a576c2d9051e395c33f8aed17262e5c53381771de62e846988b95090a3942576c2d9051e395c5d58bcf175e29ec074817704c62bb25d5c2d91d0616a45d54e83851e395c1708271087a1a147538eb702ee03a48b2830902221d543a984bd0e7e4a842678bcb1d06) (ReplayFast.packedGroup 6 0x8344538371043e17bc27782608bdf2a6c13fca8910ee29e2130c66504c2121c4ae426184c22a4210fc6650d0a1ec43f887552782087c27788d9099e335c088827f22c225742438bec89df199486884ef12b9087e33287b10eaa3acc19590d109de087a1b8c665114e17bc1b88eb321a213bc354437194c60dc42438a5c8bdf2d74354848716a908ce16c801d0272045c313863b0c7e08341198b890b832e1c5a48dfb166d08ce08b863f05b204e400e86270c76083433290c704662a0c2ea8c128467045c31f90c705b204e400e86270c76083433282330baa2b245628dfb14e508ce08b863f05b204e400e86270c7608346528ca11bf62f1a106c20d17162b2c6168ca7218e19ac2ea420d81be229c106866b18522d3a106c20d153a2d7c6708c4e841b08345328f19157508360bb895d0cc6121c455411785b20074119811704190f0e0ef8644841b08344b185ee841b2d3c5bf866b0785045e1198685087a045c25e84cf02720b6400e85c10bea120c8ad8a390c4244ac10645f59a2a03844e385ef9c8e27ba2e6c66b05be198a2e0c4cf15aa330c5c88c67186a05dc31282710cd608341fbc48321263452119c11702720b6400e83f70b8227fc119843d13da231c4e242338cca1a1421e84bd099e04e416c801d04660b842e685ef0c4a1cb45c48d3b14c517363328a370f621eac7d489968b831994342843d097a04e416c801d114e1f6497b85c107830f045fb45c1803a04e426785c10cca265c45381772611170645386650fb24bdc6528b891856455456444f9a5ee0f021fbc01d02a315f46c2411787ee045c00e86650c52474c0a844f79c7e334489743f793de19ac08b8621051e133c16c801d02a2120c8ad820d1471054628c8db8822f0a3c08b84cf022204e416c801d02a22b546618b9118ce30d40bb86250cd608343fb84830e0a34546a58cae82a30a3c08b84cf022204e416c801d02a10e0617086650fe223649e085fd0dad054633283f71a2a120c119815107022d720a8c1511712298c7d481770f65054617086650c4a0542119cc2b17ee2a245a6817704650fde33288a70f621f643f887f710064bdc9e0870507ee30ac5fb8a89169a3f1460c43f787820b847de86d6878325b4a048b5c81bf2b545c88c35195e19ac06f43818c4a19943f893c113fe44bc4f6408b816e022a1b8ca630d522992147c43d0bf109fe13f8ba10702458213fc27f0fba45ac633427f986a2fdc7b78a88843f1aa474d8ba282cb0b7c8e74151996a458209cc1390c6e10f489884e3092e325a09cc68502ca3b6400e82d902a204e459f8a57169e2d145a486651f1e05dc3aa8e2882730b6400e816502a21a1476c8985043e306c31286851db2007433287f70f5e19c4383875b05b22fb46098177087a09fc5cb80f503160824803813907820444241896706e212f210fc67f0d0a3b640a889850c4a0fdc5f58bf917e2199433887db043e1ccc35c8be9211e1b6c147856d0b8a38e21fbc67f0d0a05444c28625087a0fdc3fb878d10d213dc60483551a622ffa27bc62509d719c43ad83fb82ee38a21fbc0e90e0219943008c2d050a05dc3b9873102221ebc40e84bc82a319fc342868302a10f067d48c8d0ee50e8661f83551871054676c8151130219ac1d083c107ee3e3c3aa83fb16e62d9c10f8b8a87f73c745da43f78cd62dfc5bb82e102ee2ed433187550ea617bc2fa873f25421cb464686d68783423c1e08b790fca2dfa1e0c66b0c463e3c40183c1170e430c5c543c184c603da1d0cb5316b22d5410f8d3116a1087e7c787ab0c460d542428d1709f604dc46141519db205420dcca8d090a2a520a8c4a304e2189433581510baa0e820a8c98d04e2189433586eb0fe219c480783f725424f043ad80e50b9e3464317898705c223643498647176a05242e4815082cb18dc00e82d90cfe1a0c0dc88910cb2455c241915902ca087c1e083c307ef1bac0d791ac87873e3c3aa8981137e271c19589b4878326ec31283a19b5619c43ad898d12c627d450f832b82ee2ed210fc9e31366188c1048d9682cb19fc0dc8891003a014c31b86590d0a3ac4241915711c2133c10f896707560592119c625041905968ac82330656271c0b28a2686570cac5108a331f1e33b2195cd6d1df2200c7c78a22843f06e48ab86370d0a19fc32c8eb105b2007402988e1099e45644488111043e01ec116832b136a27d435d89868657174c0c580f506560a7c8ad82631a924122195d08b22b2258c2e78f67286d0a7e80a8e6903c6401210fc4b90d064b0c1fd41b985b2007431b8685043e3ac424b88e1099e201c27683c10d0a06e2119c993132a3be44cc421f8b0619fc3428e3500a618dc21e84a308de11dc23e84cf0a32259c1d59159043e08cc14f8c4f02ca2a7214fc62522b21fc433892a10e6635b4147cbf31892455454b423396be2d6c77c89c2843f45641d5821f13860a3c77c8b6714ca2dfc1198b8a851f2d945c38b7914c208ce24281772119087e1d58519043e08cc1478c171df23052147c3ab051e18942e082e1210e36846368bc9054a03d40c587d31b290a3e55b8ef9156908ce8ac8233051e0b8413886250fe219c49e0875b0e661baca04912f07ae191c5da88d91ad603940a18e97017e095c31781512712223c2e68596851f2a1c77c8a84846745640748f8f201e)))) (q (q (ReplayFast.packedGroup 6 0xa14394873327821fac23c84b507ee2a6a25ac2850e661fac39887050e521e4c6a08a9d18ae4c6408c816d0a3e133c25785fb0fa111e65fc8d4117ed11be136826f04e224e45c943f798aa319c08c916121a20f0663780f08763000c2b683810cf21a1416c80150906055c0cd8d371a263a443418331226e151c1b1890f0066089c3b48c6f05961acc0e588cc870314bc0ab8015090634dc16c801d1a263a441c0860d1c1e0be40668ede870301d4055800310ea23c448989291236247c2ed81190b9214e489443758b52403a176c2d90d0a0054241815703362d745af82ed0af60cc45a842ed86ea08ac5a941598a3e05640c14157802a120c17686850cfe147c16c815686ff04640748bac86a744dc82d42ed803a0b6426789f713ea261c4ee842b023212bc3cb92f722aa26d2153c1190856425ca044273823210ac6d991ce841b0464377418181d2306208ecb2b14ce03a45cb4111969e2a2c0748c1a81bf2cf453d80e9179d030662b8b5f189e33ec09c401589e2007410180df0222199400a8e911a2634dc07880e101820334067811d1afe421402c9125041a4ae491182ed099e447c7548f8321d601c405d80370fde0514374939d0d9a1c34045818107a60e0433889b313ca1ccc1d882730d49047600a8d131d2203c406680df023a007416c8685054e0bb41a94371886a38421a9cd131d2203c4066843508de3b8c31f82c524c90bb695d820c854f1a1433f8d370a4a488c6898e9101e2033421a846f1dc618fc1628d9a84ef287407489bc802b09dc27484e7023a037c34286790cfe1a0c15380150a490b5610489b2854f007409580f5257606f4039822d016603d4030894d0d6109de16c80df0cfe1a14130c51f02af060c0ac847e8223047406f801d05b21a1433c867f138e055c088851f030605640ad87a1259628c44f78119221e2edc49c8173144d055e4e3811d01be0074342867f040613a409581570a4a27bc13882611462046413b8d3701ea258c7fd427799764ae4911911f1d5225a40de8f83009e03c406080cd210a1fbc37486cd06f60f4c807426193de037c0ab801d09d204ac08e90eb023228c20abc01d138e047406f82d90d0a27bc27482fd0a1204ac500815701ea258c836415782da10d47488d1301c24b9c130910f0232055c2378cbc84c3344c07082df229a2f5c119c63f1dc5047608e89808307060c28f411d81be007416c86850cfe0472106c43508f105ce4608138823b263c4c28999130e04740b9819b886a11ba0b9d15705c209c4312898d027205cc0b68bb50ea64a842c188a3132505ce170851f099e05cc3aa819184c6191a0b9c98d085619a439f87950f620b442568595286d04764c3899714d23aec08dc16d2271037e278801d092e125424780df023605cc0c8819b0c524c0c3f087eb131e26344c28817102626241b8873f0f0e1d6c09c842901d609c417087a314d2191c08e8353022f02fc08b419b9582087c55c8139151106463328a6314ae18a47c8930305c21fac83d875b0bbe191a0b9c11b01be125c247801d040606444de89b3138a0b8408c86ef09b6136431482e1103e29a4119930320f605cc3f0873f0dae0b5413b824d0b222c820c8c191043e03a41048295023228720c8c191144a3fc44f141919bb628bc4f68ddd04e204643c293c10dad046e24784970236271c51380e91bb629120abc3090eaa1d5c989940f19b9046e5328497091e007455d898f02362bb4544411b8272046c10f41399ae2377208dcd191bb5045e16982d10236064415340df891e125c00e82d901be261c2478b5f022e3bac6274117892e319a06fc2d9040626d44ff89870cca229c31489f7105e27d44ee8119085603a42278ce50f0a1e3c950879327821c1c39984b3095e12d48b09319199e0a1c26d82ed07a6010405b8334803b0b6400e8139022e44c427180df0222120c33f86850336280433288a70fb24bdc35483c082231a1433c867f0d06147c0ab801481bf045c10684830cfe1a140cd91310222007406f82610466258c14a820884c3037c1068483003a09821b8c99913020a544c24261917608ce35489c681bf04e433f8685022e066c898851909c60b6400e843d01be341407a82fb058a4344825821f944a265c07489c4841b045c898851909c611fa0cdc48f0336344a08bc2d90272007421e8685022e189c31f82fb041a087c130866506fe0dc41fb823309de428c53344ef918e1aa2119c6650c420bec35e8233066222f21fbc6210d52122c1fb823305c60b8459543f7866229621b8c26105b2007409c81170c7e083410f86210c4e0dc43548b3f165a120c17588d91a2a133c75243718cca10f4342837121462e4a1bfc26105b2007409c81170c7e083410f862706fe098416c801d0272045c31f821f0c7617021bfc6850cca10f41b890a31735098616c801d0272045c31f820d043e189c1308b8b06e230b2130c1170c7e0b64342843d003a04e4106821f176e09821b8c66b04e20fdc1bf427fa2322d3a130c62105f60984532823316bd098613f8bf904c22eba13fc62105f608cc5458a7b04c319ac85142339d660b146ff421f843e2b546618b9118ce30d45f381770c4a173210fca3721a2199417d821f046627fc3328eb304fd08ce5318eb316b9087e1628dfc841b045c31f863b0c4e04e416c801d0466) (ReplayFast.packedGroup 6 0x1f8439f828b01be026c8e740df823227da05cca911a0e2a3a020c2750c5a080c16f8041253a252414d87e10fbe0e5439f87350dd24a6414c8b250492065491781f480830b7c13a866b0c5a038431080150d0a080c2418cf900824c4c39f87b12532473c05c8cd50612369c3ab87530e961ce43748299164a09240ca81f50b261ab422381d51e2e26ea05cc2df00821cfc8e786410262351a020c2df04ea047200ac01d002a055c2738cbb0082037c07e80e11a26229c08b811b09060b7c09f86850cfe1ec405c816d0a3e133c2378dd2817318b416f80b92149046e0708d13022e046c4608aba823732ec0708d13114e046c16f8275054e047639b87550fc225f208dc2df09061a1433f811b14ca2e145bf811904e6473c267873f0a3e1d54739411b8c5a0b7c24184f1027e1cfc94c91cf0236297452f842b0f620b3c2c989c2823709d431683f9023204c485283b7101e369a08bc0e11a26087a07ec04102ae037c16f82750cfe1a1400a84830306139c00e80fd022e0a14394931325421cd49e087552532473c1eb8cc90c62007c86783f32226191c206824d0d9d045e5c88b8314c604643ee87450e8e1c14404822d02360fca07ec04102ae037c00e867f0d0a00542418cbb09ce1884088811d022e06040b682611b4e133c07e847e83030b7c13a84830a3e133c71f88051012503c39c875b12f904fe342867f0eaa200c184811b1c7d045e16f8a65170a04648e787470e7e19c43aa8116823b18b416f8cd50c8a05b43f087df0a3e1cfc95084cf239e38fc53281191709044616f8275050a1ca439993130e6a1fac3aa897c81bf010433f8685002a120c0c184e702ae037c09f862d022204745a7826f0fa20cc42bd8c02823b344c21a85d1099e0b8c98b8fc910064c4c2bd83311c262d02088c157008219fc34280150906139c16c818301be04fc00e8683114e047407a8110827f30d45a68d871c2605b4394851f254242b208ec62d19760b8c13f88ab184a09bc2158e130fa21ca4398856d0d5a1e342938e0108a5044627380df05b2060c17d82c32095037e0ab801509ce010400e8cbb01c2344c08888a705c618c408e80df0d26114440188090f621d6c2f190a881bf0b8c06f84cf1ba617847e440df89061a1433f851f01be05b4331411d969a060454440df89061a1433f851f02da02e62ee8cd48083139c0c18157002a007416c80df00820384689811c8083055c0c182d9003a005427380df16562e8433f868509062e8c314862519761a0c1df851f02da0c1c02083c10cc617743494041803a060c16c801502ae139c06f8b990cfe1a142418ba30d0632ec5958ba1077e0d1426d84d90a3e05b4020830b0eaa1d5c989940f051235040d7856d1c6e151a020cb2b174218945d18cbb00821fac33885e31a8101065d18b2b1742299c65d87070e6604fc14480410fc2077c6a0404191a60104172820301720cd459586250d690d161838e610a3e05b41a287550fc20c2c2f08d40868b189498987950f620a143038344877f055c0c182d9003a005427380df16562e845cc8685174632ec34184cf060e398425687e126261b841df44ad974611e63148dde877f133c59586250f2a1ec41a2c4ad0b1e2e7a183c803100a4c4c3c3940f050a0a246a08607035e15b42a68f9306a22e742298575172e0cc45ca41178bc60c1a06fccbb01be0b841df84cf068a045c7668a7917aa046423c912e822f0b841a284f101c2344c08b4345966a29541068b3a822f045c07484e9179a04c427b411784e2229c1708a7110da21ac53c8a6f0c5238fc21580e501d6200c40288090f824c4c39f87950eb60a0c2568bb50c8e0d1408b43bf85c219fc34284831976147c0b683bf01c2344c45389b109d229e41e08629214a177433144e981d22f1408c9164877f0b8400f8b3514aa2cec08c93190c4218a437e83bf25424f043498d0f0b22270a06fcbd714f62cf406f811904e2502439493c101360b4a06fc0e11a26037a153c27526261cfc14291cf01c2046468982a689cf060c16c8d62896b16a47c744798e8a1d1c3cd88091d1a12ba237c5e31f910f06184943f1a810a9e64f80e917090986170801f06121d543a986ff25424c5c116cb832632298a0cdc5e30fa1060e11680150906007416c86850cfe066c119826112c6060c26789991462289c15389c684c3055c116819b0466098410f83c1099e0b8498b88090eb6191c7e485e30ff10f0600a848305b21a1433f818284c308b40ab82d9003a00540cd84830d0a19fc13084cf0307147c0c1810d02b61e84472426185c2098417094090e524c4c95087550d2e191c2ef908884c327144c0820d137908ce7488d1301e20334119419b802a120c342819b003a19fc34282d9002a120c13084cf045a0f044e38963133228c41538a268783455c11683c102ad0fde2c191568783160c1d8c2e104c6373432385cf13820e0670d8754845b27bc4d98625045a455c2b6866513d60bb62df85a91b9508c630d8b8e845b303400a84830d0a19fc11684e9021a147c3d09226845b00542418679045a3a4468980f122860f02116c67f0d0a0b6400a84830306007409580f505aa3fbc7389051130a0b5407a8509200e04cc0008231045a406c0ee903a82af19e416c815705da0e04237867f0d0a007400a84830336344c0708e910762)) (q (ReplayFast.packedGroup 6 0x4fe06d804101be502439987eb002a2124552888d022229cc073813b158903de06d804101be502439493c1002a44bc09f80f7159504fe06d804101be09c400e83050afa1f4207bc0db0082037ca048729278209c489787310e0a1e4c33580150d0a403c09e807b18ea0cc407b83d30f4a329a07bc0db0082037ca048729278209c48978793002a007434283310a421a14341836708ae12dc2b683ab1fb61f4206fc0f701b6005406f801d183a19a4020868506622ffc2bd8221023b188438b40f781b6005406f801d183a19a454180410d06304c6ed8bfb01ee1614613862b0442378207bc2210c421f6497b8789051221a40d78cf281bf007406d804101be047407b8487182229fc3348177027e2e5c316826f161a066c807413f823a037c02080db01ee121c53f813f182a18ac2bb8263154504fe06f804101b6005408e80f7090e23d447c80e717f503de6ed8a7f02ee03da08ec0df01b6010416c8eaf17d9037e16c80df13b903f62978ee681bf261406d804102ee037c07bc0f70616398c3aa85fd1b6103de45d85e302ee0d9432440df8d0a122c19889de81b7260400a801d05b201044d989bd137e26d408c87730e0a1d6419589c68183178c43c409b825a037407b40418082030400e80db013609dc52f40db818201044dd409b802a03044df809b0c820b642cd89b501be271a020c6790d0a0b6400e80150c820384020809b0182062c84e8829086a11a488e8e9f06e6036c1e480fc81b7062c84e8b37166a0b1452a8b2d02ee046486f91510f7e04aa060c04101c2007416c86850cf2030406d843508d20cc488e8373106a243c4e580fd886a430449c82f9046203de09581632199038e16b80f701c612c206dc2d90182036c4fa40f78b2a312a071c4d3189d036e16c801d018203a4549842b002a25cc04d82710cd61a0c06d81af01c615b432487e10f0e10a41a881a50a5e2a647268a9681c715347c9854706a22a5c293862b0c11036e16c80c101d200544b9809b0f462a72060c0e301d2005434280e10182427404d80410c4203f46da87e101b604fc5e340db8d06030404d866b003a1a14070909d01fa1bac0d7811b01c618846da87e101d203dc06d8119193218ac1e140fd81c603a400a868501c2030484e809b008203f40d787770e664c4c3f58755023a04fc1958962827f0054424894301ce328409dc62b0aee191208ec0e907f62f1a07ec683018203f408dc5851f2503f607180e901c20304342909d01fa16a42bb8ca881fb1a1484e80150b5203f43ab940f0c8a18ac65440fd9c5216a40bb8ca281cf161407e40e381c2005434280e3090633e40738acb090e2aea073c0e10d0a120c67c809b003a0b8407384870d7e046c2698ab282370b8471f8fc910121d6c0ef864681cf18a404d82e1002a030413880410c422124539888d01ce35042b6857701fa2b12073c66b0fc21f7c39f87b125420b443498591158d038e04d82710cd6188400a801d0406038c073888915960b843148a691d76338c83d84d90f460a540a187e10fd61cfc3d884a70eb60b440c9858d0c8e090405f8b2081cf007400a809b01c6030402080df113a228453d80e70c924c0c2b6862b159e03f633c8683226e20342978c7c81cf026c00e801501c6037c3f487af09f6005416c915a81c709c44418885157a2b0c1708a691d76338c26b829502e205e43f087eb018a048439f875b27120b44904864681bf134c75d40db8cd603dc37586710da209540d7870703d208d403d813a8183038432080150d0a03042418cf9140d030606d87ed01be026c138866b0082038400e86850cf2263c4c189890182263407185cf0a5e4a7c2c087e11b221e1c0d7842906a20692071c42b0aea39344ca40c1903210d4234911d1d3e0dcc4c590c11b7e264c060899481b70384020809b0cd6037c074801d01c620dc0bb82d9002a062c32086210d0a19e407380fd0a5e0b2c8a984a1086a4474359893f01b6437c491811900e643e44e940fd81c2167c74f8a151ab216ac51d40e786ca4c6a071c8370d0a19e441c8a05139a447474f843508d2280c1b990c11b7e28240608a0a81bf026c00a801d1452264408c8295147102e62d4901681370074342809b01c202e467c849101c610d406f846881c719a44f240df93be15ec80b85af06da278205cc01d01722d1c3348a57002a2d2404d82d913ba188437685688173026c00e80b901d22a04334857d202e16a454340c18b563cda05cc2d913ba026c53f8015182605dc2be83891c51026e0708685090633e400a809b04122d1204dc487150603a45a440418082261434282d90082277414580e1002a0b544f38cf902ee120c04d8948808318b43108015003a0b643358275008202e44b980df070a3e44981922f0b5e1f843ef87870e6a030414e80e301d2039c5ab88b916a610ac2148e230faa0cec1ac8b5a81bf0b6400a8041017225cc00e82750c5a1884981922f0fc21f7c3f4873f0f0e1cd43d7829d0182038c07480e716b22d5c45c8b51023210ac21492f3239e0b5c3ea833b09a2135427d82e7033a05d49b340c185b22a6205cc015003a0b64020866b0c5a0384342811b1f2216bc060843501be02e2060c28b188e311454880fd0181046e34282d90c42120c67c811b0fc247ba08dc7b10b52312a07ed0d309a6083206fc62d2606) (q (ReplayFast.packedGroup 6 0x9ac09dc2e3027508164768263104d04ee131920e800b197c05682ff0016001403088db12660b8c8648205201a24b2005c90f001604ec04d89208277088448c800b00c2017c135813b1aa61f843ef81af26264a8411388d705660b744518924844f3c5c45b42218b0a002c030820d84d62332102c06100be48520eac5a90b7a1792005c925040a0754005890e83ab017c6b78edf099e37d40ea916c840b243c24a82048413077476e4205921e017c6b78edf099e075449081f58b12455a0eac1b91c8a24620dcc0611062393c2b68936833b3ce48ae9286833709d41388b36832737bc68f41839d160a1430086071af106062c48369093a196433d867d1a5d05e6306860f093a33aa0bac533033e151a0b8c1710ac904ce0ba8135026640420bac00102623e520b9c075112905c62a8813702623dc20b7c8ad1b850596042800082b308147cd4157887611a20aad0691b8904e6225804506b503de2618699087a18dc271815908f5039e6af90d50a95038e1f886e48183065412481f48137162432f408b80ee4b32029c0b1084901066628cc6803b3b2430c8cf6802b01040298997002a01040298a370082014c4f680530082007451780e301ee04640bb80410182014e07b80e30136005416c86850cfe039c0458053027205544f1867f05b2005404d80e301ee1a14073808b00a604e40aa817702324594513415582ee0dfc0748177031603d480380e902ee27a469889df090a15e44e48750827303dc342809b01ce26141d8899880a700744c7868501ce007450e808b01ee007400a809b01c60b6407481770d0a039c0c580f5200e014c09c84852026195c80a8579145504e6074817717fa007c639408b803a005407b80e3040628a434280e713ce264450f8119085603a41bf915502de1ca4398879327821c143c687a5095e44bc6678453080a0f44021808b09be1e7c36540f781c6010400a801d05b21a1433f868301ee2fc46288a9518b604640738c471a624554074842b0e521cc43c987050f1a1e946678453075601ec1a883fd074103de07b801d05b227da07bc68505b2010404d80f70272313462f866901c618941988c3b0ae205546e585bd18c505562d48c6282731a1416c80f701ce27d207bc01505b2038c33f813901ee27740aa8d310371055608c837f22aa13cc84c872881ef11140208015003a0b645fb8a9b023203dc6b984f90f2d04e616c80e313ba2e9c09c413f9bae3772071c2d9136a026c00a80e3130104464db89bf090a26ea071c26301c5039e21a8ece81c726cc4df89c102ee0c2c3a992a12186271a06ec12d1be2037424040df892608aa04dc041002a007404d80e317122e0c06f84d31721037e020809b01c62d3406f801d1706046416c8b5d002a2e240bb80e70dc6355a07ec1630255039e5a68b5d05c22e42071c0150082007404d80df05b21a0c0718bf718aa0464073896d189a03dc6b9879725ee1e241438ddd035e046c61b40f7a196319a073c2d90082026c0718bf701be007462a8119002a316c31d8c6701ce16bc62180fd1d3d039e16c8bf70cd6189436887f70fe21e6c8058ce90b32318a071c0df003a010404d8a2f13da046400a8a3702ee03068b28a44813718ec33f80f7027e044406f80e305b21a1404d80c101c203a484889f4818304e44fa849324060dc204dc0e301be04fc088801505b2026ca0481190e521cc49e08705225e456c98c409b81be044400a868501c203a48488a1f0d0a0384848811101be03a4071813f023218943348015003a0b640bb80c101ce026c4e8413f8222037c071801505b21a1433f813f13ba055407080e92122278a0aac9e70c4a19a40bb8583112203d40c59015018303042b4413f8c7619fc07b411185b226d400a89bf01be19fc28e863b01ef120c6f9409b8136062c87590df0cae43b2073c2df0e7a0592071c01d05b227dc16c80150cfe007406f818b0d0628a40bb8583235a224411380f504ee0a7a06fc01d131e00544c8867f0082037c071908f1136225c07340e38082265c341898101c6263431d868501fa4242071c0f701c61eac3c3842906a21fea071c0e301ef12144c440e389ea134c0b98a8a81bf01044cb867f05b218ec49e40db8c5a1f42020c0e301b6037c138866b0082005400e94090e521e4c9e080f7022204fc1a687d10bf60c1408c900f15fe12cc2ca8cc0827f15ec0714111a8121ccc3f5929e81ef036c02080df01c6005407b8581069a2b2a07bc0db0082037ca0487330fd64a7c071c0db01be010400e868501ee038c088813f0662262209fd40926261d54398870506561b5463986850661044606d804101be038ca0487310e0a03dc00e81110daa04fa088c04101b603dc0718eaf01be0444a0487330fd6220443f8aa114de039c09d8ab4827f3abca0493130eaa2acc1958c9e81c7007416c80f701b6037c020868501c60cc44f840e39d5e502439493c10f2609c4335900f188a2a4408c80e281ef036c06f82710082005400e82d90d0a080c07b8c3918a22a5448a83310232311c215813f175250241bf87290e621e4c9e087050f1a1e9425782d3027a114c202815505ce02dc351413f85b2005406f89171092036c02080e718b218ac13885770fa103de00a884901b6037c020801d28121ccc3f580f7027e0464638895102222f44073813b1961) (ReplayFast.packedGroup 6 0x1c0631f861f08fa0a9400846ff840248ca36bcc4f25362c4a114c58504510a5629c86d7052912be2578a0e879b0f342448ade8ddf1a741ad43b18d3a0ec2376c5a91fa51bae2d885af15dd1b8e0ed91b68dc316a47db42f585ea405a36bc0a90156251c24d42f5840a0bd236ac07700e6373a367ca2f07662862365c0d91dae074477840978092025a214d01708522a9a26bc5bd0766135a35fc0e11d3d1af640b824713151ad62d8906289b316a42de84d88d673dec7f980008d634e2c74746ad840a361451f46a990762c9c352c62b147d10a6315862d08511a8e80b8697891628e2349c48b160d1a4652085bf1489197e32f899687fb3a541fe468d8d1a16fc6a2468d92f232b2342cf3b071e4a22341c5b11625197e51b817713fd197634c865c86b719b41ad443b8cca10ea308c6110cab1874240464f80f201cc162892a828b050c0a28223149a1aaa307c1bb0c13174c1a545c1a51a170490645f982c611fa10cc085043117d6175899882e305c471845ef872638c22f1c1c113250a7e63c829f0065178682f838b20cd177673581d11cd910fe23186810a9505c60b881d3087d175e26488fe8ba33b5c1c38ed48b9b070421f42098412387c76381d7231d08268db820922e1172676d838f23b9167e2cf8edc8b831664948459fa3ae0e2c8ef419d80a60c0201bc039006e000200bc0170339166e92b8ee91e0916562c188468aab497c8e6855524d5164e96f84248b2323ac71c4495892a0bea1b2c29506c9163e3d386448b1b18a44e345778b5e2efa2bad12f1d7a50222b3c5271bcd086e1a8821a8acb2ec42458bbc8aa329440748b108a9b01dc0398dc08a930d5402f44f5a1562a9a123c5af1c7213ec27a85ed0e4e091c0a49360800b03fc1b69231036e001229ac07700e608f2221c5850885149629485c90c6514862d4901e8a3f19042c5451d8cce3daa287c6670a1b16a455344f789ee276427b857d0c5a27f432287df0fd64a843ad8a431cba42a42ef8d8489ef15f427b85a91b0a276a27ccd85179d13de2be84f38cce16a458b44ef9376121c4df44ed8c4213a62d48b7a89cf14bc35940b98cce02e2272c667162d138e1c58f0a89bf189438e40f7892e03da18cc0b5063110e62c28b6e87f316141fc41798b1205e21b0c43906c113763128db489b719ac71744d98cce36f226bc5a91aed13560a784dc89a3160c59141a78b52069a25dc2550c9d0f1e33586ea868f27d424489f0831f16d42a340a18afa405c050903e81f70d1c1e380b101f6063a257c489144d12b68ac9016894f16fc3e588031a66179a250c63b086a336c67f449d892a115a237c169060108a622983a8812f08a404b4457887a138c72c4453a7da2dba221c1c707f110fe7c58f730bae436a21dc6672156121c660442997b2121c5e4441b805e10fc85743fb8cca199c5f243f98c7621ba1b8c371046d0fce0748dd887a70b1c08043cd879a2be42d58afc879b16b42d98c68865316e41944017802e143479143c3886a131425d84c1065613b432a43798b5e0de21dfc44106e90c261b18308876f16a42d78c90876312540fe84e5078d0e862a4854d0c324bba153c5b7054d0c361868cb6861314bc1b9830887130dd40784317862e00421bfc9530b5a50da1bac63f22810dc675a823a86cb0a1449c435b89861a1a1acd13d0045063e0c78415068d0d4e01881fe868f10dc262841a868b3bf40f09194867710d42488466866b187c33b8464865719b421b861e862f05ac4ce430b82322042184c23505310c1e00a823c85ff12244db42fb89c63c7a17cc7771a7e191a178c5af22e50b9e0e2856685cb178c287429f887e0a7a16fc2551ac90b5e2df8e3885ab178c2ee8d2485a7133c16742d1891e34da167c4c9086a344c24785d0858b3f1c93083d12499083e0f685bd041e1f2422142c384d608da118c26f06e9055e1188988800b00140ab408b800a022a0b9c00502e505560028154854f00141a940f3800a03ca14fc0050a690a6e00293848533001487c4295800a0be2143c005068d0a1600290c084ff00144164273800a35d2130c00505e1090600283cc816700140594033800a00ca11ac005087508c607489b6845b16e474442278de63572110c487202d08163158aa680bf199c3328c7a800b017c002869b1a6220da0fac33706ad02862fb85ff1b45017e41b80a100be23220dccedb10023b12050c05f0142120c40a885b107a3bac410413ba0463c8473740db8c5a359202fc49510b635bc42f84cf1c8a017c42740af898a3442002c0af000a20dc71682ca815f20dc0fa80ae80bf017c6b78edf099e06e2057c2cb000902762de89c280c309bc06d400b813a019a002c837000a20f4005801389920cc2005c005107a232441b4005904220dc1c28005001604ec429884910b6004c05784cf00c218a442f4061a6061f7c950806110bd02be311805f015e12047f08825087a38cc94e8843035e1f843348b030f620d442d3854a82771254102406180c2017c4b783f305ba04ea102c06100be216c6b78edf099e217c0dc884f0ade3f2416e82e302770acc41240af80c2017c18b8d04815b118486a4005969602bc05682ff000a002c135813b1d0902be761800584d6002c056806100be0bfc10280050b0e02bc2ec826b0442238c2e28e212435088600580ad05fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1b9473f41a9861e0f342be8d85095d06862db823d0352162c0d0424786f2091c5d5430f88520214224852f0ea6069437284d7035316dc16c823d00ee14bc0d2863d127e0d8c142841928760cac815816b0352116c18744d78ea616dc16c84490a5e0694372842b0479039e06880e6889319043a985b705b239fc2c586e5034208f20d6c37306c618f4297828506563ebc1a18309268a06b2214c4290a5e1d4c2db82d9047e1b940d2442ba086080207dc0fb015d06b613d81ac853f195414f44298c821d4c1eac5b705b20f5411b4389886a33e48dc838887ab162c89b8200861f0c3c3b282b486b717e499443498692441a1a0cd411b0a1f8456f8adb0dd64c4c8aa911112fd0b7e2d485af18150b4e1b483da853b03a4123c8e70e26190a06dc5ff202d0216042857d048e036c16983fb044213dc2be82df05e22cc44e1857d05e20a7456b8fcd16790a7616c85b70dde2cd421583b3053a112459c429d8b6e14bc08d81a5053a2cba178c0e902390b7e1fd82210afa188453b8a5514da0b7c52387d9154e06cc79742df89ee0b642db86ef14e210ac1d982df089229d216fc5b70a5e046c0d28a6b053b0d4424483d481b7091c11080850afa190431080db1796199c6e58429202e16ec21c8bb2844316a42bb40db81b6091c2be829d166e17ac110429d81d23bcc08e866717b5036e12384f70afa190453b8a6d14e616a4243864905be0d043f087e705b216dc12a877f0d72036c0ea811b14e9091e042857d0c4218b4322940f048e0de485587d8848f15f431686450fc24c4c1789163053a0bc42be862d0c8a1f84989916309ee091c34e940f04de18847e784d714a20b642db835b22e62afa26bc57d09c9091e2be862d010a091c1bc84f4848f15f431686450fc24c4c1789163048e0a762d485af1559091e178857d0c5a19143f0931322c61f9c35c87b904de091c5568fcf1926292c55585b702362a7c73a85bf1561091e178857d0c5a19143f0931322c609bc3ef8735053a1fa43d787e70d72503c27b83030c423e5c5638893048d0bc64e185a90afa18b42f58aa685a72ee42d784f8848f121c12341938b5e1914a078621154e0bc43914085810a0da41ed857d0326120c69482d30a1a069429389d313ae273c26b89d88a1b064c2be808506d20b4c1ed84831a524024585820513ad0b4e316808506d2064c2418d290afa19143f093130a1a0b4c31686450fc24c4c7e18b0b16322a9a286c62d06d2120c694857d13862e0428642d3834a18647bc4193810a0da41ed857d0c820b4c0d286190c2618348cc819304aa19243f386b90aca16a42f64565942e14762d785ec817302e44e142d38afa02141b482df07b6190416981cd03250f6e2c2878a85bf2c2c31086490fc20b7c3b98ae909be2b9216fcad70a3a270a169c2550c5a190c3f386b9161617b20c9c2c71aa5021604285b705a613dc2be83db0326159416c86410c4216bc349848b00be0b7a349c5af1b0a2f7a16fc7db1a3e1e043ac419387b6120c0c982d305be1d042be862d0c8a1f8498986211c26038468a872c87b702142db84f705b2190473f83732466068c1a882d3084e15f432487e70ee21a4c39b8bb107b616a45df47378d2615f432487e70ee202142db84f705b2190473f83732466068c1a882d3084e064c3ae873707b70f6c1cd475d8eba16a4634475d8afa19243f093131e2e1f9c3b886410b6e39fc1a88427073600340ee81d3238a47ac3c491b48d2715f432487e10efe02142db84f705b21a4a39bc05f1d35064e27b808505b20b4c0c98b31166e2cbc94f848b0fc21dfc2db857d0d2719042d787590681064e16984f7010a0b642be862d0c8a1f843bf86930e6e16dc2be86410b5e064a3acc25501b51a4e04285b709ee0b643208e7f06e648cc0d1835105a6109c2be862d0c8a1f9c3b882df16c20e6c5d583db8682075c0ee916e85bf021431684f70b5e19042db857d0c8a1f843bf82d903270b7c06dc23f046e01ec0d183db20d6126a042c2d30eba064c12a857d0c420214245805f01b642f45d840db8916017c3498b16810b0b4c213875d0326026412a857d01b61d645738bbd14e606cc0428f9e8eb3120c31686450fc24c4c7e190410f2d036e3ac80db166d1d762be82d31616109c3c2875c8f1311743b2419385a615f43c48b0b03261d743ca87978f2e122c02f8b1715c51e5e573862d1f1a2c5c07086691a2a2c523cac2d3084e09740d9918c8ebb109c71e90168327109c2be86210eba064c12e8ad909162b723c4c2d3084e15f458587858906190480b82c71c111dce0d98cca8ebb15f456d87508eb316bc5b6475781e2344a39cc5b7047d0b4e32082c7099213dc34e82d305b2040469142d38eae13dc34e84830afa0b4c07d8d1485a72c2c65d873905a51d5e27b875305b216dc2eb86ef2056184c0d286e50aae1d3c11f4753961615f425647518bd6405a07dc2f701f51d062d485af18d2122c645473d8b5216bc50b42d38e7a18843d88b1710060b4c5e1473d962e2efa39cccbb0e7a188458b87db1b961e042df8a7b0e722baa39ec621162e1f6c5748a770f021ce2169c2d31fd51ce6168835100f91cde5b6848b16c11cb682e87b08e4f18843d8883b0cce3252349c5af0b621a4c57c47238cd62a0236bc44d15be20ec36b471d890e28e238bcd8f0585) (ReplayFast.packedGroup 6 0x16c18b400f801e044c0da8200822719e430b86130c1618542db865d005e08fc0b5805b87ba0452007c613128219e42db800f047a3534017c3eb0229003e33b85b70a82451c007802f096e0ffc20780b2805f150433683cf040650c4017811525aa4aec00886df23c600d42ab871b27da22b419c85170ac61b643bd859905e100be101802f022901660a28292805f50c496a801123c600d41da82930aae4fb40a180bf0d1222b42cc840700b61b62007c5b70cee15048a383e500c619b41e780b1028207cc0178e8f1b8636bca1881690c9a056c1fa93ed0dbe00d41da82930d561c6c2ab868902de044c00780bf00b251b425541f38b6e19dc2a091470aee07cc08a86130c2a4b541a741f38a8219e433b83cf0b6e08ec1ff93ed0d120bcc37d86df23c600d402e840b008609347c081f30525060e3118182800b13340024693817630ba32ec54b0cea187a32ac47708fe1104373464fa3d648dc0eb8f348037006c5f745c98b9247aa31ac6351fa9190e2d8906e8c7b19c47968aa683cb15cc12e81c103ca3f0a252c2eb0949084e12c82128bdb15f4912418f831e02122f2c5a90afa4192109c1b304261bd488845e3a342468a2f0c75b0e661d1c2ba45cd95c62bec2e68a488aef06dc0da80328ae30b0431c82ca83b719944b18d34806f00dc03341d983b615c479381d91dad15c60f18e6483b748b477881db2361159602e807108064e8a0e8c1d11ddd15262c190f68a5b3c0c78484a91d41143613182f889f715fc2f644f98b6a258227ac5a90bc9139e12e8263133d13962f1898289af076477b44ad8b6a4aaa233c6390cb9116e02b805d1e01114e1b691f6814303fc0504333a5d619f41994451a38210248e444498afa114221dc9630b8a173a02dc05b087510fe2e98688887706541248b20826704cc87481331b3e3fe2215c5b7229110a630c86130a620a5631f8285052a00ca1fec5b7036e0dcc73f43d58b6e14cc0da854a846b186449f8234879b19b4263822c868f18fc1a343b784fa2df20b2c48f045502664d68a1901ea087c04c8165132d075632187e70d7207521d0cdef1bd90e262d88d9d20dd05fe2e2817e82ab15c40e240518a8a151c028815486f3188c3128b6886c344f423e435987fa109a159c63906b20aca1a3c27d227d0cb62f08e7a82bb04340ae913d1a090a7e17b8360838b199472440f38c7e03cc0e2829e861301dc039823a85ff1c7451342fb86020cb217ac60b0d0d0bc69b780c085a72c5c5e74047808e4522161c6650fb10ae617f89ba82f305e40c042298b5e2402102c58508a506962c283a68327122414e411d9b6a2d0a06dd1590f61021632080850326028406d811d0a5e24fc0d283630daa0a1487d84e6823b028429780db034a16dc08d8193002a10ac16140db8142036c169811c835b166c327411d832615f404280a101b62c2c3a98483040a32ec1338435035a213468980e11b0a047446842058cda375421b8d291cfa0c2206dc0a101b616140c986410afa099c165919d24321904165858503ba3c2a06dc1930afa2c2c1028b0b045219243f087e70f0e1ae406d86d6856b16bc587429582160ae2119c629154d08168598347095e2dd485a4047808e1bfa050c233052a0284042857d0c42081415a8d010a5a038465d811d0f621f8481742b5890615f442683890cee13141ba8cbb19fe03846c286a305e10816042863f014210d411982950906064c320857d076e18ac32287df25421d041b4843f0c3614cc0e482cb040a0ad214ac233032615f405082950c821a7c32487e10e4e19243f386b90b4e2c2c1db8015240e0bd40ea8c9485eb16a464587ad19090a5611981930afa19243f487af0b5e0bd48ad82950d510bd633286a8846708cc05042f1823a2d9a119c23301090a5633384fb1981081616e8204814302142be873d0141068613b898e8143028417a85f70c02199c4e194350fa10286050848305f60a52050c0a1092a0682050c0a1202e19a43338b8118a640fa14accbb154e18a43158acf171a0bc465541a19076405c2fb86010cce17ac85581a107e62b4a114d0170bee06820d4c68d091206ea0d0c6430fc22c9c39385492155036606c86cb1d81064e0d482550342064c1b48295090615f411485b7034a18642998467077a1062114cb0b04521f2c2f641a9832606841b483db0afa06a43f0830f8c8a350435242958342064c1b48753048f16dc0d2853308320ef468041a98342064c1b482290b6e0b640d4823684534564310830e8327068412384830452064c123843b0afa0a52123c193060615f432487e70fd21ae43d784ad06f22eac1238eeb10aa204c35e43418b8a2b4a187cb0b0f6108161db85a90b5e228c64a41938342004c10281930342120c11442058afa08142db82d90dde32ec14ac73d0d5908168ac8b0b0afa0d041028a3e83270684009875305b216dc37781a1023615f465d901706f22eac1db829d0c56064c4c541a9834a14cc10041a183520a5432085b71cfe1b9416c808503420c3c0d482550afa42cc25785a920c90dd621a837506570dcc1b18364852b09a40d4c641035216dc16c823f07aa3e4c3728dac835306a41878483010a1904195884d086a0a540d6c52f035a10fa14ac4350712162c34083a10a8e0dcc1ba82948657021411981a9835216dc16c823f0c82)) (q (ReplayFast.packedGroup 6 0x3b7426b8f3e8017065c2e7943712c615cc2d481c4801347140058037226a00e428a85090a22472401d8009238600f4812831f19f207f487a84a9034100ee01b91350072142401e851508ce14448128e3719f243c431f8963043e0b7422492a7087500e601b91352592002e84d91c10012470c01e90251da200e401d800b06f900ee01e90251da200e4021909b018600248e191c1067a100c02e8037226a01c41c291c5071e0e448e391cb0076473402291c902a6023c61886e90de20634706876d07760e0c45485cb1aaa02f405a91af1f4a08740ff4045806e4b1489a4043807a409484d8009238647042018043237e3b4446e80450126002e3b5876d25b61b24005822e808747141e791c100963e9476880092386033401b80432269012e91191c480870e740fc4037a38a012c8e088dd009e00dc0a480092386010c0468564809f027c01e9025009646fc022800923863b448e088dd0149012e01b8149007a4094025804f21360e549ce870d00ae027c0334057806e013c84d803d204a030c00491c3080a052403880431aa9013e03d90f5009e128c6f8404fa38201ec87a80870012470c0278ed10176015c1c2804b006e10140a480710d2651042788e0d110e0f3c213408781aa057c03a80b3082647341298d7d237901ee76880bb007a409402b804b0012470c01b8405029201c42548e97271204bc2cb870900cf05ec181825704d646ba027ced10012470c01e9025007202ec0b78066809700f48128137024500de00491c3006e100c8e04037806e471c0448087239a013c8de8147006e471c8e48009238601c401e90251da200e405d810700f61b0c3638245049e1b3438791af0116025c0b18fa521ea08748e281310a46012c8df4097828e00f4812813709fa02fc0bd8203235e0c0c132407b80ae01ea043c037238e021c044c1b51da1021e02791bd04a6051c00491c300e200f48128ed100ae00e405d807ba672041a027ced1006e471c0da80bb007a409401c91c902d247142088d0d2356041c36186cd009e3e9409b80870632080c13491ae809f01cc1304037a38a472401b8411183d010e05d8ed0806f470400491c3007a40941c2847106fa010c84d4009801200dc7d24009809e00248e24043a5ba0e52004c07b226a010c004407b801200dc7d291c5081e0f8428a8422806f01ec76880b51da2050c8df8009007a40948e088dd006e1b049b593810126028c228822f02ad013e1f091c4801347140048fa507c2103c8bf4009a38e00f4812803f001244d405b8137009e47148e4809721ea12e495c91bf089605ac84d80ef09e2022204bc009226a013c8e4803d204a04dc8e291c701f2059c14d4009a38e01e401e90251da202d48e0838f1d46002487a81350a4604848e280cf237d002676891c723820e3c75186c30ec20eac00491c9007a409425c91c5257246fc19b8138809f0eac004ced1016a470c8e291c71da2103c0048423007a409401c83cf07c20f747d291bf0726019c11f86c1026a4e0487a91970a32426a004d1c7007a40947688009083a0f7480091bf0726112c50240099da2053c00488cd11be025c8e08fa5014e013c87a414f89e2471c01e9025007246fc1c9844b23c1029605280668287380c8e24121807a409409a80c50d8204bc090814f029a47248de841504e5010e7688143238200f481280bb02e61b04363936b0e1e05f409b8fa522fa488c25c91bf11ba010a0bec40f084613c4281817d029247220b9c0bb007a409401c840f00ce0e142104143807a409487a80c50262050c7688039017605cc386870b0d8a4dd40338121019e23720b9d1c11da202ec01e9025007243d40a18131081e05f4278841f070a0e7403391bf0d824dac9c0829b0e96024c84d816708a103e60a1803d204a031484d8ed101760fbc29186f7237e0484067c4a3257102fe05f85c6814f103c27880a702e644d2053c03d204a052405b813702fa1c3414d939d02be08bc84d404f807a409401f806b0812017427880c5029e04d402791c70a2a44d405b8e3b014e30bc385820326ea04843a684a303d60f141a991aa809f00f481280c50812135425192b9237e25c43b386d2807b013c01e82d101e9033611d91c6809f47040e391c71da20e3c8e28ed124463e940278ea30d821b1c9c08791049a111407c80cd019e07cc84d424d838e471c01e84f10919071e0e3803c847f3a8c05a87108247488c7d2403d807a03d2021c451012500f68e2803d084e048c11f91c3070a46fc19c844501da0f8c7d2804307a20d5c3af936b06fa470211fc03d047d048e01e8123047f103c21141239da200f48e08461238e048c8e141f58822108a091c23b077a3e9201ed1c1007a23a401e91c707d60f747d28123238507ce3a590f4824708ec768403d879e11146db84611da246fc01e81f3238223740fa87630d923a8c0338fa5017a048c8d741f3a37e3b440f9913484770e3c19e84031c563a8a0f9c8dd017600f403391c10d861d840fa40d381ea03c40698462838f123c07a41b5871e47020b7c0a5238105ae25c8df082af11c484d414582ea071a0a0c3d5226e1624821411582ae281202dc5b7226e3e4c229805b0392174c21d834a822709ac24d405b88a603d42db8f93226e0724307857f20423a040e99030805f14a426c400f8c2616dc0078545005e) (q (ReplayFast.packedGroup 6 0x11aa097c2bf0201012e0258a0a824706cc1e341138b62013a02fc62506de0f1c3388255035e1d1c7d882368097044c4d0814f00be273409189f10096283a091c1230ada044c0aa89a08247017c4e6814f0226268432187cb26263f0c009405f829e017c0a88113134215b442089f10026084c4ef405f8226268412e815100be048c50485831ac227c41338df70d69048e08989a10c861f2c3de84e113bd044e2d4815102261a6c16c8013025e0afc4208d610ada277c5078a090c5e1374091412f825e053e2df8a0e825f04bc0a78a0e825f273400981511006201498987b7192628240ad812e829f27340a789de8227044c2b689f104c616a40a8805f0b0628242de85e70f963cc4009411393e2098c2d48157141215cc2de85e70f964c4c009811302b706bc3bb89de822716dc720811282af27c4507801302a204bc0d7826305f2277a0aac5ad02a2017c4208013009e27320a8ca0d00be05445074153803a02120a8c5a91015053e17590368293082406c838f1da6074475f40d18a7203420a3d0910cfa1dd20a2c08508a6387400e84910b1504fe09f8e12809718c402541438aba051209cc15b02b900962978024826f16cc1ec41318a6e0b9a097c52f0a9100161dc8004824716a42534121887a0ec207ec5730b21037607e80dc80fb16cc03e41118b62334a083c491094103e62d883ac81e7424433e889081df188431e4083886a344c2478e9125ce11ea021c5a91bd5010602180ef171203cc5ac808315ba270c4f38d61166e066c0208b8a8087020c56e89c3170e15cc4f384e10f7a010a079cadd138603cc5c38573041e279a079c0ef171203cc2bf800b16c503ce4e18add010603bc5c485830606099c12e86671bee0e22041c083138503be56e89c30b5a05445c540d586be2032041c5bf171501fe1d985ab023245346e39409028e1cbc39487310f761e4c9e08705255212c457f813d0c0610c421981ef03e2020c03f859d081a4d9a067c1d70011033650d85e5142d02ee828865720d902de13184fa813b1894009408782e225fa009c087017e271405b8013013902de05f89c7138a021c1e784cd06da16d405b8e7f0176033406789bd0f5a0b444df40cf886e12f40578f6d1d0d033605f89c5138e18a46ef87df2542133c7f589c2817f18dc0438493086a271c41180bf137216bc0bc89b7019a2704317817f099e392a066c5830c6a14bc32c92f10ce61a6c1b9836305320b0205fc0df010d02f61318866810f021c05e82b90222271406680ee817b002c05e89b90b5e271c332880b1389021e05e89b901aa26dc2d7908b138e021c05f81551381021e05e89b90b5e021a05fc0cf017e422c4e386651ac213442db89c3133616fc1c440ef81de0fdc4e040ef817a26e42d7908b038a271a06ac00b017d033e05f80cd8afe033205fc9c50afa271c4e28629017a26e42d78665164d02f605e800b017d02f605f80bd2116271c08891570d3215b42c189c10b8a033c21f84ac819f271c33280150712266a066c9b70017162400540bd938e270c2d480bf211619944c080bd137e15a44da89c70b7e16a433289b320fa372c4d8856d108102f64e389c30b7e16d433284cb092e455c2b685830ba6390c1c480bd1ccd02fe1e789bb138e19944e28629016e26dc05d8e250fc212d44e140bd802a266a04ec57d0bd626e44df85af0c4202746e54013937216bc00989b7138e15ec6c2409d937216bc04e89b70af6122c3a8409d8b7610e404e89c08177120c11582b8816f26e405b8e23138218ac05d81d5138502ee71189c10c5602dc32287eb0eb6120c0fb84ef099610744e38e45099e33f41ae89b502da38a205bc57b0ade26dc71189c0816703a40c140a78d9e2902052c04d1801028e3178fd0813f02ac2ed40978b661f62049ca1923aa265a047c63f2235010630285f10081023631186251665022e2d4833e811307040044087936a26cc845866b0ce21d6c0c889c680f70b541e040678c56163c2ad40578afa015a02ec4cb1ccd015e2248d410fd61d6c6e4404f8c4a0582025c25905c63f42022c5a90b622c72021c7cb0c8501062d681ed04ea129201ec03d119a0944020803d068e0fe40108043036e10a41534043807a09a4466404180ee000c03c804103ce215a020c0ab007a0fe42ec403d80420e140cf803d0a9e110c145845b008201d403b807300f2000c7e58f0b2402498c92e910b016a476c201876b27424b6c3be90bf056249140a68e5a808300f42978021033e110c0808c6f04fe08141d2403d9b12008602083db0e32002c04280210c760c8c29783f908720d7c08d86750086110401e82050ac24f7c1d4826908da03cc180804512ee0b241a29244808b0b1c15540438532256a020c719010a002c02080450ba6010a022c03d04d1010e02180451e8607748d3404583c6077c7654043a47a3bec0f09192807b002c38c913721ee14bc0e4808500821822010c07700e600842db83068043000c039807704d20084458403b802a1ce201cc00904b61552005c4990db64b8c31b869b001646a408582c080171b6c33d849925c6455c0058175074e00e413f847f05523692005c6db0cf618dc0c0849922ae00e471b85471abe12648ab800b00730e9c1b381f50751002e6b4843d0db61a6c24c83a706ce0fe48ab826b0c6e06041bc800a806f) (ReplayFast.packedGroup 6 0xc5a008c0110cee0cc4007866d0b6e006c1e5858b03550046019848f0cee0cc4309800f0cda006c001863f086a153c080801120ea38142408417055215aa008c101051600442ab82a505461d3c35586d9076a090c01f8d1d27c20f5411182010386065401a403f8202004415186d90aae1d3c1da8243054a1aac038866d05161a2c06182cb062601649dd93c30d4e101416d871a806719dc007866d000610d42318faf086a040430987008037000c21a849300360db401986730c2619b43ba8faf0e0100ce2db801b0926000c00a89390a7a14d41ba401b8926000c31f8015086a3e9c39d8cff0d0219f433b86591272006c015c53b008d000e30d827d000624fc015849301e233fa015c0030c3616dc2a5803f0a8a24fc2b681af00660b44015827d04da10d407d80f1025a33fc2348483073e025402686490fc24c4c043404d884e04cc5578ac915a23f94560403f8c3624fc13e80f11a0100ce001827d04f601340788198800709f430b800300e60caa001c03304fa1d5c032827d04f6185c00a85b706560da48a480030a8200fc2a68c89109a2172032c4611d3e09ec13e8033050e186c31f802b002a11841e186170906124c21585b7035e0cac00183c9061236ec1e38255121a24246a88904809b005421a85b901220a340269148805700ac019c61b127d00ae13e8617006600ac19582d08057062c2db8617002a00ac280808d0c2100ce05481850c2e005401584c91a4500ae21a802b091e142c459402b8cf60054015828506120c9c0c3402b8cfa19ec30b8015005608e414f806506e100ae0158139031100ae13e827b064a061c019802b04fa185c195867d064a3e9c165408d821a0ab41508278810f0a0c0094077810a062c165865f001244b40e98eaa80bb3744010404988e6340a017c1a50b0a388c1df835f06d604c496c8423075100661bb91b91d0e1192003c1cd0695000608f887d0d364c4431b86590002038402480070a8233fc2e7811524560704062400781c21a6c31b86590ada4c44017800704aa00642e794370b5216f42f387cb0f9a1edc649808d01b5001e01780e1000e006684880e319fd001e0438049005e01dc98885cf022a48ac34d86370cb223f400a931103821b64003832f2682110406b861f0a720312003c0150dce4b2400c8007012a089402e408780ee005434d8637005e01249888df90b9e004c91481c10db216dc76f81091a4501de01780e1262201dc2e7895300260794914407799fe3ccc6c6402f80ee09a403b85b7005e106447e831100924c4401680310d5e043c2e980b11b86040c725811512c610ec2e485e30d0a074c148402f8c6e37e484585cf0b6e0c1c0f4802f286d01de01d8637262201dc0f480871bf2254c00981b3044e1cbc7e19228810f01dc02488fd262203848f4831f0dce4d04025809d02e2056c0a440778092038434d86370cb24c4409d831f029a04a43738013009601dc043412981c218dc0948441026a33fa0a6c61d01ae42ba09dc6371bf204a64a98115002601de0d9825d1efa3e62024d3110399000698881cd0001001e9ad8095002a1b72000c69b0c6e1964988814d02761a2c00080070a7e0124857815f08f9012602494310c6e1a6c32c84410a8201dc16c935a80ef4c4447e863702761a2c34d8d3900ee1b9c9a0832e80ef4c4431b813b08fe13fc196804a800f00049888637027601dc00390af0c3201dc47e831b0d161a6c1348d230b6e0426071854a800f01cc988863702761a2c34d8019088246a404a935b08ee04242dc8241000e36a40254001a62223f431b813b0d1600040ae8321063605842db823d1cf242bc094843d09ca05c46f885f882c309a40004129a15e10f4094817109c9057698888fd10c618dc20d869b0cb214ec0ae857704d1057622090c480034c4431b813b0d161a6c32c80770a7e05840ae847f08ee1874000415d8d3618dc32c9311027615040b1871f215e0ddc0ae41638d364c4400a846f065d058631b88fd2622058432a415d809605742724161863a1402000c6370d36196498888fd02761a2c39585410882000418f8475021e1b9c9a080b1065e0b642ac81fb00a617646d481bb0b9a4124103903882bf035c395415d8d6617bc0de415b8bea260a0a6c637262204ec736902d204e052e1c7804a827701d407a41358a720cd208fc69b1c29031e1f48426818b167c2e88393071e4742060c25d043102d6a0489e680f30a7c358407782763f742ee4075886a336a034c77713cd00fe934828b00ea01dc0398079224e48347eb803f21ae0aa415291f124ea43f40ca814d00d241c406281350576047c2e086f727a2027c2a7829680d349a401f90d705521d24899403f80e63f5c03b920d00ea449c013926905161df43748b25007e41c403482a324ea43f41258d4f289a4692034c075224e1df437486cd164a052c0638079251a01cc7eb8077241a01a401491f1049244cc3eb82031e7e030405a837b075e4f0a01fc28b00ea449c3be86e9018e01e494680731fae01dc9069269026a00fc6ad90fd054647c4289833d251501462a28c6f0c7e01441a4803281a7127c34c85890cb215c4330401d86da3a7c00e804d01a502764f5809d13de199417681570afe002c025415793de27b40a789ea82ab17f46ef415186aa012a0a7c4ed0c5215f46bd40d381a6)))) (q (q (ReplayFast.packedGroup 6 0x48ea01ec4f9010900660238a19148216ac33380130c4a1ec43ed87cb0f021eec5228691209a17a42b6801907561a5466f85a10b3a0d441038527236626b200cca410cce00e451b80471432004c312803d00b210dc2628cd90982133c11484830031016601c8a37008e28645208a2f1fca2912023ca410b5200f426686670026189474f801d0f6219c407084910f961ccc0258289034e06bc70e8a3c807f0f1c26e8dcb0f96077c2f4403d948216a4009821f1c8e055a01cc03f0072026401c89ad007e011c05389971432290433380130c4a086c1684039807e011c053803d007227fc02c84c90b6e3e84815855680b3006c0238a2f007e28644cb8a410026216410f807f02ad011e261866d007227fc34e804705b2348a023cd83007e024c4d68a19132e004c3128a410b56199c33887071a421e0435d813d144a038421b80c906a201f201fc157022e00fc4d68a410b5a391c009403f822e132c01c89ff05b216e401f80f50dde00e44ff8997145e04647d083e51a5500fe2dc803913fe0b644cb869d0652481c1f28a2f0232088a01ec03d25ee00fa01ec1af007a004a01fc013148216a431282c3148900f63bb809c807329140ab82e1002600e450c89970a1a373498681af147a1d549898e1d22aa289201cc5af0026189405e40359be20efc1ad401b803600d46ef801b0c52218201ac7e1006a00e43f08035138500e63f0873f07ae240a01ac73f006a233c1eb890a806b006c038806f0fc611e200dc035106600e400d881a807300f401c8012807b06cc00940398c4a097c035806f0422180402c401b807e01b4038806b00c6257c44f801b129e1e943ce8707010d006e01e804700c625ac34c80390035018e023884b007e01943e28747006a01b4037807300c62442039c03f007a1a641cc80650f861e6c03987b500da01c425985f30b521fc2032c03d0d3200fc038806f00ca1684039c06d00e225543d284b1128a133c00182ce80cb1e743a3803500da01bc032808312390196038806f0b41006e264801a808f019444f8893007e011c442406580ca2182023c0710a0d00fe01f890b007e227c01f803d00e601dc4b58d2701c2011a03bc03f00da01ac4a780770e8a1c14043cccf119d01de01f807680e700fc03987f50dfa4f0403b4073806a249a01fc07100de01cc0328893007e021a032c06d00e201bc03287f50e061bf43dd93c10b42020e687890280cb00d4036806f11de24742d4806480e701cc0414087806a01b403788711a1e21ca039c07100de16843e28747010e00d4039408780e201bc2d087c50e8e01b4687809c810700d401e80f712c9011e02388ce80ef0f5c467407391de0f5c45c40658da222e2031cd0f11f50166035806f022216c4958403987ca018a01ac0350072013624b8000807322644ba80391296232c2d4866700da01ac35d40399132013445789750b520854036807100d601bc4658907243a1d0c37987810f7600e410b85670b45013610a80350d3a01b403882d90dde2564026879b00b212c44a584cf09920bd4041404d92ea01c403787c30099016644c806d00d61c1466788ca809b16844bd4035806a01344bd8035109601344ac806d00e233a4269897500e21412026c001108a0134249883e809b0854000848300da01c403787a518ee1e641a887bb009a270c46785a50ff62142026c07100da1e943ce874707ae20aa023ccf507ad00d601e8001006a242c3328047009a124c47b404d916a01b403586bb10e1011e2d885af114a0f344794035808e004c036806b00de0f5c3a187450f021c146678af50da216c401a4047800201c4037804707ae1d0c3dd8493128a16844a740478002124c45f403f9a5a1d0a01ec8cb0c4a25ec332807100de1ff44ba403986a201c409b836d127500d643d83cd10c900ce00994090139009e05a8012804b166c025401b802a348a008c3690021005e01380f08023006c2488001002203b400182c70665004619d80170ed206bc07080ed0cfa000c21a82d1092234a400881f7002a09541de801b00020b1c1d3856d0a76187c17b86271976157c01292df08460b1450c86210c8a1f84989802b01de0472015c2891755009617d9079058a033450c401b8676124469480ed0cfa000c16881f70b860bdc2af82c9031613dc053865f229d005e076867d0006005c2e18003020e03b434081f706760ef4183872105a201dc00bc1f7048d0046248932c8007004401580170b6e005429a800302160cac00d4003802a000c0088939004a14cc21a8e990c7e3b7c019845d1a46072418a82bc806700ac00b85b70037006c73f40178006004449c853d05a214ec0db802b0a6214cc0198e9f015e00d496c841f002d00d631f80dd076d00ce012801b0596000c0088939086a3a642db863f0e923b7c22f830d1b120af200bc017009500ae21a863f1a021244015874908f900ae68081f70006004449c85330b6e005402340258006004449c85330b6e005401281f71a0200ac01e40258006004449c85310a6610d474c801b002a009426484cd00660ff414a40338b6e02ac29a841f0a7a06b2012c011002a000c21a8e99127214cc29885b700360ff401282951f421532012c003086a004474c89390a6614c400d858b07fa0a540128dd50aa624d404f8038802300cc247801b00060044007803f077a) (ReplayFast.packedGroup 6 0x160403040638096001c2bd801d035e122415c8061a44a274200ec00700da1c7c00e82d106e61d5a00ec06d003a0184031406d8c820b1c27b801d000e012c05a842700da15042cd406d884e15f4933401d800e1904025836d099a15f474f801d0ed2116416381011d32162c03b4063800e06bc009857d0c921f849898e3300c60fec1108aa680d3012c244868305a5001e04280071c3a147c2294007810a16d42be8641009639fc1a8800700d201b433384890c9212d43f0406d809615f432080850b6a39fc1a8800700d2199c310806d05da2f3a036c04b0afa190404285b51cfe0d4400384f300d313dc042857d13863eac32287e1262601a45e58cad1f862c440078099143e1eb49798005099e360431d828e80d315f47d586450fbe1cd43f387710fc21e1c244829d14ee09bc22684550bda10bc21680eb073606c40e9801a800f15f4320858b17c6063c2938069138619143f387df0f721cd4003806d053a29dc5698acd0c664c043478e4480db2f2c654868d0c65001e320858b0ba606a400340698afa2f8c2874065898e0012031c5fd0c5218b41418b3c80c31884025848b0d2e26a450986650c5237a404b405f8cae041201cc2e100bd00160588061002627dc00280630072034c02586250afe32ec3f9406380d200843f0862100c613a455f406380c6008403287e10c4213a464d40658afa02e40028eeb00ca120c24481af0096021401e8e550c321834298871480d3018427b4063802601a403683b9246208d42be8ec9090619243f386b9146228b42df84f4803f15f40a98e9301fd001603089f7002628a44c78a3102ee1894332806300f6007c00280a6803f1894332806318462bc40378ef31732000c60840058b5e16a4170801f01160f0458d8005190d022e2be8cb880f705dc03d85a70b52308413882e101421adc0d791ad145501ee312866509d501be171866502ee01ec759406180de02bc00c806100421f8473b84e880df02f403780af003228c4332806100421f847ec808b015501be03780af003228c433280610042503c73b800f017e342c5b540bf815e0064037800f00db02140d78a310c5215f4036406f80de02bc73b8061003200843f084e91965022e057801900d328c4314857d00da06bc034808480df02f427880af003228c4332857d017e012c245808b01f201bc0308003134d02fe057801900c200843f08e77006a13a42d885af00c202fc0018b04817f02bc0378018817b02bc00c80b9946218a4332857d17562a9a057c0af0026027450e898f197609c42ea80b18b5228b2057cc8900c302bc0308b8317aa39dc0588b1b0b623f0c97b82c3146102c651880af00c202c464385af0b6e2e0c5ea826f1cee199416187db25ee1edc35c8283035e32e46498a3d1f2615b416b40b1815e01845608b83000a02c4518400581c203a40028c9c81631994057806117aa2e0c1188cb880c3004c51886290cca01842be80b880c301840588a31001e15f43148665154e16a40374061816228c431486650afa02e41dc84cd000a0db4918823501c2118c2418b270b52004c0308bd2817302140d78aa70b5e2dac9128bba816b16dc1e985d6816315f45188665134e16c40578e77111502be5188001092621f40258483017e263c50e89d304ee09bc332916307e61a84397873106a2169c3dc878d0ff6113c51586030af2171431940ab9f1e326a033c52b00cd02a650f88550025029e1708662814b070404486572061028686185e11011027e2be84871de602e2047c2dd011d024631087b10cde199c04889c2813312246c540958b6216a4579408d97561ec203fcbab0eee0b7a02cc2e900b205647da40799d3e02940344045808a121c0df40698b6a387426680a106da01e202ec069002501465d58e330dd9011e2d881228083403c3038c0e806f011c01b400f8996003c7d0403580421f842be86210f6236148904021804200d42be8649090605940a981af0042000c2be8d4100822b8415a80868083377c2c68ddf0bee18840468d92806b0084001857d0c92120c6a08035163e054c2d881af010e010201ac57d0c92122c01a8021000615f432484831bbe17dc6a086210456054c0178c6b035e2c0404a8b66806b15f418740219bbe18ac2be8d41147e15f43248d41095e00d400a80210afa192424185b70a5e00f41df80d50a9a15da01ac57d1a823ee42be8ddf0bee00846a0862100fe347a010c0210afa19246a082fe804315f432484831bbe18ac6a0809f095e28fc01a85850a5e0694010836b00ba04c4082854300a100d62be8d411bbe18ac3248a3f095e127451880991332046424180f512c600d47f7409f813215f46a08ddf0c56192451f82d90d3a17ec257849d1462120c3108a43133216a426d830b099e286c9578e58813319040ab4095811a025a049cf6d06c902462be8086811b4bdca0781550505021e07785f70c024ee200dc01b0a35020e1cb924c80ff09741318af680fb43fc8fa82cd241d01de92984e324b900fe2d78625007d01ce0d980c080e309748bd406f99662afc7798c9a80db19143f0931300de0a2435f806c80df19143f093130eee2a040328c1080db15f432287e126261ddc61084df180d01ae2b9864280cb03a414483051b31018e2d881771c4d016617484bb0416460a023c04703ae078c8f840478dc6)) (q (ReplayFast.packedGroup 6 0x120c00985a90b5e00f409f80f500ca0afc89b80110396012c648403d801e004c0008483007a01946ee878f0e660a240d78041801e001400086570e32016a01ec00f000a0afc5df401d801e00042418041002500460078005057e1342002c00f0d3618dc32d887d000a003c01e80030022007400986250002120c34d80070152173c4b1887d003e10ec1c487a9134a04040e284d305b2348c2d78065142100f6007887d00b2004c074805f001e000c4b18001092e02a400e85cf0d3618dc32d856d0022004c3128483020201743d4897f09a616dc74480650f06262c01e808280bf003c001805912c6000424b80a9003a173c00980e90d3618dc32d856d0022120c0a8898b0b6a040402e87a912fe134c02f4059801e1a6c31b865b000b000400180f50906001405d40338102003a002c005001e000428a8592800b003c040800f0d36014c00282fb033a0b6413482ee800b10940078427000a0f9c097822d108218e41ee83eb018e014c2089345019609a4007856d0026189400185410a7201640738bdd14a2294c2d481c50b2a293a00ec595001d001600e8005084e16d41ac401d80a6109c1ef8065003a4b0c019400580a6109c1f68e9d2586032c01980048037006c2208be0807b16bc3d8876f0f9600f40ee851c809715cc0524045801e010c42080030d360c343b28d39063a01a4025922b003e01144b1404b813a003c02187651082000c07a8e8900c60c340348067001e000c00084830026007c12e8e8120ee26940ee85df009501a643e800e80cf065c0d190471cde40f481981e1059a40647f6871f1612049a031c143032d013e915895306fe013c0094043801e21f400180f500861a2a019c03300dd018600b925680bf019474440338a5a00d4019405d8c4a01c202bcf07249e00d492c405183661c94039404d84ce139c03e809c8067496c88284a924a9005e93380331e09000e00786370926000c03a84930002000c16081468007003c0bc849301be000c168842700d9000e0078493009a0efc001800104ce037c31f843506e60d8c29c8541222a0d0c1b28063002e051a026c00f092618fc21a865901e619cc33e8fa72372005c1ba404b808217fc3bc40079bca001a022c32f05b2254c12e921f05d60272003c04d000d010e00380010202007c02f403d8736012a01ac38b009500ce1c8804a805f0e4c025402b871a012a013c38700950086242804a803f15fc025401d894604aa00dc4a32651001625f8004803310f4002401181ea076a003c007043d003e00c8007801e001c00180070022022c0038dd50cda003c38f93330125004600d8011001e015c0088079000d006e65d800f00421f8498980070afa022c0d78233003e1afc0154011801e000c003400f800e0074008800f17c6001c00e81f7010a06bc5858032801f001c00e81f7006a0212003c013004e006c007802f0b6e001c0d7857d0b52021a017c5b7000e06bc2be8fab138619143f09313244a0a245e580e914ed001e08d8006801f009c00d800f005e010c297803c8087001c4e181af0afa0114043402f8cce006c2978027001e15f42d4814f005e00f601e80358886067c1fc402f8c821be480b401b8036003c2be8621005e0c3c3f084e9159a027c65f401ba2b2009c007857d005e0c3c3f085211386006c4f38bdb1bf6330200dc57d061e1f7c39a8be3090e3abc77980eb01ca29dc56683411c66070413781b100ce006a019c57d154e021c2f5402f8afa0c3c3f387b90ba61a34013857d0c8203d416390590b9e50dc4b185252455009e00780210fc24c4c2be8033008600d42418099090e012c02e89e7004e00bc1409155088e2b147268ac6808700843f08033262618842748c17286e502201ac0210fc200cc2be8621053a00d48ac8e510f6100d601087e10066376c0a7943680674564310808c803f02140d7807e801f00d40b2801f001e3ee401a862100661f8498987b10c02199c5948fcf0bd500ce2be8021061e19143248e230bee01a2007c035001e13dc01087e10afa01dc01a800f09ee00843f0931300a2007c3108e511756010c0748032808713a465640358afa02140d78035008600843f0931300c2115c8ac807f0801018601a84c30cda01847d0804300421f9c35c8085035e007c03d85af092a012c05b8c65034e3182030c01f1fc6010c01087e1010a06bc0484043806a130c33684f71f42021499984f70242018201ac085035e007c65d8035008616bc0478deb1679023e2d7808e80872f0c0218c94811f15f4077407b80421f849899122806b00843f0801f0c4200d42748c94806b16bc01a40579fc600d200fc0570afa35043f093131b0a02545d59111003e0d342d4855080af015c0078085035e15f46a087e1262601fc6c240578afa18a43328aa70afa35043f5875b0fc21cfc9898bab0b5201ec02b808f003e15d44fa408f85be059460b40578afa35043f5875b0b5201ec5d585b70fc24c4c314819301d24554025802b0fa20b7c5fa8e23035e09b400a87170c8213dc047805680a307dc028408b8c820512028c0030039007e3bb81af003e0212022c04500a101ee5698a8703222a6203bc6210f623614895406fa4a2492c254910280db36a41d1804a80c718fc883861e80c3001c025858100c6018400981af053a48944c14061802600740258007035e) (q (ReplayFast.packedGroup 5 0x6003800d001601c4007805300be0064006800b00e2003c034846d004600246a9800103ae150400b401980c601f200bd213006a4842007c003006601e40058483003e005c91580a90202017c009807b04c6486443c8de3004a00444c9804f0112003c0e5401780f203d400f9057002239c402f903b039a033a005c07900fe002c015802900e619cc01980670006363c01181c90032005c96180630035002e01480730cfe19ec041800b0086009a005cd890015009e01380730cf600a433f80830a8201fc005401b80360132015c02b005a019c0e78360805700ac014402d80520434015c07f039900a603c8029004f009c02b402980be020c2a08d52804f009c780802f2491009e013814b1dfd003e018802d00520f542bb800f0b7200ec00a83f10d0d005e0458041002e01b401b81d90056021a036c0170116010403685410109022e00b8031005a00a42bb805f0109005e03690430b6a05d40cf8011002e01b482185b502ea017c2b680810dc20e82043c14b1e71021632780d9029606e2000c00104190136000804c801f05040074083a5c6003a040c00109cd01fe31a800e80fb0acc007407b80022e9203cc09b001d01de0008e5280eb00048ad40739b42003a038c499001d01be329800e80d318e400740678c6e003a032c00113e9018e00082fc80bf0004135405d8002062a02dc00113e50166000898680a300044fc404b800227f2023c0011401011600089fa8087161c00740418002099a01fc657001d00f6000899e804b1944007401da2ae003a00bc0150017000438b4007801e002c003926524ae052c78240078002000c00390510026381c7048ba500c215b401e87f28023160c00740079c16495c00b8025015a003c32580d0800b002c0074001801e001c0018005057e004c31289d1000228442d7801d0fb21a843db804b1446324c2db80111441000600785b5000a0afc003800313a2004c312800100ca19a408989a5008206bc78b87330ce216a45114001801e000400286570089001e8ac8006803b00743338013000650dc4d58051132900760078005000603d433380010cae16dc0089437147615cc6a14007801e001415f80010cae004c001801d000e03a4021803f0b6e00440e6922b131613944c9857323da109c1ce8545286e149c2de80fc807f010c009803f008e027201fc9a3013a004c01f90b11355010e00e80430097003c0018005057e013a021c01d0086004c02081af078e0272021c003002600f62d49434803b003c00282bf003a16c42d4803d15d2003c2d38001000a195c0098483027e2c2c0328044807b003c00280030002195c02185a71d12) (ReplayFast.packedGroup 4 0x1600440098001008a28fc131809d00060e0432340038006173a000c0170006004c007806501d2002c0048007000a153c07a8001001a171402340018006000403280e900420054028868b095a016c2d781510165005e02c800f801e266400c8dcc801f004c312800b0ada098c0078a4301420272007c5a9001d001e00b89af0026005c0d985b1000e004c39782830c023482003c6b9000e290a00bc5c5002e0204051801985c2027200bc00b0ada171433280130c4a0e2401e40018002002a007c6670b7a1f3a006c5d320e5002e00e800d001616a4521400b8006002c006908b04c644ac03a8fba801b000c332800b2116001400f87f30dc2002c00680030026288c51a800f01ea0174a1b8077202a0b940028020801f00542db866500720272006c0030cca422c2df85a9000a007c85c400b80260274001807b1c8e16a4025400180de0002004c03f0001001e2de806a800300cc003810100020024006800f002e0abc297800f0092002a00bc00f00d204942b5400d8002001c0048011001e01a402a82b68013002c00480711a1100260008011001601c40304007801601c4003806100220002003c05300c5000600180f50002002c03880031ce210ec7868d09000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35787 : (runProg 6 (evenMask 217) (s35787,get4 s35787 0) p35787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4101 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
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
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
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
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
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
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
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
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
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
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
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
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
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
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h30 h40 h46 h56 h64 h68 h72 h76 h78 h84 h87 h90 h93 h99 h107 h114 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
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
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s35787 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,Z7069,(R u1 Z4 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z4837 u12 12) u76 76) u127 127),(R Z7650 u28 28),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z1977,(R Z5527 u93 93),Z1977,Z1977⟩,⟨(R u57 Z2944 57),(R Z6536 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z264,(R Z4084 u78 78),Z7182,Z264⟩,⟨Z1296,(R (R Z4971 u78 78) u93 93),(R Z7810 u40 40),Z1296⟩,⟨(R u107 (R Z2241 u99 99) 107),Z5715,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R u126 Z3207 126),(R Z6746 u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R Z4405 u93 93) u117 117),Z7347,(R (R Z515 u12 12) u43 43)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5257 u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2484,(R Z6016 u68 68),Z2484,Z2484⟩,⟨Z3454,(R (R (R Z6841 u28 28) u68 68) u99 99),Z3454,Z3454⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R (R Z4735 u12 12) u76 76) u78 78) u90 90),Z7510,(R Z783 u12 12)⟩,⟨(R Z1790 u43 43),(R (R Z5393 u90 90) u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u20 Z2686 20),Z6284,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3675,(R Z6927 u40 40),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z3986 u12 12) u76 76) u90 90),Z7093,(R u65 Z25 65)⟩,⟨Z1107,(R (R Z4863 u12 12) u76 76),Z7706,Z1107⟩,⟨(R (R Z2079 u72 72) u120 120),(R (R Z5562 u93 93) u117 117),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6604 u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4120 u78 78) u127 127),(R Z7222 u40 40),(R u7 Z306 7)⟩,⟨Z1370,(R Z4992 u78 78),Z1370,Z1370⟩,⟨(R Z2294 u76 76),Z5769,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3317,(R (R Z6769 u28 28) u68 68),Z3317,Z3317⟩⟩,⟨⟨Z621,Z4462,Z7385,Z621⟩,⟨Z1649,(R Z5303 u117 117),Z1649,Z1649⟩,⟨Z2504,Z6080,Z2504,Z2504⟩,⟨Z3524,(R (R Z6863 u68 68) u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4772 u12 12) u76 76),(R (R Z7547 u40 40) u99 99),(R u65 Z843 65)⟩,⟨Z1861,(R Z5429 u93 93),Z1861,Z1861⟩,⟨Z2743,Z6356,Z2743,Z2743⟩,⟨Z3752,Z6955,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4012 u12 12) u76 76),Z7122,(R u1 Z41 1)⟩,⟨(R u7 Z1132 7),(R (R (R Z4899 u12 12) u76 76) u117 117),(R Z7735 u28 28),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5604 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3071,(R Z6688 u40 40),Z3071,Z3071⟩⟩,⟨⟨Z387,(R Z4284 u90 90),(R Z7258 u99 99),Z387⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5034 u78 78),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2346,(R (R Z5849 u117 117) u127 127),Z2346,Z2346⟩,⟨Z3351,(R (R Z6799 u68 68) u99 99),Z3351,Z3351⟩⟩,⟨⟨Z705,Z4562,Z7421,Z705⟩,⟨(R u1 Z1675 1),(R (R Z5328 u90 90) u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u114 Z2602 114),Z6160,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3593,(R Z6880 u68 68),Z3593,Z3593⟩⟩,⟨⟨(R u20 Z926 20),(R (R (R Z4794 u12 12) u76 76) u90 90),(R (R Z7590 u28 28) u99 99),(R u20 Z926 20)⟩,⟨Z1899,Z5462,Z1899,Z1899⟩,⟨(R u56 Z2828 56),(R Z6432 u40 40),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3806,(R Z6992 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4047 u12 12) u76 76) u127 127),Z7148,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z1199 20),(R (R Z4947 u78 78) u90 90),(R (R Z7754 u28 28) u40 40),(R u20 Z1199 20)⟩,⟨Z2177,(R Z5646 u127 127),Z2177,Z2177⟩,⟨(R Z3123 u122 122),(R Z6725 u68 68),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z440,Z4344,Z7298,Z440⟩,⟨Z1557,(R (R Z5207 u90 90) u127 127),Z1557,Z1557⟩,⟨(R Z2427 u43 43),(R Z5960 u68 68),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3412,(R Z6817 u68 68),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z745 71),(R Z4648 u127 127),Z7477,(R u71 Z745 71)⟩,⟨Z1743,(R Z5352 u90 90),Z1743,Z1743⟩,⟨(R Z2660 u99 99),Z6224,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3633,Z6898,Z3633,Z3633⟩⟩,⟨⟨(R u20 Z986 20),(R (R (R Z4815 u12 12) u76 76) u93 93),(R Z7616 u99 99),(R u20 Z986 20)⟩,⟨Z1954,(R Z5499 u117 117),Z1954,Z1954⟩,⟨(R u56 Z2885 56),Z6492,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3859,(R Z7046 u99 99),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3886,Z7073,(R u1 Z12 1)⟩,⟨Z1080,(R (R Z4844 u12 12) u76 76),(R Z7673 u40 40),Z1080⟩,⟨(R u7 Z1995 7),(R Z5535 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2948 57),(R (R Z6551 u28 28) u40 40),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z269,(R Z4093 u78 78),Z7191,Z269⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z4977 u78 78) u93 93),(R (R Z7826 u40 40) u99 99),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2256,(R Z5731 u127 127),Z2256,Z2256⟩,⟨Z3228,(R Z6750 u68 68),Z3228,Z3228⟩⟩,⟨⟨(R u107 Z532 107),(R Z4416 u93 93),(R Z7358 u28 28),(R u107 Z532 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5263,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2489,Z6032,Z2489,Z2489⟩,⟨Z3469,(R (R Z6845 u28 28) u68 68),Z3469,Z3469⟩⟩,⟨⟨(R (R Z809 u72 72) u76 76),(R (R (R Z4739 u12 12) u76 76) u78 78),(R Z7515 u99 99),(R (R Z809 u72 72) u76 76)⟩,⟨Z1821,(R Z5401 u90 90),Z1821,Z1821⟩,⟨(R u114 Z2706 114),Z6300,(R u114 Z2706 114),(R u114 Z2706 114)⟩,⟨Z3710,Z6934,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z3994 u12 12) u76 76) u93 93),Z7101,(R u65 Z29 65)⟩,⟨Z1114,(R (R Z4876 u12 12) u76 76),(R (R Z7713 u40 40) u99 99),Z1114⟩,⟨Z2083,(R (R Z5568 u93 93) u117 117),Z2083,Z2083⟩,⟨(R u57 Z3019 57),(R Z6632 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4224,Z7232,(R u71 Z324 71)⟩,⟨Z1375,(R Z5002 u78 78),Z1375,Z1375⟩,⟨Z2310,(R Z5779 u117 117),Z2310,Z2310⟩,⟨Z3321,(R Z6775 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R Z647 u78 78),(R Z4468 u127 127),Z7397,(R Z647 u78 78)⟩,⟨Z1653,(R (R Z5309 u117 117) u127 127),Z1653,Z1653⟩,⟨(R u57 Z2518 57),Z6104,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,(R (R Z6868 u68 68) u99 99),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4777 u12 12) u76 76),Z7567,(R u65 Z854 65)⟩,⟨(R (R Z1869 u68 68) u99 99),Z5436,(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6376 u99 99),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3758,Z6965,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4022 u12 12) u76 76),Z7127,(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),(R Z4925 u78 78),(R (R Z7741 u28 28) u99 99),(R u7 Z1141 7)⟩,⟨Z2145,Z5612,Z2145,Z2145⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6713 u68 68),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4306 u90 90),Z7268,(R u1 Z404 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5040 u78 78),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2386 126),(R (R Z5871 u117 117) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3359,(R Z6804 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z714 7),Z4582,Z7438,(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),(R (R Z5333 u90 90) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6176,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3608,Z6886,Z3608,Z3608⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R (R Z4799 u12 12) u76 76) u93 93),(R Z7594 u28 28),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z1921 u117 117),Z5468,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2836,Z6448,Z2836,Z2836⟩,⟨Z3826,(R Z6997 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4060 u78 78) u90 90),(R Z7154 u99 99),Z194⟩,⟨(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R Z4953 u78 78),(R Z7764 u28 28),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120)⟩,⟨(R Z2187 u122 122),(R Z5659 u117 117),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6733 u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z459,Z4362,(R Z7302 u40 40),Z459⟩,⟨Z1565,(R Z5218 u117 117),Z1565,Z1565⟩,⟨(R u107 Z2434 107),(R Z5976 u68 68),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3424,(R Z6823 u68 68),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z751 71),Z4666,(R Z7491 u28 28),(R u71 Z751 71)⟩,⟨(R u114 Z1752 114),(R Z5363 u90 90),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R Z2664 u99 99),Z6244,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3645,Z6906,Z3645,Z3645⟩⟩,⟨⟨Z1023,(R (R (R Z4821 u12 12) u76 76) u93 93),Z7621,Z1023⟩,⟨Z1962,(R Z5509 u93 93),Z1962,Z1962⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),(R Z6508 u99 99),(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,⟨Z3863,Z7055,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3966,(R Z7077 u40 40),(R u1 Z17 1)⟩,⟨(R Z1097 u30 30),(R (R Z4849 u12 12) u76 76),(R Z7689 u28 28),(R Z1097 u30 30)⟩,⟨(R u71 Z2012 71),(R Z5543 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2957 121),Z6572,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z292,(R Z4104 u78 78),Z7199,Z292⟩,⟨Z1358,(R Z4981 u78 78),Z7851,Z1358⟩,⟨(R u107 Z2270 107),(R Z5743 u117 117),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3232 u64 64),(R Z6755 u68 68),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z599,Z4439,(R Z7370 u99 99),Z599⟩,⟨Z1637,(R Z5273 u117 117),Z1637,Z1637⟩,⟨Z2495,Z6048,Z2495,Z2495⟩,⟨Z3501,(R Z6850 u68 68),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4744 u12 12) u76 76) u78 78),Z7520,(R u1 Z817 1)⟩,⟨Z1828,(R (R Z5417 u90 90) u127 127),Z1828,Z1828⟩,⟨Z2723,Z6316,Z2723,Z2723⟩,⟨Z3729,(R Z6939 u99 99),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3998 u12 12) u76 76),Z7105,(R u65 Z33 65)⟩,⟨Z1119,(R (R (R Z4882 u12 12) u76 76) u127 127),Z7720,Z1119⟩,⟨(R u57 Z2100 57),(R (R Z5580 u93 93) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3031 57),(R Z6648 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4248,(R Z7243 u40 40),(R u71 Z331 71)⟩,⟨Z1384,(R (R Z5011 u78 78) u127 127),Z1384,Z1384⟩,⟨(R Z2319 u46 46),Z5818,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3326,(R Z6787 u68 68),Z3326,Z3326⟩⟩,⟨⟨Z653,(R Z4500 u117 117),Z7405,Z653⟩,⟨Z1657,(R Z5316 u90 90),Z1657,Z1657⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6124,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3569,(R Z6872 u68 68),Z3569,Z3569⟩⟩,⟨⟨(R u20 Z866 20),(R (R (R Z4784 u12 12) u76 76) u90 90),(R Z7581 u99 99),(R u20 Z866 20)⟩,⟨Z1876,Z5443,Z1876,Z1876⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6400,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3763,Z6978,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4031 u12 12) u76 76),(R (R Z7132 u28 28) u40 40),(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),(R (R Z4933 u78 78) u117 117),(R Z7745 u28 28),(R u7 Z1148 7)⟩,⟨Z2160,Z5625,Z2160,Z2160⟩,⟨Z3114,(R Z6717 u68 68),Z3114,Z3114⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4312 u90 90) u127 127),(R Z7278 u40 40),(R u65 Z421 65)⟩,⟨(R Z1469 u30 30),(R (R Z5052 u78 78) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2403,Z5890,Z2403,Z2403⟩,⟨Z3376,(R (R Z6808 u28 28) u68 68),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z722 7),Z4624,(R (R Z7448 u28 28) u40 40),(R u7 Z722 7)⟩,⟨Z1712,(R Z5340 u90 90),Z1712,Z1712⟩,⟨Z2619,Z6192,Z2619,Z2619⟩,⟨Z3613,Z6890,Z3613,Z3613⟩⟩,⟨⟨(R u20 Z971 20),(R (R Z4803 u12 12) u76 76),(R Z7605 u99 99),(R u20 Z971 20)⟩,⟨Z1931,Z5481,Z1931,Z1931⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6460,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3830,(R Z7011 u40 40),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4067 u78 78) u93 93),Z7168,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1242 57),(R Z4958 u78 78),(R (R Z7777 u40 40) u99 99),(R u57 Z1242 57)⟩,⟨(R u107 Z2222 107),Z5680,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z6738 u28 28) u68 68),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4372 u93 93),(R Z7313 u99 99),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1574,(R Z5227 u93 93),Z1574,Z1574⟩,⟨Z2454,(R (R Z5992 u28 28) u68 68),Z2454,Z2454⟩,⟨Z3430,(R (R Z6832 u68 68) u99 99),Z3430,Z3430⟩⟩,⟨⟨Z768,Z4704,Z7497,Z768⟩,⟨(R u114 Z1757 114),(R Z5371 u90 90),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u56 Z2672 56),(R Z6255 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3656,Z6918,Z3656,Z3656⟩⟩,⟨⟨Z1041,(R (R Z4826 u12 12) u76 76),Z7628,Z1041⟩,⟨Z1968,(R Z5514 u93 93),Z1968,Z1968⟩,⟨(R u57 Z2935 57),(R Z6516 u40 40),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3873,Z7059,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3976 u12 12) u76 76) u78 78),Z7084,(R u65 Z21 65)⟩,⟨(R Z1102 u30 30),(R (R Z4857 u12 12) u76 76),(R Z7695 u28 28),(R Z1102 u30 30)⟩,⟨(R u71 Z2023 71),(R Z5549 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),Z6588,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4115 u78 78),(R Z7210 u40 40),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1363 u28 28),(R (R Z4987 u78 78) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2276 107),Z5763,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 Z3302 126),(R (R Z6759 u40 40) u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z609,Z4450,(R (R Z7378 u40 40) u99 99),Z609⟩,⟨Z1641,(R Z5288 u117 117),Z1641,Z1641⟩,⟨Z2500,(R Z6064 u28 28),Z2500,Z2500⟩,⟨Z3517,(R Z6857 u68 68),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R (R Z4750 u12 12) u76 76) u78 78) u127 127),(R Z7525 u28 28),(R u1 Z827 1)⟩,⟨(R Z1839 u40 40),(R Z5423 u93 93),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2735,(R Z6332 u40 40),Z2735,Z2735⟩,⟨Z3738,Z6948,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4004 u12 12) u76 76),Z7117,(R u1 Z37 1)⟩,⟨Z1125,(R (R (R Z4888 u12 12) u76 76) u127 127),Z7727,Z1125⟩,⟨(R u121 Z2117 121),Z5591,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),Z6664,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4263 u90 90),(R Z7249 u28 28),(R u7 Z337 7)⟩,⟨Z1391,(R Z5019 u78 78),Z1391,Z1391⟩,⟨Z2336,(R Z5833 u117 117),Z2336,Z2336⟩,⟨Z3335,(R Z6794 u68 68),Z3335,Z3335⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4540 u117 117),(R Z7416 u99 99),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R Z5322 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u114 Z2589 114),Z6140,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3575,(R (R Z6876 u40 40) u68 68),Z3575,Z3575⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4788 u12 12) u76 76) u90 90),Z7586,(R (R Z911 u84 84) u90 90)⟩,⟨Z1893,Z5454,Z1893,Z1893⟩,⟨(R u126 Z2818 126),Z6416,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3789,(R Z6985 u99 99),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4041 u12 12) u76 76),(R Z7136 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z1193 20),(R (R Z4940 u78 78) u90 90),(R (R Z7750 u28 28) u99 99),(R u20 Z1193 20)⟩,⟨Z2166,Z5633,Z2166,Z2166⟩,⟨(R Z3118 u122 122),(R (R Z6721 u28 28) u68 68),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u65 Z428 65),Z4319,Z7293,(R u65 Z428 65)⟩,⟨(R u126 Z1541 126),(R Z5196 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2415,(R Z5934 u40 40),Z2415,Z2415⟩,⟨Z3385,(R Z6812 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z736 71),Z4643,Z7455,(R u71 Z736 71)⟩,⟨(R Z1735 u50 50),(R Z5345 u90 90),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2632,Z6204,Z2632,Z2632⟩,⟨Z3618,(R Z6894 u99 99),Z3618,Z3618⟩⟩,⟨⟨(R u20 Z977 20),(R (R (R Z4809 u12 12) u76 76) u117 117),Z7609,(R u20 Z977 20)⟩,⟨(R Z1949 u46 46),Z5489,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6476 u40 40),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨Z3839,Z7037,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4076 u78 78),Z7173,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1254 57),(R Z4964 u78 78),(R Z7799 u99 99),(R u57 Z1254 57)⟩,⟨(R u107 (R Z2237 u99 99) 107),(R Z5701 u127 127),(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨(R u126 Z3199 126),(R Z6742 u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4384 u93 93),Z7326,(R (R Z491 u78 78) u90 90)⟩,⟨(R (R Z1600 u87 87) u93 93),Z5247,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z6005 u68 68),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3446,(R Z6837 u68 68),Z3446,Z3446⟩⟩,⟨⟨Z778,(R Z4730 u127 127),(R Z7502 u28 28),Z778⟩,⟨Z1768,(R Z5377 u90 90),Z1768,Z1768⟩,⟨(R u20 Z2676 20),(R Z6268 u99 99),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3666,Z6923,Z3666,Z3666⟩⟩,⟨⟨Z1049,(R (R Z4831 u12 12) u76 76),Z7639,Z1049⟩,⟨Z1973,(R (R Z5520 u93 93) u127 127),Z1973,Z1973⟩,⟨(R u57 Z2939 57),Z6528,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3877,(R Z7063 u40 40),Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,Z7070,(R u1 Z5 1)⟩,⟨Z1076,(R (R Z4838 u12 12) u76 76),Z7654,Z1076⟩,⟨(R u7 Z1990 7),(R (R Z5531 u93 93) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),(R (R Z6544 u28 28) u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z265,(R Z4089 u78 78),(R Z7183 u40 40),Z265⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z4972 u78 78) u93 93),Z7812,(R (R Z1310 u28 28) u30 30)⟩,⟨Z2242,(R Z5716 u127 127),Z2242,Z2242⟩,⟨(R u126 Z3208 126),(R Z6747 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R Z4407 u93 93) u117 117),(R Z7354 u28 28),(R (R Z518 u12 12) u43 43)⟩,⟨Z1606,Z5258,Z1606,Z1606⟩,⟨Z2485,(R Z6020 u68 68),Z2485,Z2485⟩,⟨Z3455,(R (R Z6842 u28 28) u68 68),Z3455,Z3455⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u78 78),(R (R (R Z4736 u12 12) u76 76) u78 78),(R Z7512 u28 28),(R (R (R Z805 u72 72) u76 76) u78 78)⟩,⟨(R Z1791 u43 43),(R Z5395 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u114 Z2694 114),Z6288,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3677,Z6928,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z3988 u12 12) u76 76) u90 90),Z7096,(R u65 Z26 65)⟩,⟨Z1108,(R (R (R Z4864 u12 12) u76 76) u117 117),(R Z7707 u40 40),Z1108⟩,⟨(R (R Z2080 u72 72) u120 120),(R Z5564 u93 93),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6616,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4191 u90 90),Z7223,(R u7 Z315 7)⟩,⟨Z1372,(R Z4994 u78 78),Z1372,Z1372⟩,⟨Z2295,(R Z5770 u117 117),Z2295,Z2295⟩,⟨Z3318,(R Z6770 u68 68),Z3318,Z3318⟩⟩,⟨⟨Z623,Z4464,Z7386,Z623⟩,⟨Z1650,Z5305,Z1650,Z1650⟩,⟨Z2505,(R Z6084 u40 40),Z2505,Z2505⟩,⟨Z3527,(R (R (R Z6864 u40 40) u68 68) u99 99),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4773 u12 12) u76 76),(R Z7557 u40 40),(R u65 Z849 65)⟩,⟨(R (R Z1866 u68 68) u99 99),(R (R Z5430 u93 93) u127 127),(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨Z2744,Z6360,Z2744,Z2744⟩,⟨Z3754,Z6957,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4018 u12 12) u76 76),(R Z7123 u40 40),(R u1 Z42 1)⟩,⟨(R u7 Z1135 7),(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),(R Z7737 u28 28),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),Z5606,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3092 u64 64),Z6700,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4296 u90 90),Z7259,(R u1 Z389 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5035 u78 78) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2377 126),(R Z5852 u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3352,(R Z6800 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z707 7),Z4564,Z7428,(R u7 Z707 7)⟩,⟨(R u1 Z1677 1),(R (R Z5329 u90 90) u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u114 Z2605 114),Z6163,(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3594,(R Z6883 u68 68),Z3594,Z3594⟩⟩,⟨⟨Z943,(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),(R Z7591 u28 28),Z943⟩,⟨Z1902,(R Z5463 u127 127),Z1902,Z1902⟩,⟨(R u56 Z2829 56),Z6436,(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3808,(R (R Z6994 u28 28) u99 99),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R (R Z4048 u12 12) u76 76) u127 127),Z7149,(R u20 Z157 20)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z4950 u78 78) u90 90),(R Z7757 u28 28),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R Z2183 u122 122),(R Z5648 u117 117),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3124,(R Z6727 u68 68),Z3124,Z3124⟩⟩,⟨⟨Z447,Z4350,Z7299,Z447⟩,⟨Z1560,Z5210,Z1560,Z1560⟩,⟨(R u107 Z2428 107),(R Z5964 u68 68),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3413,(R Z6818 u68 68),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z746 71),Z4656,(R Z7481 u40 40),(R u71 Z746 71)⟩,⟨(R u114 Z1746 114),(R Z5356 u90 90),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2661,Z6232,Z2661,Z2661⟩,⟨Z3641,Z6899,Z3641,Z3641⟩⟩,⟨⟨(R u20 Z989 20),(R (R (R Z4816 u12 12) u76 76) u93 93),(R Z7618 u40 40),(R u20 Z989 20)⟩,⟨Z1955,(R Z5502 u127 127),Z1955,Z1955⟩,⟨(R u56 Z2891 56),(R Z6495 u28 28),(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨Z3860,Z7047,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3895 u12 12) u76 76),Z7074,(R u1 Z14 1)⟩,⟨Z1082,(R (R (R Z4845 u12 12) u76 76) u117 117),Z7676,Z1082⟩,⟨(R u7 Z1996 7),(R (R Z5538 u93 93) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2954 121),(R (R Z6552 u28 28) u40 40),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z270,(R Z4094 u78 78),Z7194,Z270⟩,⟨Z1341,(R (R (R Z4978 u78 78) u93 93) u127 127),(R Z7828 u99 99),Z1341⟩,⟨Z2259,(R Z5734 u117 117),Z2259,Z2259⟩,⟨Z3229,(R Z6751 u68 68),Z3229,Z3229⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4419 u93 93) u127 127),(R Z7360 u28 28),(R u107 Z535 107)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5264 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2490,Z6036,Z2490,Z2490⟩,⟨Z3470,(R (R Z6846 u28 28) u68 68),Z3470,Z3470⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u78 78),(R (R (R Z4740 u12 12) u76 76) u78 78),Z7516,(R (R (R Z810 u72 72) u76 76) u78 78)⟩,⟨Z1822,(R (R Z5402 u90 90) u127 127),Z1822,Z1822⟩,⟨(R (R Z2717 u84 84) u120 120),Z6304,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3712,(R Z6936 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3995 u12 12) u76 76) u93 93),(R Z7102 u40 40),(R u65 Z30 65)⟩,⟨Z1115,(R (R Z4878 u12 12) u76 76),(R Z7714 u99 99),Z1115⟩,⟨(R u57 Z2089 57),(R Z5570 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),(R (R Z6636 u40 40) u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4236,(R Z7238 u28 28),(R u71 Z326 71)⟩,⟨Z1376,(R Z5007 u78 78),Z1376,Z1376⟩,⟨Z2313,(R Z5782 u127 127),Z2313,Z2313⟩,⟨Z3322,(R (R Z6783 u28 28) u68 68),Z3322,Z3322⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4472,Z7398,(R (R Z649 u78 78) u93 93)⟩,⟨Z1654,(R (R Z5313 u90 90) u93 93),Z1654,Z1654⟩,⟨(R u57 Z2521 57),Z6108,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3564,(R (R Z6869 u40 40) u68 68),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4780 u12 12) u76 76) u117 117),(R Z7568 u28 28),(R u65 Z856 65)⟩,⟨Z1871,(R Z5439 u117 117),Z1871,Z1871⟩,⟨(R u62 Z2780 62),Z6380,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3759,(R Z6966 u40 40),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4023 u12 12) u76 76),(R Z7128 u28 28),(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),(R Z4926 u78 78),(R Z7742 u28 28),(R u7 Z1143 7)⟩,⟨Z2151,(R Z5613 u117 117),Z2151,Z2151⟩,⟨Z3105,(R Z6714 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z405 1),(R Z4307 u90 90),Z7269,(R u1 Z405 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5041 u78 78) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2388 126),(R Z5874 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3372,(R Z6805 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z716 7),Z4583,(R Z7444 u28 28),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u114 Z2611 114) u122 122),Z6180,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3609,Z6887,Z3609,Z3609⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4800 u12 12) u76 76),(R Z7595 u28 28),(R Z967 u84 84)⟩,⟨(R Z1922 u117 117),(R Z5469 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2838,Z6452,Z2838,Z2838⟩,⟨Z3827,(R Z6999 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4061 u78 78),(R Z7155 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R Z4954 u78 78),(R Z7768 u28 28),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120)⟩,⟨(R Z2188 u122 122),(R Z5662 u127 127),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6734 u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z460,Z4364,Z7303,Z460⟩,⟨Z1566,(R Z5221 u127 127),Z1566,Z1566⟩,⟨(R u107 Z2438 107),(R Z5980 u68 68),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3425,(R Z6825 u68 68),Z3425,Z3425⟩⟩,⟨⟨Z754,(R Z4671 u127 127),(R Z7494 u99 99),Z754⟩,⟨(R u114 Z1754 114),(R Z5365 u90 90),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R Z2665 u99 99),Z6245,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3647,Z6909,Z3647,Z3647⟩⟩,⟨⟨Z1025,(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),(R Z7623 u40 40),Z1025⟩,⟨Z1963,(R Z5510 u93 93),Z1963,Z1963⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),Z6512,(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,⟨Z3864,Z7056,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z3973 u12 12) u76 76) u78 78),Z7078,(R u1 Z18 1)⟩,⟨(R Z1098 u30 30),(R (R Z4852 u12 12) u76 76),(R (R Z7690 u28 28) u99 99),(R Z1098 u30 30)⟩,⟨(R u71 Z2013 71),(R Z5544 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2958 121),(R Z6576 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4107 u78 78) u117 117),Z7202,(R (R Z294 u72 72) u78 78)⟩,⟨Z1359,(R Z4983 u78 78),Z1359,Z1359⟩,⟨(R u107 Z2271 107),(R Z5746 u127 127),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3233 u64 64),(R Z6756 u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z603,Z4440,Z7371,Z603⟩,⟨Z1638,(R Z5276 u127 127),Z1638,Z1638⟩,⟨Z2497,Z6052,Z2497,Z2497⟩,⟨Z3503,(R Z6852 u68 68),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4746 u12 12) u76 76) u78 78),Z7521,(R u1 Z821 1)⟩,⟨Z1833,(R Z5418 u93 93),Z1833,Z1833⟩,⟨Z2726,Z6320,Z2726,Z2726⟩,⟨Z3733,Z6940,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3999 u12 12) u76 76),Z7107,(R u65 Z34 65)⟩,⟨Z1121,(R (R Z4884 u12 12) u76 76),Z7721,Z1121⟩,⟨(R u57 Z2102 57),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3033 57),(R Z6652 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u87 87),(R Z4256 u90 90),Z7244,(R (R (R u71 Z333 71) u72 72) u87 87)⟩,⟨Z1388,(R Z5013 u78 78),Z1388,Z1388⟩,⟨(R Z2320 u46 46),(R Z5819 u117 117),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3328,(R Z6789 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z654,(R Z4510 u127 127),(R Z7406 u40 40),Z654⟩,⟨Z1658,(R Z5317 u90 90),Z1658,Z1658⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6128,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3570,(R Z6873 u68 68),Z3570,Z3570⟩⟩,⟨⟨(R u20 Z875 20),(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93),Z7582,(R u20 Z875 20)⟩,⟨Z1879,Z5444,Z1879,Z1879⟩,⟨(R u62 Z2792 62),Z6404,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3764,Z6980,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R (R Z4034 u12 12) u76 76) u117 117),(R Z7133 u28 28),(R Z87 u68 68)⟩,⟨(R u7 Z1149 7),(R (R Z4936 u78 78) u127 127),(R Z7746 u28 28),(R u7 Z1149 7)⟩,⟨(R Z2161 u46 46),(R Z5628 u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3115,(R Z6718 u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z422 65),(R Z4313 u93 93),(R Z7283 u40 40),(R u65 Z422 65)⟩,⟨(R Z1470 u30 30),(R (R (R Z5053 u78 78) u117 117) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2404,Z5898,Z2404,Z2404⟩,⟨Z3378,(R Z6809 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z723 7),Z4632,(R Z7449 u28 28),(R u7 Z723 7)⟩,⟨Z1714,(R Z5341 u90 90),Z1714,Z1714⟩,⟨Z2620,(R Z6195 u28 28),Z2620,Z2620⟩,⟨Z3614,(R Z6891 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u20 Z973 20),(R (R Z4805 u12 12) u76 76),Z7606,(R u20 Z973 20)⟩,⟨Z1934,(R Z5484 u117 117),Z1934,Z1934⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6464,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3833,(R Z7018 u99 99),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4071 u78 78),Z7169,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1244 57),(R Z4959 u78 78),(R Z7782 u40 40),(R u57 Z1244 57)⟩,⟨(R u107 Z2225 107),(R Z5686 u127 127),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u126 Z3195 126),(R Z6739 u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4379 u93 93),Z7314,(R (R Z488 u76 76) u78 78)⟩,⟨Z1577,(R (R Z5231 u93 93) u117 117),Z1577,Z1577⟩,⟨Z2461,(R Z5996 u68 68),Z2461,Z2461⟩,⟨Z3441,(R Z6833 u68 68),Z3441,Z3441⟩⟩,⟨⟨Z772,(R Z4708 u127 127),Z7499,Z772⟩,⟨(R u114 Z1758 114),(R (R Z5372 u90 90) u127 127),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z6256 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3658,Z6919,Z3658,Z3658⟩⟩,⟨⟨Z1044,(R (R Z4827 u12 12) u76 76),Z7632,Z1044⟩,⟨Z1969,(R Z5516 u93 93),Z1969,Z1969⟩,⟨(R u57 Z2936 57),Z6520,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3874,Z7060,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3983 u12 12) u76 76),(R Z7085 u28 28),(R u65 Z22 65)⟩,⟨Z1103,(R (R (R Z4858 u12 12) u76 76) u127 127),(R Z7696 u28 28),Z1103⟩,⟨Z2058,(R (R Z5550 u93 93) u127 127),Z2058,Z2058⟩,⟨(R u121 Z2962 121),Z6592,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4116 u78 78),(R Z7217 u28 28),(R Z298 u78 78)⟩,⟨(R Z1364 u28 28),(R Z4989 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2280,(R Z5764 u117 117),Z2280,Z2280⟩,⟨(R u126 Z3303 126),(R Z6760 u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z615,Z4452,(R Z7379 u99 99),Z615⟩,⟨Z1643,Z5290,Z1643,Z1643⟩,⟨Z2501,Z6068,Z2501,Z2501⟩,⟨Z3519,(R (R Z6858 u40 40) u68 68),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z4768 u12 12) u76 76) u90 90),(R (R Z7526 u28 28) u40 40),(R u1 Z828 1)⟩,⟨(R Z1844 u40 40),(R Z5424 u93 93),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2738,Z6340,Z2738,Z2738⟩,⟨Z3739,(R Z6949 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4006 u12 12) u76 76),(R Z7118 u28 28),(R u1 Z38 1)⟩,⟨Z1126,(R (R (R Z4894 u12 12) u76 76) u117 117),Z7728,Z1126⟩,⟨(R u121 Z2119 121),Z5596,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6672,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4266 u90 90),(R (R Z7250 u28 28) u99 99),(R u7 Z339 7)⟩,⟨Z1392,(R (R Z5020 u78 78) u127 127),Z1392,Z1392⟩,⟨Z2342,(R (R Z5834 u117 117) u127 127),Z2342,Z2342⟩,⟨Z3337,(R Z6795 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4547,Z7417,(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1669 1),(R Z5325 u90 90),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u114 Z2590 114),(R Z6144 u99 99),(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3579,(R (R Z6877 u40 40) u68 68),Z3579,Z3579⟩⟩,⟨⟨(R u20 Z918 20),(R (R (R Z4789 u12 12) u76 76) u90 90),Z7587,(R u20 Z918 20)⟩,⟨Z1894,Z5456,Z1894,Z1894⟩,⟨Z2825,Z6420,Z2825,Z2825⟩,⟨Z3801,Z6986,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4042 u12 12) u76 76),Z7139,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z1194 20),(R (R Z4941 u78 78) u90 90),(R (R Z7751 u28 28) u99 99),(R u20 Z1194 20)⟩,⟨Z2167,Z5636,Z2167,Z2167⟩,⟨(R Z3119 u122 122),(R Z6722 u68 68),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u65 Z430 65),Z4322,Z7294,(R u65 Z430 65)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R Z5197 u90 90),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨Z2417,Z5942,Z2417,Z2417⟩,⟨Z3386,(R (R Z6813 u40 40) u68 68),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z739 71),Z4644,(R Z7463 u40 40),(R u71 Z739 71)⟩,⟨(R Z1736 u50 50),(R Z5347 u90 90),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2635,(R Z6208 u99 99),Z2635,Z2635⟩,⟨Z3619,Z6895,Z3619,Z3619⟩⟩,⟨⟨(R u20 Z980 20),(R (R (R Z4812 u12 12) u76 76) u127 127),(R Z7612 u99 99),(R u20 Z980 20)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5490 u117 117),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6480,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z3840,Z7040,Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z247,(R Z4079 u78 78),Z7176,Z247⟩,⟨(R u121 Z1276 121),(R (R Z4965 u78 78) u127 127),(R Z7801 u99 99),(R u121 Z1276 121)⟩,⟨(R u107 Z2238 107),(R (R Z5704 u117 117) u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3201 126),(R (R Z6743 u40 40) u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4391 u93 93),(R Z7333 u28 28),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5253,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6007 u68 68),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3447,(R Z6838 u68 68),Z3447,Z3447⟩⟩,⟨⟨(R Z779 u12 12),(R Z4731 u127 127),(R Z7505 u99 99),(R Z779 u12 12)⟩,⟨Z1771,(R (R Z5378 u90 90) u117 117),Z1771,Z1771⟩,⟨(R u56 Z2683 56),Z6272,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3668,Z6924,Z3668,Z3668⟩⟩,⟨⟨(R (R Z1070 u87 87) u93 93),(R (R Z4833 u12 12) u76 76),Z7641,(R (R Z1070 u87 87) u93 93)⟩,⟨Z1974,(R Z5522 u93 93),Z1974,Z1974⟩,⟨(R u57 Z2940 57),Z6532,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3878,Z7064,Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3883,Z7071,(R u1 Z7 1)⟩,⟨Z1077,(R (R Z4839 u12 12) u76 76),Z7659,Z1077⟩,⟨(R u7 Z1992 7),(R Z5532 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),(R Z6548 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z267,(R Z4091 u78 78),Z7184,Z267⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z4974 u78 78) u93 93),(R (R Z7823 u40 40) u99 99),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2253,(R Z5728 u117 117),Z2253,Z2253⟩,⟨(R u126 Z3209 126),(R Z6748 u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4408 u93 93) u117 117),(R (R Z7355 u28 28) u99 99),(R Z519 u43 43)⟩,⟨Z1614,Z5260,Z1614,Z1614⟩,⟨Z2487,(R Z6024 u68 68),Z2487,Z2487⟩,⟨Z3456,(R (R (R Z6843 u28 28) u40 40) u68 68),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u78 78),(R (R (R (R Z4737 u12 12) u76 76) u78 78) u93 93),Z7513,(R (R (R Z806 u72 72) u76 76) u78 78)⟩,⟨Z1818,(R (R Z5396 u90 90) u127 127),Z1818,Z1818⟩,⟨(R u114 Z2695 114),Z6292,(R u114 Z2695 114),(R u114 Z2695 114)⟩,⟨Z3707,Z6932,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3990 u12 12) u76 76),(R Z7097 u28 28),(R u65 Z27 65)⟩,⟨Z1112,(R (R Z4866 u12 12) u76 76),Z7709,Z1112⟩,⟨(R (R Z2081 u72 72) u120 120),(R (R Z5565 u93 93) u127 127),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6620,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4199 u93 93),Z7224,(R u7 Z316 7)⟩,⟨Z1373,(R Z4995 u78 78),Z1373,Z1373⟩,⟨Z2306,Z5772,Z2306,Z2306⟩,⟨Z3319,(R (R Z6772 u68 68) u99 99),Z3319,Z3319⟩⟩,⟨⟨Z625,(R Z4466 u127 127),(R Z7388 u40 40),Z625⟩,⟨Z1651,(R Z5306 u127 127),Z1651,Z1651⟩,⟨Z2506,Z6092,Z2506,Z2506⟩,⟨Z3530,(R (R Z6865 u68 68) u99 99),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4774 u12 12) u76 76),Z7562,(R u65 Z851 65)⟩,⟨(R (R Z1867 u68 68) u99 99),Z5433,(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨Z2745,(R Z6364 u28 28),Z2745,Z2745⟩,⟨Z3756,(R Z6961 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4019 u12 12) u76 76),Z7124,(R u1 Z44 1)⟩,⟨(R u7 Z1137 7),(R (R (R Z4903 u12 12) u76 76) u127 127),(R Z7739 u28 28),(R u7 Z1137 7)⟩,⟨Z2136,Z5609,Z2136,Z2136⟩,⟨(R (R Z3093 u28 28) u64 64),Z6708,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4299 u90 90) u117 117),Z7266,(R u1 Z392 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5037 u78 78),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2380 126),(R Z5864 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3353,(R (R Z6801 u40 40) u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z710 7),(R Z4575 u117 117),Z7436,(R u7 Z710 7)⟩,⟨(R u1 Z1678 1),(R (R Z5330 u90 90) u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R u114 Z2607 114) u122 122),Z6168,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3595,Z6884,Z3595,Z3595⟩⟩,⟨⟨Z958,(R (R (R Z4797 u12 12) u76 76) u90 90),(R (R Z7592 u28 28) u40 40),Z958⟩,⟨Z1919,Z5465,Z1919,Z1919⟩,⟨(R u56 Z2830 56),Z6440,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3809,(R Z6995 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4055 u78 78),(R Z7152 u99 99),(R u20 Z160 20)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z4951 u78 78) u90 90) u127 127),(R (R Z7759 u28 28) u40 40),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨(R Z2185 u122 122),(R (R Z5649 u117 117) u127 127),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6731 u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z450,Z4352,(R Z7300 u99 99),Z450⟩,⟨Z1562,Z5211,Z1562,Z1562⟩,⟨Z2429,(R Z5968 u68 68),Z2429,Z2429⟩,⟨Z3415,(R Z6820 u68 68),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z748 71),(R Z4659 u117 117),Z7486,(R u71 Z748 71)⟩,⟨Z1749,(R Z5358 u90 90),Z1749,Z1749⟩,⟨(R Z2662 u99 99),Z6236,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3642,Z6900,Z3642,Z3642⟩⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R (R (R Z4818 u12 12) u76 76) u93 93),Z7619,(R (R u20 Z992 20) u28 28)⟩,⟨Z1957,(R (R Z5505 u117 117) u127 127),Z1957,Z1957⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z6496 u28 28),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,⟨Z3861,(R Z7048 u40 40),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3914,(R Z7075 u99 99),(R u1 Z15 1)⟩,⟨Z1086,(R (R Z4847 u12 12) u76 76),Z7683,Z1086⟩,⟨(R u7 Z1997 7),(R Z5540 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),(R Z6560 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z271,(R Z4096 u78 78),(R Z7195 u99 99),Z271⟩,⟨Z1352,(R Z4979 u78 78),Z7838,Z1352⟩,⟨(R (R Z2264 u12 12) u43 43),Z5736,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3230,(R Z6753 u68 68),Z3230,Z3230⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4420 u93 93) u127 127),Z7364,(R u107 Z538 107)⟩,⟨Z1633,Z5266,Z1633,Z1633⟩,⟨Z2491,Z6040,Z2491,Z2491⟩,⟨Z3471,(R (R Z6847 u28 28) u68 68),Z3471,Z3471⟩⟩,⟨⟨Z811,(R (R (R Z4741 u12 12) u76 76) u78 78),(R Z7517 u40 40),Z811⟩,⟨Z1826,(R (R Z5411 u90 90) u127 127),Z1826,Z1826⟩,⟨Z2720,Z6308,Z2720,Z2720⟩,⟨Z3713,Z6937,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3996 u12 12) u76 76) u93 93),Z7103,(R u65 Z31 65)⟩,⟨Z1116,(R (R (R Z4879 u12 12) u76 76) u117 117),(R Z7716 u99 99),Z1116⟩,⟨(R u57 Z2091 57),(R (R Z5571 u93 93) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3022 57),(R Z6640 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4240 u117 117),Z7240,(R u71 Z327 71)⟩,⟨Z1379,(R (R Z5008 u78 78) u117 117),Z1379,Z1379⟩,⟨(R Z2316 u46 46),(R (R Z5785 u117 117) u127 127),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3323,(R Z6785 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4494,(R Z7401 u28 28),(R (R Z650 u78 78) u93 93)⟩,⟨Z1655,(R Z5314 u90 90),Z1655,Z1655⟩,⟨(R u57 Z2522 57),Z6112,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3566,(R Z6870 u68 68),Z3566,Z3566⟩⟩,⟨⟨Z859,(R (R Z4782 u12 12) u76 76),Z7572,Z859⟩,⟨Z1873,Z5441,Z1873,Z1873⟩,⟨(R u62 Z2781 62),(R Z6384 u40 40),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3760,(R Z6972 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4024 u12 12) u76 76),(R (R Z7130 u28 28) u99 99),(R u65 Z69 65)⟩,⟨(R u7 Z1145 7),(R Z4929 u78 78),(R (R Z7743 u28 28) u40 40),(R u7 Z1145 7)⟩,⟨(R Z2157 u46 46),Z5615,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3106,(R Z6715 u68 68),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z415 65),(R Z4308 u90 90),Z7270,(R u65 Z415 65)⟩,⟨Z1461,(R (R Z5047 u78 78) u117 117),Z1461,Z1461⟩,⟨(R u126 Z2391 126),Z5878,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3373,(R Z6806 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z719 7),Z4584,(R (R Z7446 u28 28) u99 99),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R (R Z5338 u90 90) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u114 Z2612 114) u122 122),Z6184,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3610,Z6888,Z3610,Z3610⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R Z4801 u12 12) u76 76),(R Z7596 u28 28),(R (R Z968 u84 84) u87 87)⟩,⟨(R Z1923 u117 117),Z5471,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2839,(R Z6455 u28 28),Z2839,Z2839⟩,⟨Z3828,Z7003,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4063 u78 78),(R Z7163 u40 40),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1235,(R Z4955 u78 78),(R Z7771 u40 40),Z1235⟩,⟨(R u107 Z2219 107),Z5667,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6735 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4366 u127 127),Z7305,(R Z461 u12 12)⟩,⟨Z1568,(R Z5222 u93 93),Z1568,Z1568⟩,⟨(R u107 Z2440 107),(R Z5984 u68 68),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3427,(R (R Z6829 u28 28) u68 68),Z3427,Z3427⟩⟩,⟨⟨Z758,(R Z4696 u117 117),Z7495,Z758⟩,⟨(R u114 Z1755 114),(R Z5366 u90 90),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2666,Z6248,Z2666,Z2666⟩,⟨Z3651,Z6911,Z3651,Z3651⟩⟩,⟨⟨Z1032,(R (R (R Z4824 u12 12) u76 76) u93 93),(R Z7625 u40 40),Z1032⟩,⟨Z1965,(R Z5511 u93 93),Z1965,Z1965⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R Z6513 u40 40),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,⟨Z3866,Z7057,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z3974 u12 12) u76 76) u78 78),Z7080,(R u65 Z19 65)⟩,⟨(R Z1100 u30 30),(R (R Z4854 u12 12) u76 76),(R Z7691 u28 28),(R Z1100 u30 30)⟩,⟨(R u71 Z2018 71),(R Z5546 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2959 121),Z6580,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4108 u78 78) u117 117),Z7204,(R (R Z295 u72 72) u78 78)⟩,⟨Z1360,(R Z4984 u78 78),Z1360,Z1360⟩,⟨(R u107 Z2273 107),(R (R Z5749 u117 117) u127 127),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3234 u64 64),(R (R Z6757 u68 68) u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z605,Z4441,(R Z7372 u40 40),Z605⟩,⟨Z1639,Z5285,Z1639,Z1639⟩,⟨Z2498,Z6056,Z2498,Z2498⟩,⟨Z3505,(R Z6855 u68 68),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z4747 u12 12) u76 76) u78 78) u117 117),(R Z7522 u28 28),(R u1 Z823 1)⟩,⟨Z1834,(R Z5419 u93 93),Z1834,Z1834⟩,⟨Z2729,(R Z6324 u99 99),Z2729,Z2729⟩,⟨Z3735,(R Z6941 u40 40),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4000 u12 12) u76 76),(R Z7108 u28 28),Z35⟩,⟨Z1123,(R (R (R Z4885 u12 12) u76 76) u117 117),Z7722,Z1123⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5586 u93 93) u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3046 121),(R Z6656 u40 40),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4259 u90 90) u93 93),Z7245,(R u7 Z335 7)⟩,⟨Z1389,(R Z5016 u78 78),Z1389,Z1389⟩,⟨Z2321,(R Z5828 u117 117),Z2321,Z2321⟩,⟨Z3331,(R Z6791 u68 68),Z3331,Z3331⟩⟩,⟨⟨Z657,Z4536,(R Z7413 u28 28),Z657⟩,⟨Z1659,(R Z5319 u90 90),Z1659,Z1659⟩,⟨(R u121 Z2547 121),(R Z6131 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3572,(R (R Z6874 u40 40) u68 68),Z3572,Z3572⟩⟩,⟨⟨(R u114 Z897 114),(R (R (R Z4786 u12 12) u76 76) u90 90),(R Z7583 u40 40),(R u114 Z897 114)⟩,⟨Z1885,Z5447,Z1885,Z1885⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6408,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,⟨Z3784,(R Z6982 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4035 u12 12) u76 76) u117 117),(R Z7134 u28 28),Z88⟩,⟨Z1182,(R (R Z4937 u78 78) u90 90),(R (R Z7748 u28 28) u99 99),Z1182⟩,⟨(R Z2162 u46 46),Z5630,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3116,(R Z6719 u68 68),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z424 65),(R Z4316 u93 93),(R Z7285 u40 40),(R u65 Z424 65)⟩,⟨(R Z1471 u30 30),(R (R Z5056 u78 78) u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2405,Z5918,Z2405,Z2405⟩,⟨Z3382,(R Z6810 u68 68),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z725 7),(R Z4635 u117 117),(R Z7451 u28 28),(R u7 Z725 7)⟩,⟨Z1723,(R Z5342 u90 90),Z1723,Z1723⟩,⟨Z2623,(R Z6196 u28 28),Z2623,Z2623⟩,⟨Z3615,Z6892,Z3615,Z3615⟩⟩,⟨⟨(R u20 Z974 20),(R (R Z4806 u12 12) u76 76),(R Z7607 u40 40),(R u20 Z974 20)⟩,⟨(R (R Z1945 u40 40) u46 46),Z5486,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z6468 u99 99),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨Z3835,(R Z7029 u40 40),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4072 u78 78),Z7170,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1248 57),(R Z4961 u78 78),Z7792,(R u57 Z1248 57)⟩,⟨(R u107 Z2228 107),(R Z5692 u127 127),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3197 126),(R Z6740 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z4382 u93 93),(R Z7322 u28 28),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1578,(R (R Z5234 u93 93) u127 127),Z1578,Z1578⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6000 u68 68),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3443,(R (R Z6834 u40 40) u68 68),Z3443,Z3443⟩⟩,⟨⟨Z773,(R Z4715 u117 117),Z7500,Z773⟩,⟨Z1760,(R Z5374 u90 90),Z1760,Z1760⟩,⟨Z2674,Z6260,Z2674,Z2674⟩,⟨Z3663,Z6920,Z3663,Z3663⟩⟩,⟨⟨Z1046,(R (R Z4828 u12 12) u76 76),(R Z7633 u28 28),Z1046⟩,⟨Z1971,(R (R Z5517 u93 93) u117 117),Z1971,Z1971⟩,⟨(R u57 Z2937 57),Z6524,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨Z3875,(R Z7061 u99 99),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3984 u12 12) u76 76),(R Z7090 u40 40),(R u65 Z23 65)⟩,⟨Z1105,(R (R Z4860 u12 12) u76 76),Z7699,Z1105⟩,⟨Z2067,(R Z5559 u93 93),Z2067,Z2067⟩,⟨(R u121 Z2963 121),Z6596,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4118 u78 78) u127 127),Z7219,(R u7 Z304 7)⟩,⟨(R Z1365 u28 28),(R (R Z4990 u78 78) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2282,Z5766,Z2282,Z2282⟩,⟨(R u126 Z3306 126),(R Z6761 u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z618,(R Z4455 u117 117),(R Z7383 u40 40),Z618⟩,⟨Z1644,(R Z5294 u117 117),Z1644,Z1644⟩,⟨Z2502,Z6072,Z2502,Z2502⟩,⟨Z3521,(R Z6859 u68 68),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z4770 u12 12) u76 76) u93 93),(R Z7529 u28 28),(R u1 Z830 1)⟩,⟨Z1855,(R Z5426 u93 93),Z1855,Z1855⟩,⟨Z2740,Z6348,Z2740,Z2740⟩,⟨Z3741,Z6953,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4010 u12 12) u76 76),Z7119,(R u1 Z39 1)⟩,⟨Z1127,(R (R Z4896 u12 12) u76 76),Z7732,Z1127⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5598,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3059 121),(R Z6675 u40 40),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4272 u90 90),(R Z7251 u28 28),(R u7 Z340 7)⟩,⟨Z1393,(R Z5029 u78 78),Z1393,Z1393⟩,⟨Z2344,(R Z5837 u127 127),Z2344,Z2344⟩,⟨Z3339,(R (R Z6796 u28 28) u68 68),Z3339,Z3339⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4551 u127 127),(R Z7418 u40 40),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R (R Z5326 u90 90) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u114 Z2596 114),Z6148,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3589,(R Z6878 u68 68),Z3589,Z3589⟩⟩,⟨⟨(R u20 Z919 20),(R (R (R Z4791 u12 12) u76 76) u90 90),(R Z7588 u28 28),(R u20 Z919 20)⟩,⟨Z1895,Z5457,Z1895,Z1895⟩,⟨(R u56 Z2826 56),(R Z6424 u99 99),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3803,Z6988,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4044 u12 12) u76 76),(R Z7145 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z4942 u78 78) u90 90),(R (R Z7752 u28 28) u99 99),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2173,(R Z5643 u117 117),Z2173,Z2173⟩,⟨(R Z3120 u122 122),(R Z6723 u68 68),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u65 Z431 65),Z4332,Z7295,(R u65 Z431 65)⟩,⟨Z1553,(R Z5201 u90 90),Z1553,Z1553⟩,⟨(R Z2423 u43 43),Z5950,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3388,(R Z6814 u68 68),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z740 71),(R Z4646 u127 127),Z7465,(R u71 Z740 71)⟩,⟨(R Z1738 u50 50),(R Z5350 u90 90),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2646,Z6212,Z2646,Z2646⟩,⟨Z3620,(R Z6896 u40 40),Z3620,Z3620⟩⟩,⟨⟨(R u20 Z982 20),(R (R (R Z4813 u12 12) u76 76) u93 93),(R (R Z7613 u40 40) u99 99),(R u20 Z982 20)⟩,⟨Z1951,Z5492,Z1951,Z1951⟩,⟨(R u56 Z2879 56),Z6484,(R u56 Z2879 56),(R u56 Z2879 56)⟩,⟨Z3854,Z7042,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z261,(R Z4080 u78 78),(R Z7178 u28 28),Z261⟩,⟨(R u121 Z1277 121),(R (R Z4968 u78 78) u93 93),(R Z7808 u40 40),(R u121 Z1277 121)⟩,⟨(R u107 (R Z2239 u99 99) 107),(R Z5707 u127 127),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨(R u126 Z3202 126),(R Z6744 u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z493,(R Z4392 u93 93),Z7337,Z493⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5254 u117 117),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2481,(R Z6008 u68 68),Z2481,Z2481⟩,⟨Z3451,(R (R Z6839 u28 28) u68 68),Z3451,Z3451⟩⟩,⟨⟨(R Z780 u12 12),(R Z4732 u127 127),Z7506,(R Z780 u12 12)⟩,⟨(R Z1787 u43 43),(R Z5380 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6276 u40 40),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3670,(R Z6925 u99 99),Z3670,Z3670⟩⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z4834 u12 12) u76 76) u117 117),(R Z7643 u28 28),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z1975,(R Z5524 u93 93),Z1975,Z1975⟩,⟨(R u57 Z2941 57),(R Z6533 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3879,Z7066,Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3885,(R Z7072 u28 28),(R u1 Z10 1)⟩,⟨Z1079,(R (R Z4842 u12 12) u76 76),Z7661,Z1079⟩,⟨(R u7 Z1993 7),(R Z5534 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),(R (R Z6549 u28 28) u40 40),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z268,(R Z4092 u78 78),Z7189,Z268⟩,⟨(R Z1312 u28 28),(R (R (R Z4975 u78 78) u93 93) u117 117),(R (R Z7825 u40 40) u99 99),(R Z1312 u28 28)⟩,⟨Z2254,Z5730,Z2254,Z2254⟩,⟨(R u126 (R Z3210 u122 122) 126),(R Z6749 u68 68),(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩⟩,⟨⟨Z531,(R Z4415 u93 93),(R Z7356 u28 28),Z531⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5261,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2488,(R Z6028 u68 68),Z2488,Z2488⟩,⟨Z3458,(R (R Z6844 u28 28) u68 68),Z3458,Z3458⟩⟩,⟨⟨(R (R Z808 u72 72) u78 78),(R (R (R Z4738 u12 12) u76 76) u78 78),Z7514,(R (R Z808 u72 72) u78 78)⟩,⟨Z1820,(R Z5398 u90 90),Z1820,Z1820⟩,⟨Z2700,Z6296,Z2700,Z2700⟩,⟨Z3708,Z6933,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3992 u12 12) u76 76),(R Z7100 u99 99),(R u65 Z28 65)⟩,⟨Z1113,(R (R (R Z4867 u12 12) u76 76) u127 127),(R Z7712 u99 99),Z1113⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5567 u93 93),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z3018,Z6628,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z317 7),(R Z4200 u93 93),(R Z7228 u28 28),(R u7 Z317 7)⟩,⟨Z1374,(R (R Z5001 u78 78) u127 127),Z1374,Z1374⟩,⟨Z2308,(R Z5773 u127 127),Z2308,Z2308⟩,⟨Z3320,(R Z6773 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4467 u127 127),Z7393,(R (R Z646 u78 78) u93 93)⟩,⟨Z1652,(R Z5308 u117 117),Z1652,Z1652⟩,⟨Z2507,Z6100,Z2507,Z2507⟩,⟨Z3531,(R (R Z6867 u68 68) u99 99),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4776 u12 12) u76 76),Z7566,(R u65 Z853 65)⟩,⟨(R (R Z1868 u68 68) u99 99),Z5435,(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩,⟨Z2772,Z6368,Z2772,Z2772⟩,⟨Z3757,(R Z6964 u99 99),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4020 u12 12) u76 76),Z7126,(R u65 Z66 65)⟩,⟨(R u7 Z1139 7),(R Z4922 u78 78),(R Z7740 u28 28),(R u7 Z1139 7)⟩,⟨Z2140,Z5610,Z2140,Z2140⟩,⟨(R (R Z3094 u28 28) u64 64),Z6712,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4300 u90 90) u117 117),(R Z7267 u40 40),(R u1 Z398 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5038 u78 78) u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2382 126),(R Z5868 u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3355,(R Z6802 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z713 7),(R Z4576 u117 117),(R Z7437 u99 99),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),(R (R Z5332 u90 90) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u114 Z2608 114) u122 122),Z6172,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3596,Z6885,Z3596,Z3596⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),(R Z7593 u28 28),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z1920 u117 117),Z5466,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u56 Z2833 56),Z6445,(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3823,(R (R Z6996 u28 28) u40 40),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4056 u78 78),(R (R Z7153 u40 40) u99 99),(R Z163 u12 12)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z4952 u78 78) u93 93),(R (R Z7761 u28 28) u40 40),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R Z2186 u122 122),(R Z5652 u127 127),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6732 u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z458,(R Z4356 u117 117),Z7301,Z458⟩,⟨Z1564,Z5215,Z1564,Z1564⟩,⟨(R u107 Z2432 107),(R Z5972 u68 68),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3422,(R (R Z6822 u68 68) u99 99),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z749 71),(R Z4660 u117 117),Z7490,(R u71 Z749 71)⟩,⟨(R u114 Z1750 114),(R (R Z5362 u90 90) u127 127),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R Z2663 u99 99),Z6240,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3644,Z6904,Z3644,Z3644⟩⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R (R (R Z4819 u12 12) u76 76) u93 93),Z7620,(R (R u20 Z994 20) u28 28)⟩,⟨Z1961,(R Z5508 u127 127),Z1961,Z1961⟩,⟨(R (R u56 Z2900 56) u64 64),Z6500,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨Z3862,Z7054,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3915,Z7076,(R u1 Z16 1)⟩,⟨Z1088,(R (R (R Z4848 u12 12) u76 76) u127 127),(R Z7688 u28 28),Z1088⟩,⟨(R u71 Z2007 71),(R (R Z5541 u93 93) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2956 121),(R Z6568 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z272,(R Z4101 u78 78),(R Z7197 u40 40),Z272⟩,⟨Z1355,(R Z4980 u78 78),(R Z7844 u40 40),Z1355⟩,⟨(R u107 Z2269 107),(R Z5737 u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3231,(R (R Z6754 u28 28) u68 68),Z3231,Z3231⟩⟩,⟨⟨(R Z540 u76 76),Z4422,Z7366,(R Z540 u76 76)⟩,⟨Z1634,(R Z5267 u127 127),Z1634,Z1634⟩,⟨Z2493,Z6044,Z2493,Z2493⟩,⟨Z3472,(R (R Z6849 u68 68) u99 99),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4743 u12 12) u76 76) u78 78),Z7518,(R u1 Z814 1)⟩,⟨Z1827,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1827,Z1827⟩,⟨Z2722,(R Z6312 u28 28),Z2722,Z2722⟩,⟨Z3715,Z6938,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3997 u12 12) u76 76),Z7104,(R u65 Z32 65)⟩,⟨Z1118,(R (R Z4881 u12 12) u76 76),(R Z7718 u40 40),Z1118⟩,⟨(R u57 Z2093 57),(R (R Z5577 u93 93) u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3029 57),(R Z6644 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4247,Z7242,(R u71 Z329 71)⟩,⟨Z1381,(R Z5010 u78 78),Z1381,Z1381⟩,⟨(R Z2318 u46 46),(R Z5788 u127 127),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3325,(R (R Z6786 u68 68) u99 99),Z3325,Z3325⟩⟩,⟨⟨(R Z651 u93 93),Z4496,(R Z7404 u99 99),(R Z651 u93 93)⟩,⟨Z1656,(R Z5315 u90 90),Z1656,Z1656⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6120,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3568,(R Z6871 u68 68),Z3568,Z3568⟩⟩,⟨⟨Z864,(R (R (R Z4783 u12 12) u76 76) u127 127),(R Z7578 u28 28),Z864⟩,⟨Z1874,(R Z5442 u127 127),Z1874,Z1874⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6392,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3762,Z6976,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4030 u12 12) u76 76),(R Z7131 u28 28),(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),(R Z4932 u78 78),(R Z7744 u28 28),(R u7 Z1146 7)⟩,⟨(R Z2159 u46 46),(R Z5616 u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3107,(R Z6716 u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4311 u90 90) u127 127),(R (R Z7273 u40 40) u99 99),(R u65 Z418 65)⟩,⟨Z1464,(R (R Z5050 u78 78) u127 127),Z1464,Z1464⟩,⟨Z2401,Z5886,Z2401,Z2401⟩,⟨Z3375,(R Z6807 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z720 7),(R Z4587 u127 127),(R Z7447 u28 28),(R u7 Z720 7)⟩,⟨(R Z1706 u99 99),(R (R (R Z5339 u90 90) u93 93) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2613,Z6188,Z2613,Z2613⟩,⟨Z3611,Z6889,Z3611,Z3611⟩⟩,⟨⟨(R Z969 u87 87),(R (R Z4802 u12 12) u76 76),Z7599,(R Z969 u87 87)⟩,⟨Z1924,(R Z5472 u127 127),Z1924,Z1924⟩,⟨Z2842,(R Z6456 u28 28),Z2842,Z2842⟩,⟨Z3829,(R Z7009 u99 99),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4064 u78 78),(R Z7165 u40 40),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1239 57),(R Z4956 u78 78),Z7773,(R u57 Z1239 57)⟩,⟨(R u107 Z2221 107),(R Z5671 u127 127),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u62 Z3181 62),(R Z6737 u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4371 u93 93),Z7309,(R Z462 u12 12)⟩,⟨Z1569,(R Z5224 u93 93),Z1569,Z1569⟩,⟨(R Z2451 u127 127),(R Z5988 u68 68),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3428,(R Z6830 u68 68),Z3428,Z3428⟩⟩,⟨⟨Z761,Z4702,(R Z7496 u40 40),Z761⟩,⟨Z1756,(R (R Z5369 u90 90) u117 117),Z1756,Z1756⟩,⟨(R u56 Z2671 56),Z6252,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3653,(R Z6912 u40 40),Z3653,Z3653⟩⟩,⟨⟨Z1038,(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127),Z7627,Z1038⟩,⟨Z1966,(R Z5513 u93 93),Z1966,Z1966⟩,⟨(R u57 Z2933 57),(R Z6515 u40 40),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3868,(R Z7058 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z3975 u12 12) u76 76) u78 78),Z7082,(R u65 Z20 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z4855 u12 12) u76 76) u117 117),(R (R Z7692 u28 28) u40 40),(R Z1101 u30 30)⟩,⟨(R u71 Z2019 71),(R (R Z5547 u93 93) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2960 121),(R Z6584 u40 40),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4114 u78 78),Z7209,(R Z296 u72 72)⟩,⟨Z1361,(R Z4986 u78 78),Z1361,Z1361⟩,⟨(R u107 Z2274 107),(R Z5752 u127 127),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3235 u64 64),(R Z6758 u68 68),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z606,Z4444,(R Z7377 u99 99),Z606⟩,⟨Z1640,Z5287,Z1640,Z1640⟩,⟨Z2499,Z6060,Z2499,Z2499⟩,⟨Z3512,(R (R Z6856 u68 68) u99 99),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4749 u12 12) u76 76) u78 78),(R Z7523 u28 28),(R u1 Z825 1)⟩,⟨Z1838,(R Z5421 u93 93),Z1838,Z1838⟩,⟨Z2732,Z6328,Z2732,Z2732⟩,⟨Z3737,Z6942,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4002 u12 12) u76 76),Z7112,(R u1 Z36 1)⟩,⟨Z1124,(R (R Z4887 u12 12) u76 76),(R Z7723 u40 40),Z1124⟩,⟨(R u121 Z2115 121),Z5588,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6660,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4262 u90 90),(R Z7248 u28 28),(R u7 Z336 7)⟩,⟨Z1390,(R (R Z5017 u78 78) u117 117),Z1390,Z1390⟩,⟨Z2334,(R Z5831 u127 127),Z2334,Z2334⟩,⟨Z3333,(R Z6793 u68 68),Z3333,Z3333⟩⟩,⟨⟨Z663,(R Z4539 u117 117),Z7415,Z663⟩,⟨(R u1 Z1663 1),(R Z5320 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),Z6136,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3574,(R (R Z6875 u40 40) u68 68),Z3574,Z3574⟩⟩,⟨⟨(R u114 Z909 114),(R (R (R Z4787 u12 12) u76 76) u90 90),Z7584,(R u114 Z909 114)⟩,⟨Z1888,Z5452,Z1888,Z1888⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z6412 u28 28),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,⟨Z3787,Z6984,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4036 u12 12) u76 76) u117 117),(R Z7135 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z1187 20),(R (R (R Z4938 u78 78) u90 90) u93 93),(R (R (R Z7749 u28 28) u40 40) u99 99),(R u20 Z1187 20)⟩,⟨Z2164,(R Z5631 u127 127),Z2164,Z2164⟩,⟨Z3117,(R Z6720 u68 68),Z3117,Z3117⟩⟩,⟨⟨(R u65 Z427 65),Z4318,Z7288,(R u65 Z427 65)⟩,⟨(R Z1472 u30 30),(R Z5193 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2409,Z5930,Z2409,Z2409⟩,⟨Z3384,(R (R Z6811 u68 68) u99 99),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z733 71),(R Z4636 u117 117),(R Z7454 u99 99),(R u71 Z733 71)⟩,⟨Z1734,(R Z5344 u90 90),Z1734,Z1734⟩,⟨Z2629,Z6200,Z2629,Z2629⟩,⟨Z3616,Z6893,Z3616,Z3616⟩⟩,⟨⟨(R u20 Z976 20),(R (R Z4808 u12 12) u76 76),Z7608,(R u20 Z976 20)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5487 u127 127),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6472,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3837,Z7032,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4074 u78 78),Z7172,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1253 57),(R (R Z4962 u78 78) u117 117),(R (R Z7798 u40 40) u99 99),(R u57 Z1253 57)⟩,⟨(R u107 (R Z2236 u99 99) 107),(R Z5698 u117 117),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨(R u126 Z3198 126),(R (R Z6741 u68 68) u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4383 u93 93),(R Z7325 u99 99),(R (R Z490 u76 76) u90 90)⟩,⟨Z1579,(R Z5246 u127 127),Z1579,Z1579⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6004 u68 68) u99 99),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3445,(R Z6835 u68 68),Z3445,Z3445⟩⟩,⟨⟨Z774,(R Z4716 u117 117),Z7501,Z774⟩,⟨Z1766,(R Z5375 u90 90),Z1766,Z1766⟩,⟨(R u20 Z2675 20),Z6264,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3665,(R Z6922 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z1047,(R (R Z4830 u12 12) u76 76),Z7637,Z1047⟩,⟨Z1972,(R Z5519 u93 93),Z1972,Z1972⟩,⟨(R u57 Z2938 57),Z6525,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3876,Z7062,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z3985 u12 12) u76 76) u90 90),Z7092,(R u65 Z24 65)⟩,⟨Z1106,(R (R Z4861 u12 12) u76 76),Z7703,Z1106⟩,⟨(R Z2078 u72 72),(R Z5561 u93 93),(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6600,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4119 u78 78) u127 127),Z7221,(R u7 Z305 7)⟩,⟨Z1369,(R Z4991 u78 78),Z1369,Z1369⟩,⟨Z2285,(R Z5767 u127 127),Z2285,Z2285⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6764 u68 68),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z620,(R Z4456 u117 117),Z7384,Z620⟩,⟨Z1646,(R Z5297 u127 127),Z1646,Z1646⟩,⟨Z2503,(R Z6076 u99 99),Z2503,Z2503⟩,⟨Z3522,(R Z6862 u68 68),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4771 u12 12) u76 76),Z7533,(R u65 Z840 65)⟩,⟨Z1856,(R (R Z5427 u93 93) u117 117),Z1856,Z1856⟩,⟨Z2741,Z6352,Z2741,Z2741⟩,⟨Z3750,(R Z6954 u40 40),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4011 u12 12) u76 76),(R Z7121 u99 99),(R u1 Z40 1)⟩,⟨Z1128,(R (R (R Z4897 u12 12) u76 76) u127 127),(R (R Z7734 u28 28) u99 99),Z1128⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5601,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6680 u40 40),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4275 u90 90),(R Z7255 u28 28),(R u7 Z342 7)⟩,⟨Z1427,(R (R Z5032 u78 78) u117 117),Z1427,Z1427⟩,⟨Z2345,(R Z5843 u117 117),Z2345,Z2345⟩,⟨Z3341,(R Z6797 u68 68),Z3341,Z3341⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4558,Z7419,(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1674 1),(R (R Z5327 u90 90) u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u114 Z2599 114),(R Z6152 u40 40),(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3591,(R Z6879 u68 68),Z3591,Z3591⟩⟩,⟨⟨(R u20 Z922 20),(R (R (R Z4792 u12 12) u76 76) u90 90),(R Z7589 u28 28),(R u20 Z922 20)⟩,⟨Z1897,(R Z5460 u117 117),Z1897,Z1897⟩,⟨(R u56 Z2827 56),Z6428,(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3805,Z6990,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4046 u12 12) u76 76) u127 127),(R Z7147 u40 40),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u56 Z1197 56),(R (R Z4944 u78 78) u90 90),(R (R Z7753 u28 28) u99 99),(R u56 Z1197 56)⟩,⟨Z2175,Z5645,Z2175,Z2175⟩,⟨(R Z3121 u122 122),(R (R Z6724 u68 68) u99 99),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z436,Z4340,(R Z7297 u28 28),Z436⟩,⟨Z1554,(R (R Z5204 u90 90) u117 117),Z1554,Z1554⟩,⟨(R Z2426 u43 43),(R Z5956 u68 68),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3390,(R Z6816 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z742 71),(R Z4647 u127 127),(R (R Z7469 u40 40) u99 99),(R u71 Z742 71)⟩,⟨(R u114 Z1741 114),(R (R Z5351 u90 90) u127 127),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2648,(R Z6216 u40 40),Z2648,Z2648⟩,⟨Z3632,Z6897,Z3632,Z3632⟩⟩,⟨⟨(R u20 Z983 20),(R (R (R Z4814 u12 12) u76 76) u93 93),(R Z7614 u99 99),(R u20 Z983 20)⟩,⟨Z1952,(R Z5493 u127 127),Z1952,Z1952⟩,⟨(R u56 Z2882 56),Z6488,(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3858,(R Z7043 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z262,(R Z4082 u78 78),Z7180,Z262⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z4969 u78 78) u93 93),(R Z7809 u40 40),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 (R Z2240 u99 99) 107),(R Z5713 u117 117),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨(R u126 Z3203 126),(R Z6745 u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4404 u93 93),(R Z7343 u28 28),(R Z514 u12 12)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5256,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2482,(R (R Z6012 u40 40) u68 68),Z2482,Z2482⟩,⟨Z3452,(R (R Z6840 u28 28) u68 68),Z3452,Z3452⟩⟩,⟨⟨Z782,(R (R (R Z4734 u12 12) u76 76) u78 78),Z7508,Z782⟩,⟨Z1788,(R (R Z5381 u90 90) u127 127),Z1788,Z1788⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6277,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3672,Z6926,Z3672,Z3672⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z4836 u12 12) u76 76),(R Z7646 u28 28),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1976,(R Z5525 u93 93),Z1976,Z1976⟩,⟨(R u57 Z2943 57),(R Z6535 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3880,Z7068,Z3880,Z3880⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35787 ok35787)
