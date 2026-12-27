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
private def s35544 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408255) (lf 8191327236412815376420) (lf 90117)) (node (lf 1417261) (lf 136354475212896) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 138000520839176) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 127555697704968) (lf 811091) (lf 811091))) (node (node (lf 1400971) (lf 136348502523944) (lf 114361961480254) (lf 1400971)) (node (lf 1387172460461703204) (lf 7379517379178834346028) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332287332425) (lf 1130493677161185312) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826975227999) (lf 936842190377009164) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12282224791) (lf 1035933476740448320) (lf 12282224791) (lf 12282224791)) (node (lf 105565935550622) (lf 1116992771199549494) (lf 105565935550622) (lf 105565935550622)) (node (lf 123710025212113) (lf 1130511271360757822) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178789) (lf 8191327227616722354196) (lf 3178789) (lf 3178789))) (node (node (lf 3422871587) (lf 116559775957036) (lf 3422871587) (lf 3422871587)) (node (lf 98531217785703672605851654) (lf 105561572851776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500754985) (lf 855766396733407240) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375445) (lf 738678304516898848) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597573) (lf 1105972) (lf 999900283486847014) (lf 1597573)) (node (lf 97318390243469) (lf 126450682724392) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085556937) (lf 1130491476795719692) (lf 123709085556937) (lf 123709085556937)) (node (lf 958549) (lf 114362765885448) (lf 958549) (lf 958549))) (node (node (lf 647179) (lf 1116987273641295883) (lf 118761215950936) (lf 647179)) (node (lf 105015777091735) (lf 7822338316140471222316) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794139) (lf 1130507971080994852) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 7969903243938975268876) (lf 3252619) (lf 3252619))) (node (node (lf 12684845205) (lf 112159515033676) (lf 12684845205) (lf 12684845205)) (node (lf 106115557171377) (lf 954863185017077814) (lf 106115557171377) (lf 106115557171377)) (node (lf 9445746397716005126304) (lf 138002669584458) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3178801) (lf 6493992586751244533782) (lf 3178801) (lf 3178801))) (node (node (lf 29140078370853) (lf 12214288438) (lf 29140078370853) (lf 29140078370853)) (node (lf 119311039013061) (lf 954875278302806092) (lf 119311039013061) (lf 119311039013061)) (node (lf 109412288176133265261609034) (lf 101165807435784) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3318163) (lf 999900283084193824) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 14630469643) (lf 8781695105466144456742) (lf 1409392645)) (node (lf 3154468903) (lf 105560230330408) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 1130494775867523092) (lf 14698569923) (lf 14698569923)) (node (lf 13872496543863466164312) (lf 828743704692031500) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3288473609) (lf 136347495333899) (lf 999906875724578884) (lf 3288473609)) (node (lf 136352328261814) (lf 1035922480751755308) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305051) (lf 1130531060959739942) (lf 15101305051) (lf 15101305051)) (node (lf 3293449) (lf 936836693355659284) (lf 3293449) (lf 3293449))) (node (node (lf 2214846487) (lf 1117015861950873696) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 1008916274136809530) (lf 5033746499) (lf 5033746499)) (node (lf 15906709701) (lf 765688905285599240) (lf 15906709701) (lf 15906709701)) (node (lf 3473723) (lf 882806692101259286) (lf 3473723) (lf 3473723))) (node (node (lf 88859811120685952352403462) (lf 109964048269376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385855918090) (lf 116556689129556) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7449960551) (lf 1044925280483049480) (lf 7449960551) (lf 7449960551)) (node (lf 3457387) (lf 8560289137286418513952) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1237127) (lf 94567328481320) (lf 1071957878195994672) (lf 1237127)) (node (lf 3288670225) (lf 1035947767908483112) (lf 3288670225) (lf 3288670225)) (node (lf 990910679573217476) (lf 1130534358420930582) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1007707) (lf 936831195260567564) (lf 1007707) (lf 1007707))) (node (node (lf 12013756563) (lf 100064014286859) (lf 1044953867785797702) (lf 12013756563)) (node (lf 35738356244535) (lf 1035947767908483124) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913288357382577569822) (lf 1130507971886301232) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3293461) (lf 114361558532116) (lf 3293461) (lf 3293461))) (node (node (lf 12819095703) (lf 475176) (lf 12819095703) (lf 12819095703)) (node (lf 11953868501719538221060) (lf 123152416636986) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 108203214782563847118798886) (lf 855765297221763080) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162439) (lf 999881586957139990) (lf 3162439) (lf 3162439))) (node (node (lf 57727649128457) (lf 126457528238156) (lf 57727649128457) (lf 57727649128457)) (node (lf 121510062301387) (lf 137998776573974) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449976881) (lf 1071950177184858120) (lf 7449976881) (lf 7449976881)) (node (lf 3424633) (lf 7010555471708161441828) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548871) (lf 1105931) (lf 828755801064947750) (lf 548871)) (node (lf 24741897609229) (lf 16643981418) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 16844898312) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 972881979022753800) (lf 2056439) (lf 2056439))) (node (node (lf 9887797105876965343236) (lf 8456044555) (lf 107764488126532) (lf 9887797105876965343236)) (node (lf 1499191) (lf 918828887084318764) (lf 1499191) (lf 1499191)) (node (lf 1549291054346960968) (lf 138001058627616) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 14093884496544902529118) (lf 7969786150348663422988) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 50031738707987) (lf 1116998270033264704) (lf 50031738707987) (lf 50031738707987)) (node (lf 175926223028272) (lf 8265006136212335362102) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025113761) (lf 1130522266477199422) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211559) (lf 936833394954944534) (lf 3211559) (lf 3211559))) (node (node (lf 11208532131) (lf 136350985551916) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 918844283602698312) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 114359275798536) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539285) (lf 747685503771656224) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597575) (lf 1105978) (lf 882796791127900198) (lf 1597575)) (node (lf 103915460010125) (lf 1035927976698888232) (lf 103915460010125) (lf 103915460010125)) (node (lf 123159329751240) (lf 1130500272888872972) (lf 123159329751240) (lf 123159329751240)) (node (lf 8121147495) (lf 127557308317704) (lf 8121147495) (lf 8121147495))) (node (node (lf 647215) (lf 100064886702132) (lf 1044953873154637912) (lf 647215)) (node (lf 105015642841239) (lf 8265096202707324796972) (lf 105015642841239) (lf 105015642841239)) (node (lf 50033349713947) (lf 1130525563267301412) (lf 50033349713947) (lf 50033349713947)) (node (lf 3318163) (lf 5903633724897170210836) (lf 3318163) (lf 3318163))) (node (node (lf 12684894349) (lf 1035944471588290644) (lf 12684894349) (lf 12684894349)) (node (lf 141300197695665) (lf 1035927976967716918) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181492323) (lf 118761215402072) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 8191093041535610290198) (lf 3375413) (lf 3375413))) (node (node (lf 94569074278532) (lf 119858981978166) (lf 94569074278532) (lf 94569074278532)) (node (lf 118761216090308) (lf 9150566957436944203852) (lf 118761216090308) (lf 118761216090308)) (node (lf 109412288176132714901618730) (lf 972865486348091400) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3440993) (lf 936856485370560544) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630814725) (lf 15033524320) (lf 8560081977201117233194) (lf 4630814725)) (node (lf 7449468967) (lf 109958276907048) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 1130493676490096662) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956300009) (lf 7453151215494289850380) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1812111379) (lf 9329164340) (lf 972891881875374148) (lf 1812111379)) (node (lf 16644571321) (lf 981884780365135924) (lf 16644571321) (lf 16644571321)) (node (lf 15101305045) (lf 101166479269930) (lf 15101305045) (lf 15101305045)) (node (lf 3244301) (lf 936838892378947604) (lf 3244301) (lf 3244301))) (node (node (lf 4228112411) (lf 1117019160485757030) (lf 4228112411) (lf 4228112411)) (node (lf 6644392003) (lf 1008918473160097850) (lf 6644392003) (lf 6644392003)) (node (lf 129757943185604) (lf 882782497342062600) (lf 129757943185604) (lf 129757943185604)) (node (lf 3244351) (lf 999900282413105174) (lf 3244351) (lf 3244351))) (node (node (lf 1035927981061849222) (lf 12885770304) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8043708269824413548682) (lf 1035947768177016922) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523735143) (lf 101166210138120) (lf 8523735143) (lf 8523735143)) (node (lf 3375473) (lf 7010510435711887654948) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9740061023700435124228) (lf 100064886702120) (lf 7969876242132420296752) (lf 9740061023700435124228)) (node (lf 12886352044) (lf 1035951066443415592) (lf 12886352044) (lf 12886352044)) (node (lf 14564352151) (lf 1130496975293464602) (lf 14564352151) (lf 14564352151)) (node (lf 208915397509228) (lf 720652910891106316) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1243022085866012676) (lf 119855827861562) (lf 8560262138778398425162) (lf 1243022085866012676)) (node (lf 34638576148527) (lf 123152416636980) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321375) (lf 1130522265537675312) (lf 15101321375) (lf 15101321375)) (node (lf 3277079) (lf 7969876226739257507860) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 14227767336) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 8456585274) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143526567) (lf 114359141564424) (lf 131407143526567) (lf 131407143526567)) (node (lf 3293511) (lf 999913476552638486) (lf 3293511) (lf 3293511))) (node (node (lf 32438747504683) (lf 119860995244116) (lf 32438747504683) (lf 32438747504683)) (node (lf 112713566560397) (lf 138002266234954) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317522370608) (lf 96761721257992) (lf 202317522370608) (lf 202317522370608)) (node (lf 3539321) (lf 936845490522554404) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286739) (lf 105562176487435) (lf 7969786164642314584102) (lf 286739)) (node (lf 11068532859376786292748) (lf 981879282806915112) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14966989007) (lf 16846028808) (lf 14966989007) (lf 14966989007)) (node (lf 2056419) (lf 114362363183112) (lf 2056419) (lf 2056419))) (node (node (lf 13758472325) (lf 94567060160556) (lf 13960151110) (lf 13758472325)) (node (lf 65425170161703) (lf 8043645201829859950636) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101272265) (lf 1130514567882424352) (lf 15101272265) (lf 15101272265)) (node (lf 17249018049) (lf 1044936278015803404) (lf 17249018049) (lf 17249018049))) (node (node (lf 85232590957989897410068490) (lf 1035937874518523976) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691421873) (lf 7527172402059630149686) (lf 106115691421873) (lf 106115691421873)) (node (lf 123709890896033) (lf 138002669535300) (lf 123709890896033) (lf 123709890896033)) (node (lf 3457321) (lf 828750302432985110) (lf 3457321) (lf 3457321))) (node (node (lf 11476983971) (lf 13422362676) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745223) (lf 1008916274808094792) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835915977) (lf 792718200033984520) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359067) (lf 7231916398394055458848) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335443) (lf 13422878792) (lf 114360349933606) (lf 1335443)) (node (lf 8707655931444491223180) (lf 112155286781992) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5704933395) (lf 137998105100300) (lf 5704933395) (lf 5704933395)) (node (lf 7986798647) (lf 1071984262045827080) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302663) (lf 112159514787892) (lf 8191237178713918963774) (lf 1302663)) (node (lf 7010591510958326464662) (lf 8265123224305089069100) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765696388194831515674) (lf 138001058676774) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3482023) (lf 675621312663830548) (lf 3482023) (lf 3482023))) (node (node (lf 846764701211852940) (lf 1035947770391609434) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 9445602264933595545776) (lf 900825483422728250) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859779) (lf 1130531064315183192) (lf 1859779) (lf 1859779)) (node (lf 3522869) (lf 936839992024809494) (lf 3522869) (lf 3522869))) (node (node (lf 30239724216359) (lf 12214845494) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 1035940071595622476) (lf 1663051) (lf 1663051)) (node (lf 7315742765) (lf 792723697592205320) (lf 7315742765) (lf 7315742765)) (node (lf 3359079) (lf 972865486348402720) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074183301) (lf 868363) (lf 8781505956480817807402) (lf 11074183301)) (node (lf 3288719401) (lf 112157300195368) (lf 3288719401) (lf 3288719401)) (node (lf 12544308434414017740820) (lf 101165137092630) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 136904835801273) (lf 8559955859918876213260) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3422773267) (lf 900819990092513334) (lf 114362765885510) (lf 3422773267)) (node (lf 11585104751532957909034) (lf 7114014772) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810645) (lf 138000118366250) (lf 1810645) (lf 1810645)) (node (lf 3162383) (lf 747678906701889556) (lf 3162383) (lf 3162383))) (node (node (lf 6375858207) (lf 136348770959466) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 1008922871206674490) (lf 14161633475) (lf 14161633475)) (node (lf 129757942939812) (lf 972854491231649800) (lf 129757942939812) (lf 129757942939812)) (node (lf 3375425) (lf 882787995034877974) (lf 3375425) (lf 3375425))) (node (node (lf 22542605918217) (lf 123158724870216) (lf 22542605918217) (lf 22542605918217)) (node (lf 981897982089117834) (lf 1035951066711900256) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826438324303) (lf 114360349671432) (lf 69826438324303) (lf 69826438324303)) (node (lf 3359091) (lf 8560036937906308562980) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9740205152083120300038) (lf 105562444922920) (lf 999895880608301104) (lf 9740205152083120300038)) (node (lf 1466419) (lf 126452293746728) (lf 1466419) (lf 1466419)) (node (lf 14967005335) (lf 1130507970409906202) (lf 14967005335) (lf 14967005335)) (node (lf 2056381) (lf 936838891842076684) (lf 2056381) (lf 2056381))) (node (node (lf 116558232961156) (lf 9060565050) (lf 8781695132953935151192) (lf 116558232961156)) (node (lf 96111964126363120197550110) (lf 8456585268) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843297) (lf 1130534360165761072) (lf 1843297) (lf 1843297)) (node (lf 3195163) (lf 999880487445512212) (lf 3195163) (lf 3195163))) (node (node (lf 12953329823) (lf 868392) (lf 12953329823) (lf 12953329823)) (node (lf 14295867589) (lf 9150485886046581620800) (lf 14295867589) (lf 14295867589)) (node (lf 1108013067185963174) (lf 1071938082556772360) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3162443) (lf 8560289131788860375062) (lf 3162443) (lf 3162443))) (node (node (lf 90067113590792198824411146) (lf 136353669906516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301325) (lf 137998104625160) (lf 121510062301325) (lf 121510062301325)) (node (lf 958547) (lf 1044931877552914440) (lf 958547) (lf 958547)) (node (lf 3391869) (lf 855785095276511268) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1106053) (lf 1138728) (lf 101166210400294) (lf 1106053)) (node (lf 95119232770189) (lf 1116987273641295912) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 138004682096648) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 13959217160) (lf 1859763) (lf 1859763))) (node (node (lf 253969) (lf 864785690750451723) (lf 130854232637510) (lf 253969)) (node (lf 105015777091763) (lf 8265042159511796252716) (lf 105015777091763) (lf 105015777091763)) (node (lf 136904298930389) (lf 1130494776941264932) (lf 136904298930389) (lf 136904298930389)) (node (lf 3187075) (lf 114358605103116) (lf 3187075) (lf 3187075))) (node (node (lf 10805797013) (lf 1008918476045942860) (lf 10805797013) (lf 10805797013)) (node (lf 141300197744825) (lf 918834387998048310) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345375905) (lf 138002265882694) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260715) (lf 8191075027137100775446) (lf 3260715) (lf 3260715))) (node (node (lf 15235113123) (lf 15435874356) (lf 15235113123) (lf 15235113123)) (node (lf 57729259970569) (lf 109959619362888) (lf 57729259970569) (lf 57729259970569)) (node (lf 59930564976683) (lf 114359544266760) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539291) (lf 882806692772347936) (lf 3539291) (lf 3539291)))) (node (node (node (lf 872488965) (lf 14228185172) (lf 972891879862108198) (lf 872488965)) (node (lf 3288719403) (lf 7114014760) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 1130534357749841932) (lf 14295916691) (lf 14295916691)) (node (lf 2023655) (lf 6051198665889813790732) (lf 2023655) (lf 2023655))) (node (node (lf 1140957193) (lf 126453166161972) (lf 972891881472720958) (lf 1140957193)) (node (lf 9076653869361651826838) (lf 1008900881645305900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675210) (lf 1130514568285077542) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178761) (lf 828747003763834900) (lf 3178761) (lf 3178761))) (node (node (lf 990895282450497676) (lf 119855828156506) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 9445602263833815416992) (lf 1116998268757737530) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15638225093) (lf 675616911396012040) (lf 15638225093) (lf 15638225093)) (node (lf 3522871) (lf 7231916392896497319958) (lf 3522871) (lf 3522871))) (node (node (lf 88858040197222780681601030) (lf 15033172026) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979639883) (lf 1008922871877861460) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941709) (lf 90164651393032) (lf 1941709) (lf 1941709)) (node (lf 3228009) (lf 972891879459455008) (lf 3228009) (lf 3228009)))) (node (node (node (lf 73735) (lf 1106046) (lf 855785096081817648) (lf 73735)) (node (lf 3288703017) (lf 116555346772008) (lf 3288703017) (lf 3288703017)) (node (lf 117112149942421) (lf 137998776188950) (lf 117112149942421) (lf 117112149942421)) (node (lf 1121531562716496056) (lf 6493929530858903093260) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12013707411) (lf 100064887128118) (lf 122059750096966) (lf 12013707411)) (node (lf 12953559213) (lf 1008916274136809524) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451407) (lf 1130525563669954602) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293455) (lf 7453277320681902964756) (lf 3293455) (lf 3293455))) (node (node (lf 14966595743) (lf 136348771008632) (lf 14966595743) (lf 14966595743)) (node (lf 42336097181763) (lf 119853881704506) (lf 42336097181763) (lf 42336097181763)) (node (lf 57731273252903) (lf 738671705165299720) (lf 57731273252903) (lf 57731273252903)) (node (lf 3547567) (lf 8191237156723686408214) (lf 3547567) (lf 3547567))) (node (node (lf 57727112241161) (lf 13422805064) (lf 57727112241161) (lf 57727112241161)) (node (lf 1495254455082893324) (lf 1117019159479009382) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 16040902862) (lf 792726996127137800) (lf 16040902862) (lf 16040902862)) (node (lf 3539315) (lf 765702101304426532) (lf 3539315) (lf 3539315)))) (node (node (node (lf 352267) (lf 126452897726504) (lf 8560262124484747264048) (lf 352267)) (node (lf 3959840803) (lf 864785690750517292) (lf 3959840803) (lf 3959840803)) (node (lf 135254427451542) (lf 138002669191194) (lf 135254427451542) (lf 135254427451542)) (node (lf 1941725) (lf 828753600296828940) (lf 1941725) (lf 1941725))) (node (node (lf 1252030385236402182) (lf 8456192011) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 106115691372703) (lf 918834384642457654) (lf 106115691372703) (lf 106115691372703)) (node (lf 193520556818464) (lf 13960151163) (lf 193520556818464) (lf 193520556818464)) (node (lf 3178785) (lf 8560199058696801173524) (lf 3178785) (lf 3178785))) (node (node (lf 1335331) (lf 11543199788) (lf 1335331) (lf 1335331)) (node (lf 7822338331541218279556) (lf 981890278997311552) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8121032807) (lf 747680004065902600) (lf 8121032807) (lf 8121032807)) (node (lf 3375437) (lf 7969741122048971030554) (lf 3375437) (lf 3375437))) (node (node (lf 94569476931722) (lf 136354072559706) (lf 94569476931722) (lf 94569476931722)) (node (lf 8707854109071898132676) (lf 137999446966280) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974931) (lf 12348604424) (lf 974931) (lf 974931)) (node (lf 3506557) (lf 1044936279626416164) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 8560262117887677497380) (lf 155653)) (node (lf 26941055131685) (lf 15033417824) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 16845832200) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 130854232637448) (lf 811059) (lf 811059))) (node (node (lf 1663115) (lf 136347495235595) (lf 972881985465417790) (lf 1663115)) (node (lf 1387172460461703188) (lf 819749697295401004) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526963769429) (lf 1130494776672829472) (lf 66526963769429) (lf 66526963769429)) (node (lf 69826975227967) (lf 7969759128750899150860) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 819742003734659206) (lf 105562176831552) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819284126) (lf 100064014319670) (lf 12819284126) (lf 12819284126)) (node (lf 123710025179345) (lf 138001460543550) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195173) (lf 8560262109091584475156) (lf 3195173) (lf 3195173))) (node (node (lf 6644097059) (lf 119858310889516) (lf 6644097059) (lf 6644097059)) (node (lf 12027736542807803314182) (lf 1116998269160849472) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8121032777) (lf 882787994900283400) (lf 8121032777) (lf 8121032777)) (node (lf 3391829) (lf 936838893184253984) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1138823) (lf 1138740) (lf 1044936279760633894) (lf 1138823)) (node (lf 130304007577765) (lf 8456142888) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229322191048) (lf 1130493675819008012) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 958517) (lf 972888576092618760) (lf 958517) (lf 958517))) (node (node (lf 253959) (lf 1116987274916986924) (lf 122059750834270) (lf 253959)) (node (lf 135802505339063) (lf 8043699245025388494892) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232909905995) (lf 1130511269615927332) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260675) (lf 1044949472155336716) (lf 3260675) (lf 3260675))) (node (node (lf 12684845197) (lf 1117004867103031372) (lf 12684845197) (lf 12684845197)) (node (lf 106115557171361) (lf 981884782781349942) (lf 106115557171361) (lf 106115557171361)) (node (lf 9445746397715736690848) (lf 1130522267282505802) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3211569) (lf 738672806958759958) (lf 3211569) (lf 3211569))) (node (node (lf 10773096719422698307588) (lf 109963377180726) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 128107132035269) (lf 954875279644983372) (lf 128107132035269) (lf 128107132035269)) (node (lf 109412288176133265261609002) (lf 882793492458504200) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3342687) (lf 1044936279357980704) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483134469) (lf 14630871130) (lf 7453277332776530870314) (lf 2483134469)) (node (lf 4228243499) (lf 105561572507688) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 1130507970007253012) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264583272) (lf 7010429357724455305228) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3288604689) (lf 136348770959412) (lf 1044942872669372484) (lf 3288604689)) (node (lf 136352328261814) (lf 1116987273641803820) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853205) (lf 1071947978631921702) (lf 14832853205) (lf 14832853205)) (node (lf 3326217) (lf 8191075026037589147668) (lf 3326217) (lf 3326217))) (node (node (lf 4228128799) (lf 123154631475296) (lf 4228128799) (lf 4228128799)) (node (lf 5570617411) (lf 1035937872303685690) (lf 5570617411) (lf 5570617411)) (node (lf 15906709669) (lf 792710503452475400) (lf 15906709669) (lf 15906709669)) (node (lf 3522875) (lf 101165136658454) (lf 3522875) (lf 3522875))) (node (node (lf 127005875298467) (lf 112163071557696) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 1117009264277127252) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523735147) (lf 1071946878649925640) (lf 8523735147) (lf 8523735147)) (node (lf 3506539) (lf 6272640672762163413028) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1368199) (lf 3489988619) (lf 8191210149419573297200) (lf 1368199)) (node (lf 4362477585) (lf 119853881704488) (lf 4362477585) (lf 4362477585)) (node (lf 990910679573217428) (lf 1130491477735243802) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1007675) (lf 7969669056758351577100) (lf 1007675) (lf 1007675))) (node (node (lf 14161240211) (lf 105562176487482) (lf 1044957166320730182) (lf 14161240211)) (node (lf 35738356244527) (lf 119853881704500) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101321435) (lf 138000521019440) (lf 15101321435) (lf 15101321435)) (node (lf 3162391) (lf 1044936278552674324) (lf 3162391) (lf 3162391))) (node (node (lf 14966579351) (lf 12885426216) (lf 14966579351) (lf 14966579351)) (node (lf 13490495683) (lf 126450951569466) (lf 13490495683) (lf 13490495683)) (node (lf 128108608643239) (lf 882786895388639240) (lf 128108608643239) (lf 128108608643239)) (node (lf 3211591) (lf 1044917583901933590) (lf 3211591) (lf 3211591))) (node (node (lf 10920940892388331929636) (lf 13691076684) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 130306155323595) (lf 137999045009434) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449944113) (lf 101166881308680) (lf 7449944113) (lf 7449944113)) (node (lf 3449251) (lf 7231916400593078714404) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155659) (lf 9060024331) (lf 828759099599880230) (lf 155659)) (node (lf 59926403964965) (lf 1032298) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449731143) (lf 138002265882632) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 1071961172301299720) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017446539126980612) (lf 9329164328) (lf 114362364133444) (lf 81000834017446539126980612)) (node (lf 34638307680295) (lf 981879282807029804) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272277) (lf 1130507970812559392) (lf 15101272277) (lf 15101272277)) (node (lf 14093884496544902529086) (lf 8560081960708442816524) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10404224882845061103626) (lf 105562176995392) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 175926223028256) (lf 864791191127326774) (lf 175926223028256) (lf 175926223028256)) (node (lf 141302345490593) (lf 1130525565012131902) (lf 141302345490593) (lf 141302345490593)) (node (lf 3227943) (lf 6051252714582900473878) (lf 3227943) (lf 3227943))) (node (node (lf 11476967587) (lf 11543756844) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964805) (lf 954873079279550536) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282196222757367775272) (lf 972859988789870600) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3178841) (lf 936839992695898144) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1204363) (lf 475147) (lf 936856485773213734) (lf 1204363)) (node (lf 130303739076749) (lf 100062672109608) (lf 130303739076749) (lf 130303739076749)) (node (lf 123159329734856) (lf 138001058463756) (lf 123159329734856) (lf 123159329734856)) (node (lf 8121147447) (lf 130855843250184) (lf 8121147447) (lf 8121147447))) (node (node (lf 81605370723245044590002182) (lf 9328607284) (lf 1071984267011932264) (lf 81605370723245044590002182)) (node (lf 100617327796375) (lf 954857686116761644) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696389844703002698) (lf 1130534359360454692) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3350935) (lf 6051207677487115059220) (lf 3350935) (lf 3350935))) (node (node (lf 14832377997) (lf 1117009264881107028) (lf 14832377997) (lf 14832377997)) (node (lf 141300197695649) (lf 1035927978309894198) (lf 141300197695649) (lf 141300197695649)) (node (lf 6913024035) (lf 138003609157726) (lf 6913024035) (lf 6913024035)) (node (lf 3391797) (lf 828753600967917590) (lf 3391797) (lf 3391797))) (node (node (lf 1368103) (lf 123157516910646) (lf 1368103) (lf 1368103)) (node (lf 127557309112516) (lf 981896877409255500) (lf 127557309112516) (lf 127557309112516)) (node (lf 1941613) (lf 1044923081459761160) (lf 1941613) (lf 1941613)) (node (lf 3490145) (lf 7969876233336327274528) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000375941) (lf 15436144742) (lf 909828291207708714) (lf 10000375941)) (node (lf 7449600047) (lf 954875276826345512) (lf 7449600047) (lf 7449600047)) (node (lf 12544308436063486623812) (lf 1130494776001740822) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 136905775325369) (lf 936830095748923404) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1812127763) (lf 100064886734902) (lf 999913479639646276) (lf 1812127763)) (node (lf 34638576115755) (lf 1008906378532012084) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305037) (lf 138001058709546) (lf 15101305037) (lf 15101305037)) (node (lf 3260685) (lf 8191093040436098662420) (lf 3260685) (lf 3260685))) (node (node (lf 6375596059) (lf 1117019160754192486) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 1035940071326974010) (lf 13624713411) (lf 13624713411)) (node (lf 129757943185572) (lf 76970511663112) (lf 129757943185572) (lf 129757943185572)) (node (lf 3277119) (lf 1044936278686892054) (lf 3277119) (lf 3277119))) (node (node (lf 126456052375686) (lf 136352327729216) (lf 126456052375686) (lf 126456052375686)) (node (lf 927853687049044106) (lf 1035947769519194202) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523735119) (lf 882796790993436680) (lf 8523735119) (lf 8523735119)) (node (lf 3408241) (lf 747687702794911780) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9740205138888510980100) (lf 9328607272) (lf 8191237171017337569328) (lf 9740205138888510980100)) (node (lf 1450156) (lf 123152416636968) (lf 1450156) (lf 1450156)) (node (lf 16577716441) (lf 1130500273828397082) (lf 16577716441) (lf 16577716441)) (node (lf 2105595) (lf 936836692818788364) (lf 2105595) (lf 2105595))) (node (node (lf 1243039678052057092) (lf 119856096297018) (lf 999917878491463768) (lf 1243039678052057092)) (node (lf 69823216705591) (lf 1117015860944044084) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967070927) (lf 1130525564072607792) (lf 14967070927) (lf 14967070927)) (node (lf 3293463) (lf 8191237155624174780436) (lf 3293463) (lf 3293463))) (node (node (lf 1297071879269629968) (lf 14630469672) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 13758963909) (lf 136347898544186) (lf 13758963909) (lf 13758963909)) (node (lf 1108016365787996386) (lf 972858889278226440) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3342663) (lf 1044949472826425366) (lf 3342663) (lf 3342663))) (node (node (lf 58827026571307) (lf 123159530176596) (lf 58827026571307) (lf 58827026571307)) (node (lf 121510062301381) (lf 16846028917) (lf 121510062301381) (lf 121510062301381)) (node (lf 202317522337840) (lf 909823886718533640) (lf 202317522337840) (lf 202317522337840)) (node (lf 3187075) (lf 7969786163542802956324) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548883) (lf 136348770959367) (lf 8560081975002093977638) (lf 548883)) (node (lf 11068532857727317475340) (lf 1008900880973791272) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040730831) (lf 138003205521416) (lf 16040730831) (lf 16040730831)) (node (lf 2056403) (lf 972885277557686280) (lf 2056403) (lf 2056403))) (node (node (lf 112711552835717) (lf 94567328596012) (lf 118759604551750) (lf 112711552835717)) (node (lf 65424633159703) (lf 864785693569187884) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711950553) (lf 138002669240352) (lf 16711950553) (lf 16711950553)) (node (lf 17248821441) (lf 882782497476739084) (lf 17248821441) (lf 17248821441))) (node (node (lf 14698143899) (lf 1035937874786959432) (lf 14698143899) (lf 14698143899)) (node (lf 106115691421857) (lf 900819988146356278) (lf 106115691421857) (lf 106115691421857)) (node (lf 141302345441489) (lf 1130522266879852612) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162411) (lf 7231844335302459260950) (lf 3162411) (lf 3162411))) (node (node (lf 12013854883) (lf 13690830900) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964745) (lf 1008916276150272072) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712016073) (lf 855768595756695560) (lf 16712016073) (lf 16712016073)) (node (lf 3391835) (lf 792721500045443104) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597587) (lf 13422911560) (lf 972868784883286054) (lf 1597587)) (node (lf 8707709976289488486540) (lf 119852807700520) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1745107) (lf 1130514566540247052) (lf 1745107) (lf 1745107)) (node (lf 16712130791) (lf 5534689831825006821388) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695879) (lf 119856096297012) (lf 114361960546366) (lf 1695879)) (node (lf 9076653869361651925158) (lf 8486484153190006341676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066955) (lf 1130507971215212582) (lf 122610245066955) (lf 122610245066955)) (node (lf 3514795) (lf 936831195797438484) (lf 3514795) (lf 3514795))) (node (node (lf 990879889287708812) (lf 119856096428122) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 9445602264933595545760) (lf 918839882200645690) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1859747) (lf 1130534362850115672) (lf 1859747) (lf 1859747)) (node (lf 3359031) (lf 7969741119849947774998) (lf 3359031) (lf 3359031))) (node (node (lf 56628540153895) (lf 13422362682) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829174317131) (lf 1117004865827848268) (lf 58829174317131) (lf 58829174317131)) (node (lf 893005) (lf 101166075904008) (lf 893005) (lf 893005)) (node (lf 3408231) (lf 1044923081460072480) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13221666949) (lf 1138794) (lf 7969876238833885413418) (lf 13221666949)) (node (lf 4362477615) (lf 1117004865827602472) (lf 4362477615) (lf 4362477615)) (node (lf 119311307530437) (lf 138001058545686) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153058410315186392) (lf 8781316788803793485836) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 5570256915) (lf 1008906381418037302) (lf 972888576092618822) (lf 5570256915)) (node (lf 11585104751532957909018) (lf 918839882200645684) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810637) (lf 1130514568553513002) (lf 1810637) (lf 1810637)) (node (lf 3211535) (lf 936839991890591764) (lf 3211535) (lf 3211535))) (node (node (lf 10805829787) (lf 8456585227) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 1035944469373550650) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 675621309442588680) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 7453367393773962166294) (lf 3408193) (lf 3408193))) (node (node (lf 57727112241189) (lf 126457259802696) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 1035951068054077536) (lf 1679437) (lf 1679437)) (node (lf 69826438291535) (lf 972868784883023880) (lf 69826438291535) (lf 69826438291535)) (node (lf 3391859) (lf 8781397866791225835556) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1138699) (lf 109960223064104) (lf 1044931877553094704) (lf 1138699)) (node (lf 3691421747) (lf 136347495776296) (lf 3691421747) (lf 3691421747)) (node (lf 135254830153938) (lf 1130511268944838682) (lf 135254830153938) (lf 135254830153938)) (node (lf 2105581) (lf 7969732107153134878732) (lf 2105581) (lf 2105581))) (node (node (lf 1237015) (lf 7114014731) (lf 1237015) (lf 1237015)) (node (lf 96114251527134608856825886) (lf 136347898544180) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332690018337) (lf 138001461477438) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244315) (lf 1044916484390305812) (lf 3244315) (lf 3244315))) (node (node (lf 15100813471) (lf 16643981352) (lf 15100813471) (lf 15100813471)) (node (lf 117111747289221) (lf 8265096213702441074752) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365787996326) (lf 693636807732150280) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3195211) (lf 6272631660065350516762) (lf 3195211) (lf 3195211))) (node (node (lf 90068884478223274941366282) (lf 14228111444) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323533) (lf 137998641561608) (lf 130306155323533) (lf 130306155323533)) (node (lf 958515) (lf 1071953475719790600) (lf 958515) (lf 958515)) (node (lf 3416479) (lf 882806693040783396) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138821) (lf 11543830572) (lf 909828290939273254) (lf 1138821)) (node (lf 130303739125925) (lf 94566456066088) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071978771065200842) (lf 1130484879725854732) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1728691) (lf 118753161953288) (lf 1728691) (lf 1728691))) (node (node (lf 385041) (lf 981879282806915079) (lf 114362766786634) (lf 385041)) (node (lf 101717107957927) (lf 900814490588217388) (lf 101717107957927) (lf 101717107957927)) (node (lf 136903762026697) (lf 1130496975964553252) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195139) (lf 972854491232124940) (lf 3195139) (lf 3195139))) (node (node (lf 10805797005) (lf 1035940073541779532) (lf 10805797005) (lf 10805797005)) (node (lf 106115691323553) (lf 8043735279319965663286) (lf 106115691323553) (lf 106115691323553)) (node (lf 9445746397716005191888) (lf 16846028870) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3309867) (lf 8560009908611962896406) (lf 3309867) (lf 3309867))) (node (node (lf 8338730055520019054755) (lf 868404) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333745161) (lf 1117002667207360584) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030076801067) (lf 738678302235164680) (lf 61030076801067) (lf 61030076801067)) (node (lf 3162463) (lf 101165807747104) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1409359877) (lf 14227767307) (lf 1044949473900167206) (lf 1409359877)) (node (lf 3288719399) (lf 136347495383080) (lf 3288719399) (lf 3288719399)) (node (lf 1794259) (lf 1130485979774369812) (lf 1794259) (lf 1794259)) (node (lf 16577781943) (lf 6124985642184786214924) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214731789) (lf 7113965579) (lf 8560262132181328658494) (lf 2214731789)) (node (lf 9076653868811560468630) (lf 9150593961442522431532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 138002669289510) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211529) (lf 936833394820726804) (lf 3211529) (lf 3211529))) (node (node (lf 990895282853150860) (lf 119856096591962) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1597507) (lf 105561572507706) (lf 1597507) (lf 1597507)) (node (lf 15638225061) (lf 720652908340805640) (lf 15638225061) (lf 15638225061)) (node (lf 3359035) (lf 936845489583030294) (lf 3359035) (lf 3359035))) (node (node (lf 88859811084653856798556166) (lf 868410) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979607107) (lf 1008922873220038740) (lf 58829979607107) (lf 58829979607107)) (node (lf 1941677) (lf 909817289648668680) (lf 1941677) (lf 1941677)) (node (lf 3359083) (lf 1044949473497514016) (lf 3359083) (lf 3359083)))) (node (node (node (lf 188423) (lf 1032203) (lf 882806693846089776) (lf 188423)) (node (lf 4362477613) (lf 1117009263874179112) (lf 4362477613) (lf 4362477613)) (node (lf 121510599237829) (lf 1130514567211335702) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056315) (lf 7231799293808627335180) (lf 2056315) (lf 2056315))) (node (node (lf 14161191059) (lf 1116992772206690358) (lf 127557308317766) (lf 14161191059)) (node (lf 1581245) (lf 109959619084340) (lf 1581245) (lf 1581245)) (node (lf 69825364451359) (lf 1130531061228175402) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326223) (lf 936845489448812564) (lf 3326223) (lf 3326223))) (node (node (lf 10671579287) (lf 11543085096) (lf 10671579287) (lf 10671579287)) (node (lf 46734412161093) (lf 1117012562409111610) (lf 46734412161093) (lf 46734412161093)) (node (lf 56631493189671) (lf 747678904554258440) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178821) (lf 8560172038198548529174) (lf 3178821) (lf 3178821))) (node (node (lf 26940786647049) (lf 116561923440716) (lf 26940786647049) (lf 26940786647049)) (node (lf 12249124496039062568972) (lf 1117019159881777254) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958094) (lf 855777391849848840) (lf 1958094) (lf 1958094)) (node (lf 3252619) (lf 7969759141945038684196) (lf 3252619) (lf 3252619)))) (node (node (node (lf 614411) (lf 126450682626059) (lf 8781695110963702595632) (lf 614411)) (node (lf 12282388643) (lf 900814488306352172) (lf 12282388643) (lf 12282388643)) (node (lf 135254830153878) (lf 1130525562596212762) (lf 135254830153878) (lf 135254830153878)) (node (lf 1941693) (lf 747674508655378444) (lf 1941693) (lf 1941693))) (node (node (lf 10256632915856606773254) (lf 900825487650652224) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105565935550622) (lf 954863182198292534) (lf 105565935550622) (lf 105565935550622)) (node (lf 1585320401457315872) (lf 16846028984) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211553) (lf 972891878654148628) (lf 3211553) (lf 3211553))) (node (node (lf 2617548835) (lf 105564659515436) (lf 2617548835) (lf 2617548835)) (node (lf 56629748359235) (lf 981890280339488832) (lf 56629748359235) (lf 56629748359235)) (node (lf 7047274569) (lf 765694402843820040) (lf 7047274569) (lf 7047274569)) (node (lf 3391821) (lf 1044936278955327514) (lf 3391821) (lf 3391821))) (node (node (lf 11544125578) (lf 14630764634) (lf 11544125578) (lf 11544125578)) (node (lf 8707854109071898132620) (lf 137999715434504) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974899) (lf 13960151048) (lf 974899) (lf 974899)) (node (lf 3539325) (lf 114360215715876) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 286725) (lf 3506559) (lf 8781623046772594769956) (lf 286725)) (node (lf 26941055131661) (lf 136354877866086) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 138001460477960) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 104458302767112) (lf 679987) (lf 679987))) (node (node (lf 1155085) (lf 136348770959400) (lf 1044939579503476798) (lf 1155085)) (node (lf 11363716796102272647188) (lf 819749698637578284) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526426865737) (lf 1130496975696117792) (lf 66526426865737) (lf 66526426865737)) (node (lf 69826975096895) (lf 8560054939110678544396) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1269787) (lf 105560230330379) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 7527136373262611120182) (lf 1581121) (lf 1581121)) (node (lf 123710025179297) (lf 1130514569895690302) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309861) (lf 8560289130689348747284) (lf 3309861) (lf 3309861))) (node (node (lf 3422904355) (lf 123156845821996) (lf 3422904355) (lf 3422904355)) (node (lf 12027736546106405347334) (lf 8265060189303468556360) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8121032745) (lf 82468069883912) (lf 8121032745) (lf 8121032745)) (node (lf 3424597) (lf 828753601639006240) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1204359) (lf 12214919222) (lf 1071957877524906022) (lf 1204359)) (node (lf 103915728511117) (lf 100059450884136) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912791199944) (lf 1130494775330652172) (lf 114912791199944) (lf 114912791199944)) (node (lf 2023543) (lf 118761215164424) (lf 2023543) (lf 2023543))) (node (node (lf 385055) (lf 94567060717612) (lf 127557308973160) (lf 385055)) (node (lf 101717107859607) (lf 918828889097732140) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909905947) (lf 137999715713060) (lf 52232909905947) (lf 52232909905947)) (node (lf 3285391) (lf 8191327223218675843084) (lf 3285391) (lf 3285391))) (node (node (lf 10805747853) (lf 112158642372619) (lf 10805747853) (lf 10805747853)) (node (lf 106115557105825) (lf 8486511180285328752694) (lf 106115557105825) (lf 106115557105825)) (node (lf 9445746396616225063072) (lf 1130525565817438282) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3260721) (lf 936838892513165334) (lf 3260721) (lf 3260721))) (node (node (lf 11611185315) (lf 112162400469046) (lf 11611185315) (lf 11611185315)) (node (lf 128107668906181) (lf 8486484170782192386124) (lf 128107668906181) (lf 128107668906181)) (node (lf 109412288176133265261412394) (lf 87965628104712) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3375457) (lf 855771894828744736) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630618117) (lf 15033491552) (lf 936845490925207594) (lf 4630618117)) (node (lf 7449468971) (lf 954873077803057192) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 1130488178931875862) (lf 1744981) (lf 1744981)) (node (lf 1693419988264583256) (lf 7231790286609372577804) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1204243) (lf 9060728884) (lf 936859786321412164) (lf 1204243)) (node (lf 16644513974) (lf 94566456573996) (lf 16644513974) (lf 16644513974)) (node (lf 14832853197) (lf 1130534359494672422) (lf 14832853197) (lf 14832853197)) (node (lf 3178765) (lf 6125057704176870785044) (lf 3178765) (lf 3178765))) (node (node (lf 6375612447) (lf 126452897759334) (lf 6375612447) (lf 6375612447)) (node (lf 6644359235) (lf 1117002666804314170) (lf 6644359235) (lf 6644359235)) (node (lf 15637979301) (lf 101164465094664) (lf 15637979301) (lf 15637979301)) (node (lf 3162431) (lf 114361558548502) (lf 3162431) (lf 3162431))) (node (node (lf 100066766635142) (lf 116561118134336) (lf 100066766635142) (lf 100066766635142)) (node (lf 120410282221763) (lf 8486511200076538052698) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449960527) (lf 765703198936973320) (lf 7449960527) (lf 7449960527)) (node (lf 3539307) (lf 6494001601647080685604) (lf 3539307) (lf 3539307)))) (node (node (node (lf 40134925950981) (lf 9328558120) (lf 882802288686039088) (lf 40134925950981)) (node (lf 91880723694654925561987088) (lf 1117012562409111592) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 990909030104334484) (lf 1130493676758532122) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056411) (lf 8191029985643268849676) (lf 2056411) (lf 2056411))) (node (node (lf 7748434236364146507923) (lf 105557411708939) (lf 999913480042299466) (lf 7748434236364146507923)) (node (lf 69823350956091) (lf 1117012562409111604) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025195727) (lf 1130514568956166192) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211543) (lf 882786895523250196) (lf 3211543) (lf 3211543))) (node (node (lf 14966841503) (lf 13422362664) (lf 14966841503) (lf 14966841503)) (node (lf 13758931139) (lf 126452293746746) (lf 13758931139) (lf 13758931139)) (node (lf 131407277777063) (lf 81368558239752) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227975) (lf 936859783234404374) (lf 3227975) (lf 3227975))) (node (node (lf 10920940888539839889416) (lf 136353133035596) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 114912724082829) (lf 137999850315814) (lf 114912724082829) (lf 114912724082829)) (node (lf 202317522370664) (lf 855780690384781320) (lf 202317522370664) (lf 202317522370664)) (node (lf 3473785) (lf 792723699068698660) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 286731) (lf 94567060045835) (lf 792724798580326438) (lf 286731)) (node (lf 26941055082509) (lf 16644030584) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 13959602184) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 107756837699592) (lf 2023635) (lf 2023635))) (node (node (lf 9887797121270329483274) (lf 94561490010123) (lf 972885284000301124) (lf 9887797121270329483274)) (node (lf 30239992635415) (lf 94565114003500) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564368585) (lf 1130511269347491872) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544902398014) (lf 101164465569804) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10404368998033136959498) (lf 105561572507659) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 175926222913568) (lf 9150449851752004452406) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709890961617) (lf 1130531062570352702) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260711) (lf 6125039690877872898070) (lf 3260711) (lf 3260711))) (node (node (lf 12013838499) (lf 475188) (lf 12013838499) (lf 12013838499)) (node (lf 57729259987013) (lf 954873080621727816) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016103) (lf 999881586956746760) (lf 16712016103) (lf 16712016103)) (node (lf 3227993) (lf 7969741125347505913888) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1335435) (lf 1138746) (lf 7969876236634862157862) (lf 1335435)) (node (lf 6936768500368374268044) (lf 1116992771199516712) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 1130507969470382092) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 1044953867785797640) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302667) (lf 105562176487476) (lf 882809985267433534) (lf 1302667)) (node (lf 105015642742935) (lf 9150539918246993887276) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696389844703002650) (lf 1130496976098770982) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3416479) (lf 6124994653782087483412) (lf 3416479) (lf 3416479))) (node (node (lf 12684796045) (lf 1117009265149542484) (lf 12684796045) (lf 12684796045)) (node (lf 141300197630113) (lf 100064014712886) (lf 141300197630113) (lf 141300197630113)) (node (lf 13060772241828601151522) (lf 127557308473448) (lf 13060772241828601151522) (lf 13060772241828601151522)) (node (lf 3424565) (lf 7231871356900223533078) (lf 3424565) (lf 3424565))) (node (node (lf 25841275035683) (lf 12214681654) (lf 25841275035683) (lf 25841275035683)) (node (lf 127557845983428) (lf 1008918473831350348) (lf 127557845983428) (lf 127557845983428)) (node (lf 893035) (lf 747687700647411720) (lf 893035) (lf 893035)) (node (lf 3514795) (lf 8191237162221244547104) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 15435874315) (lf 1044936280029069354) (lf 11074117765)) (node (lf 1450033) (lf 981896874993221672) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486623764) (lf 1130496975025029142) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 141303956185273) (lf 7969660049559096819724) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3422740499) (lf 864791193073483830) (lf 1044949475913433156) (lf 3422740499)) (node (lf 34638576050203) (lf 100062672109620) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843421) (lf 1130507971483648042) (lf 1843421) (lf 1843421)) (node (lf 3293453) (lf 6494001592850987663380) (lf 3293453) (lf 3293453))) (node (node (lf 4228112407) (lf 126453166358630) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 112157300195386) (lf 14161584323) (lf 14161584323)) (node (lf 127558517031076) (lf 909804095508938760) (lf 127558517031076) (lf 127558517031076)) (node (lf 3309887) (lf 855766397270605846) (lf 3309887) (lf 3309887))) (node (node (lf 1035927981061849222) (lf 12885934144) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981897982156300426) (lf 1117012562409242714) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826438324327) (lf 91264163037192) (lf 69826438324327) (lf 69826438324327)) (node (lf 3457393) (lf 936839992964333604) (lf 3457393) (lf 3457393)))) (node (node (node (lf 79791760605864921497911300) (lf 105562176487464) (lf 114361021022256) (lf 79791760605864921497911300)) (node (lf 12886352044) (lf 1117015860944044072) (lf 12886352044) (lf 12886352044)) (node (lf 14967054487) (lf 101165405528090) (lf 14967054487) (lf 14967054487)) (node (lf 2056429) (lf 7969714092754625363980) (lf 2056429) (lf 2056429))) (node (node (lf 14295408787) (lf 126452897726522) (lf 1044953874765250648) (lf 14295408787)) (node (lf 69823216705583) (lf 123153758814260) (lf 69823216705583) (lf 69823216705583)) (node (lf 14967070879) (lf 1044931878425788464) (lf 14967070879) (lf 14967070879)) (node (lf 3326231) (lf 114359141974036) (lf 3326231) (lf 3326231))) (node (node (lf 1297089471455674384) (lf 15033172008) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 14295834821) (lf 7822320312737077985344) (lf 14295834821) (lf 14295834821)) (node (lf 9076870068535266394278) (lf 999880487445102600) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457353) (lf 8191327228716233981974) (lf 3457353) (lf 3457353))) (node (node (lf 58827831877675) (lf 126458065109076) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323589) (lf 138003608412254) (lf 130306155323589) (lf 130306155323589)) (node (lf 202317388120112) (lf 114361020841992) (lf 202317388120112) (lf 202317388120112)) (node (lf 3219847) (lf 8560081973902582349860) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548899) (lf 1105960) (lf 855785095410728998) (lf 548899)) (node (lf 97318390292645) (lf 1035922479140667432) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 138003608223752) (lf 14966972619) (lf 14966972619)) (node (lf 2056371) (lf 1071964470836232200) (lf 2056371) (lf 2056371))) (node (node (lf 13758734477) (lf 864785690750451719) (lf 122058139484230) (lf 13758734477)) (node (lf 11437512784544503578662) (lf 864785694911365164) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711885001) (lf 1130525562998865952) (lf 16711885001) (lf 16711885001)) (node (lf 141303889002688) (lf 7969876222341210996748) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14698111123) (lf 109960491778120) (lf 14698111123) (lf 14698111123)) (node (lf 106115691389105) (lf 8043699250522946633782) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709622460577) (lf 1130525565414785092) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195179) (lf 720658408449245206) (lf 3195179) (lf 3195179))) (node (node (lf 15235080355) (lf 14227767348) (lf 15235080355) (lf 15235080355)) (node (lf 57729259986953) (lf 1035937872572366920) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355080093896) (lf 84667093172232) (lf 136355080093896) (lf 136355080093896)) (node (lf 3473755) (lf 936845490254118944) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597603) (lf 13691314252) (lf 999890383050162214) (lf 1597603)) (node (lf 8707709974640019669132) (lf 123151745237032) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698586323) (lf 138002669076492) (lf 14698586323) (lf 14698586323)) (node (lf 2040055) (lf 5682263784414951669772) (lf 2040055) (lf 2040055))) (node (node (lf 1695903) (lf 123154631229492) (lf 972881979022819390) (lf 1695903)) (node (lf 9076653869361651925142) (lf 981879283881033772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245001371) (lf 1130511269750145062) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 8191029990041315360788) (lf 3547567) (lf 3547567))) (node (node (lf 990895282853200020) (lf 1117012562409111563) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 9445602264933595480224) (lf 981890277923356730) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504007363) (lf 1130534363252768862) (lf 15504007363) (lf 15504007363)) (node (lf 3408183) (lf 8191102048734865047574) (lf 3408183) (lf 3408183))) (node (node (lf 30239724199971) (lf 13690830906) (lf 30239724199971) (lf 30239724199971)) (node (lf 50032947060803) (lf 112158642618444) (lf 50032947060803) (lf 50032947060803)) (node (lf 892973) (lf 855774093314916360) (lf 892973) (lf 892973)) (node (lf 3424615) (lf 936859783905493024) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221798021) (lf 16644104312) (lf 114360618369066) (lf 13221798021)) (node (lf 35737416605737) (lf 981901273039798312) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307530389) (lf 1130507970141470742) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153058410315186360) (lf 5903633720499123699724) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10134659219) (lf 1035927978913873974) (lf 1044946171204288582) (lf 10134659219)) (node (lf 11585104751532957843482) (lf 1008911876090232884) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1826911) (lf 138002669322282) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 8191102047635353419796) (lf 3244303) (lf 3244303))) (node (node (lf 10805829783) (lf 136348502573176) (lf 10805829783) (lf 10805829783)) (node (lf 1017928978064244931) (lf 116555346772026) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 61029942616135) (lf 693635708220506120) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440961) (lf 936856484699471894) (lf 3440961) (lf 3440961))) (node (node (lf 26940786663433) (lf 13422641224) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336231399437) (lf 1117015860944126048) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040902862) (lf 1044926379994693640) (lf 16040902862) (lf 16040902862)) (node (lf 3473779) (lf 6494019616045590200356) (lf 3473779) (lf 3473779)))) (node (node (node (lf 106507) (lf 109960491499560) (lf 972891880533196848) (lf 106507)) (node (lf 3959857203) (lf 8456585256) (lf 3959857203) (lf 3959857203)) (node (lf 122060287918230) (lf 137999044624410) (lf 122060287918230) (lf 122060287918230)) (node (lf 2105565) (lf 8560027917512914272268) (lf 2105565) (lf 2105565))) (node (node (lf 10256632915856606773254) (lf 9329000506) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 96114251527134608588390430) (lf 864791188308705334) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 193520556818520) (lf 16845832262) (lf 193520556818520) (lf 193520556818520)) (node (lf 3277083) (lf 936859783100186644) (lf 3277083) (lf 3277083))) (node (node (lf 15101075617) (lf 1032232) (lf 15101075617) (lf 15101075617)) (node (lf 13758931077) (lf 9150539929242110165056) (lf 13758931077) (lf 13758931077)) (node (lf 1108016365720846502) (lf 720658405899026440) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3244363) (lf 6493992588950267789338) (lf 3244363) (lf 3244363))) (node (node (lf 90068884532267570048622602) (lf 126458467762266) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793800333) (lf 137998775795720) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007735) (lf 104465953177608) (lf 1007735) (lf 1007735)) (node (lf 3441021) (lf 101166076182564) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1204357) (lf 11543085067) (lf 114361558679590) (lf 1204357)) (node (lf 103915460059277) (lf 109955995041832) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085573325) (lf 1130485979237498892) (lf 123709085573325) (lf 123709085573325)) (node (lf 1126035161941164210) (lf 122052099489800) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 647185) (lf 94567060553772) (lf 972888582535184458) (lf 647185)) (node (lf 101717107957911) (lf 9150485875051465343020) (lf 101717107957911) (lf 101717107957911)) (node (lf 136904298930377) (lf 1130500274499485732) (lf 136904298930377) (lf 136904298930377)) (node (lf 3219847) (lf 999876089399001100) (lf 3219847) (lf 3219847))) (node (node (lf 12684894363) (lf 1035940073810214988) (lf 12684894363) (lf 12684894363)) (node (lf 141300197744817) (lf 8486457137089800208438) (lf 141300197744817) (lf 141300197744817)) (node (lf 8302034753247350751392) (lf 138003608223814) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3375405) (lf 6125057705276382412822) (lf 3375405) (lf 3375405))) (node (node (lf 1351717) (lf 16643981364) (lf 1351717) (lf 1351717)) (node (lf 12101532535098123534404) (lf 8043735291414593568844) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 61030076604459) (lf 747685501624123400) (lf 61030076604459) (lf 61030076604459)) (node (lf 3211615) (lf 114361558630432) (lf 3211615) (lf 3211615)))) (node (node (node (lf 2483101701) (lf 14228217940) (lf 8191327237512327004198) (lf 2483101701)) (node (lf 4228259887) (lf 8456192040) (lf 4228259887) (lf 4228259887)) (node (lf 1728707) (lf 1130488178797658132) (lf 1728707) (lf 1728707)) (node (lf 2023607) (lf 6272559594774731063308) (lf 2023607) (lf 2023607))) (node (node (lf 3288473613) (lf 9329000500) (lf 114362363199556) (lf 3288473613)) (node (lf 136902151184567) (lf 1008900882987483180) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029609626) (lf 1130522264866586662) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227913) (lf 8191048004439824875540) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 1035951068926492768) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 918844280247222330) (lf 4765294659) (lf 4765294659)) (node (lf 15906660549) (lf 738667307118723080) (lf 15906660549) (lf 15906660549)) (node (lf 3391803) (lf 7969786155846221561878) (lf 3391803) (lf 3391803))) (node (node (lf 88859811120682653817520134) (lf 16643981370) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99739700883462732043010058) (lf 1035944469642133588) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906480301) (lf 114360215437320) (lf 15906480301) (lf 15906480301)) (node (lf 3391851) (lf 8191327234213792120864) (lf 3391851) (lf 3391851)))) (node (node (node (lf 319495) (lf 94567060045864) (lf 114361558761520) (lf 319495)) (node (lf 35737416572945) (lf 116556688949288) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311307415701) (lf 138002669158422) (lf 119311307415701) (lf 119311307415701)) (node (lf 1040507) (lf 675616914617319436) (lf 1040507) (lf 1040507))) (node (node (lf 10403111059) (lf 1116992772475125814) (lf 130855843250246) (lf 10403111059)) (node (lf 1548461) (lf 981896874993221684) (lf 1548461) (lf 1548461)) (node (lf 12913153249393756454942) (lf 1130534359763107882) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178773) (lf 8560081965106489327636) (lf 3178773) (lf 3178773))) (node (node (lf 12819095707) (lf 426024) (lf 12819095707) (lf 12819095707)) (node (lf 97926090784102505085681668) (lf 119855223881786) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808136231) (lf 792714901499052040) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195205) (lf 114359276191766) (lf 3195205) (lf 3195205))) (node (node (lf 57727649128485) (lf 119860458373196) (lf 57727649128485) (lf 57727649128485)) (node (lf 1495254455082844172) (lf 136347898544234) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 16040902862) (lf 93463186325512) (lf 16040902862) (lf 16040902862)) (node (lf 3375481) (lf 8560054952304818077732) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1155211) (lf 126453166161960) (lf 882809992917844030) (lf 1155211)) (node (lf 12282388627) (lf 1008900880973856812) (lf 12282388627) (lf 12282388627)) (node (lf 135254830104726) (lf 1130531060154433562) (lf 135254830104726) (lf 135254830104726)) (node (lf 1810621) (lf 936839991353720844) (lf 1810621) (lf 1810621))) (node (node (lf 100615985488019) (lf 918839882200645643) (lf 100615985488019) (lf 100615985488019)) (node (lf 12886466742) (lf 981884780365168694) (lf 12886466742) (lf 12886466742)) (node (lf 193520556769312) (lf 138003608961118) (lf 193520556769312) (lf 193520556769312)) (node (lf 3244321) (lf 999913476418420756) (lf 3244321) (lf 3244321))) (node (node (lf 2885984291) (lf 109962706092076) (lf 2885984291) (lf 2885984291)) (node (lf 56630151028807) (lf 9150593972437638709312) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047274537) (lf 792716001010696200) (lf 7047274537) (lf 7047274537)) (node (lf 3457357) (lf 8560262112390119358490) (lf 3457357) (lf 3457357))) (node (node (lf 94569476931722) (lf 126458870415456) (lf 94569476931722) (lf 94569476931722)) (node (lf 8707854107422429315212) (lf 137999849668616) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007699) (lf 118759604551688) (lf 1007699) (lf 1007699)) (node (lf 3359103) (lf 972867685371658276) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 548869) (lf 3539327) (lf 8781695104366632828964) (lf 548869)) (node (lf 59926672416811) (lf 15436071014) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449731147) (lf 138001863180296) (lf 7449731147) (lf 7449731147)) (node (lf 111830139851395718072385586) (lf 909831583300042760) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9887652990688889487364) (lf 9060728872) (lf 1071961177267748926) (lf 9887652990688889487364)) (node (lf 1387172460461588500) (lf 864785690750566444) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526963769417) (lf 1130500274231050272) (lf 66526963769417) (lf 66526963769417)) (node (lf 69826438225983) (lf 792710504929165324) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 50031738740763) (lf 1116998269764829248) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356162593) (lf 8043645207327418089526) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345490641) (lf 138002669486142) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162407) (lf 7231817313704694988822) (lf 3162407) (lf 3162407))) (node (node (lf 6644129827) (lf 11543593004) (lf 6644129827) (lf 6644129827)) (node (lf 12027736546106338197510) (lf 918844282260521032) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047028777) (lf 909809593067159560) (lf 7047028777) (lf 7047028777)) (node (lf 3490133) (lf 7231871362397781671968) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335431) (lf 12214951990) (lf 7969849215037097885734) (lf 1335431)) (node (lf 130304007577741) (lf 900819985864507432) (lf 130304007577741) (lf 130304007577741)) (node (lf 123159329751244) (lf 1130496974353940492) (lf 123159329751244) (lf 123159329751244)) (node (lf 8523817079) (lf 122059750096904) (lf 8523817079) (lf 8523817079))) (node (node (lf 647199) (lf 94566456066059) (lf 130855843856494) (lf 647199)) (node (lf 135802102669479) (lf 918828890439909420) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909840411) (lf 1130514568150859812) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293443) (lf 8560262104693537964044) (lf 3293443) (lf 3293443))) (node (node (lf 12684894357) (lf 1008922873824018516) (lf 12684894357) (lf 12684894357)) (node (lf 106115288670369) (lf 1008906380545622070) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859683) (lf 1130534361910591562) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 7969732112650693017622) (lf 3309873) (lf 3309873))) (node (node (lf 11611185285) (lf 116560447045686) (lf 11611185285) (lf 11611185285)) (node (lf 128107668971721) (lf 981896876067078220) (lf 128107668971721) (lf 128107668971721)) (node (lf 109412288167125515646877738) (lf 114359946969096) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3408225) (lf 882793492593016864) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630683653) (lf 15033171979) (lf 7969786166841337839658) (lf 4630683653)) (node (lf 4228243495) (lf 1035937872303685672) (lf 4228243495) (lf 4228243495)) (node (lf 46734814781461) (lf 1130491477466808342) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693419988130267224) (lf 666609715362562060) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1543675923) (lf 8456142859) (lf 7969903274725300846660) (lf 1543675923)) (node (lf 136352328261814) (lf 900819985864507444) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810651) (lf 1130500274902138922) (lf 1810651) (lf 1810651)) (node (lf 3195149) (lf 6493992585651732906004) (lf 3195149) (lf 3195149))) (node (node (lf 2080595991) (lf 126453166194790) (lf 2080595991) (lf 2080595991)) (node (lf 5570650179) (lf 981896874993221690) (lf 5570650179) (lf 5570650179)) (node (lf 15906414757) (lf 855760899175186440) (lf 15906414757) (lf 15906414757)) (node (lf 3211583) (lf 972878684648833046) (lf 3211583) (lf 3211583))) (node (node (lf 126455045701766) (lf 119859653066816) (lf 126455045701766) (lf 126455045701766)) (node (lf 120410416439491) (lf 1008926170412744794) (lf 120410416439491) (lf 120410416439491)) (node (lf 7449960495) (lf 792724797103849480) (lf 7449960495) (lf 7449960495)) (node (lf 3285391) (lf 828753601907441700) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40134926016521) (lf 100064618266664) (lf 936856486444302384) (lf 40134926016521)) (node (lf 12886352044) (lf 119855223881768) (lf 12886352044) (lf 12886352044)) (node (lf 990910679573102740) (lf 1130494776270176282) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1007725) (lf 6051225687487578062860) (lf 1007725) (lf 1007725))) (node (node (lf 1220629) (lf 112155286781963) (lf 8191327257303536304202) (lf 1220629)) (node (lf 69823350956087) (lf 1035951066443415604) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321423) (lf 138002669371440) (lf 15101321423) (lf 15101321423)) (node (lf 3227927) (lf 936856484565254164) (lf 3227927) (lf 3227927))) (node (node (lf 8191210140627843104918) (lf 13690830888) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14295802051) (lf 136347495776314) (lf 14295802051) (lf 14295802051)) (node (lf 135805324288167) (lf 909808493555515400) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260743) (lf 972891878788366358) (lf 3260743) (lf 3260743))) (node (node (lf 1400875) (lf 13691240524) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 138001460928574) (lf 121509793849541) (lf 121509793849541)) (node (lf 1657385143260479536) (lf 882802288551657480) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 3506553) (lf 7453277329477995986980) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548875) (lf 100064618266635) (lf 936845490656772134) (lf 548875)) (node (lf 11068532859376786292772) (lf 918828887084204072) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14027448523) (lf 13959651336) (lf 14027448523) (lf 14027448523)) (node (lf 2023603) (lf 909834881834975240) (lf 2023603) (lf 2023603))) (node (node (lf 11610988677) (lf 94567328546860) (lf 1044942878038360132) (lf 11610988677)) (node (lf 34638307581975) (lf 94566456180780) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885013) (lf 137999447277600) (lf 16711885013) (lf 16711885013)) (node (lf 17249018081) (lf 114361558466572) (lf 17249018081) (lf 17249018081))) (node (node (lf 10404369013426501148682) (lf 918844284475113544) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 106115691421881) (lf 864791192469504054) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709890961569) (lf 1130534361105285182) (lf 123709890961569) (lf 123709890961569)) (node (lf 3309863) (lf 6493974572352735019030) (lf 3309863) (lf 3309863))) (node (node (lf 15235063971) (lf 12885426228) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 8265123239698251857992) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257865) (lf 1044917583901540360) (lf 15638257865) (lf 15638257865)) (node (lf 3277145) (lf 8560036935707285307424) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597579) (lf 12886007872) (lf 8191237165519779430438) (lf 1597579)) (node (lf 8707709976289488486564) (lf 105557411708968) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107603027) (lf 1130511268005314572) (lf 6107603027) (lf 6107603027)) (node (lf 8523800631) (lf 1071975465952673800) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695883) (lf 105557411659787) (lf 7969876249829001691198) (lf 1695883)) (node (lf 135802505322647) (lf 954857687458938924) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765696389844702937114) (lf 1130500274633703462) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3449251) (lf 6493929535256949604372) (lf 3449251) (lf 3449251))) (node (node (lf 14832279693) (lf 1008926172627337306) (lf 14832279693) (lf 14832279693)) (node (lf 7121298999747529801888) (lf 1116992771602710582) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1892579) (lf 138004682899566) (lf 1892579) (lf 1892579)) (node (lf 3473717) (lf 747680006213517334) (lf 3473717) (lf 3473717))) (node (node (lf 30239321546787) (lf 136351656640566) (lf 30239321546787) (lf 30239321546787)) (node (lf 127557846040777) (lf 1008918475173527628) (lf 127557846040777) (lf 127557846040777)) (node (lf 7315742797) (lf 765702099425329160) (lf 7315742797) (lf 7315742797)) (node (lf 3228003) (lf 114359947280416) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13221601413) (lf 1106026) (lf 1071957877793341482) (lf 13221601413)) (node (lf 35737416622121) (lf 1008918473160097832) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974708232082422267924) (lf 1130500273559961622) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303956054201) (lf 8191020978444014092300) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5570224147) (lf 864791188308672523) (lf 8191327254005001420868) (lf 5570224147)) (node (lf 32439015923739) (lf 100064014286900) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832804045) (lf 1130511270018580522) (lf 14832804045) (lf 14832804045)) (node (lf 3326221) (lf 828753600833699860) (lf 3326221) (lf 3326221))) (node (node (lf 6375596055) (lf 136347495776267) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 112158642372666) (lf 15235326147) (lf 15235326147)) (node (lf 129757540286628) (lf 114358604627976) (lf 129757540286628) (lf 129757540286628)) (node (lf 3350935) (lf 8191210135125922136086) (lf 3350935) (lf 3350935))) (node (node (lf 26940786663461) (lf 116561655005256) (lf 26940786663461) (lf 26940786663461)) (node (lf 981896882577490058) (lf 119855224012890) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 61030076833839) (lf 909818389160312840) (lf 61030076833839) (lf 61030076833839)) (node (lf 3482023) (lf 7969741127546529169444) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205152082650513412) (lf 105557411561483) (lf 972874282441424944) (lf 9740205152082650513412)) (node (lf 1573041) (lf 126450951569448) (lf 1573041) (lf 1573041)) (node (lf 16577667223) (lf 138001058578458) (lf 16577667223) (lf 16577667223)) (node (lf 2056413) (lf 6493992581253686394892) (lf 2056413) (lf 2056413))) (node (node (lf 14295408773) (lf 7114014727) (lf 8560289168072744091736) (lf 14295408773)) (node (lf 69823216705567) (lf 136347495776308) (lf 69823216705567) (lf 69823216705567)) (node (lf 1008928926708908190) (lf 1130531061630828592) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162395) (lf 972858889278636052) (lf 3162395) (lf 3162395))) (node (node (lf 10625756967207516225552) (lf 15435874344) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13490495621) (lf 8265042170506912530496) (lf 13490495621) (lf 13490495621)) (node (lf 1071984270166999206) (lf 1044916484389896200) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3490121) (lf 8560262110191096102934) (lf 3490121) (lf 3490121))) (node (node (lf 58827831894059) (lf 14227947604) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724033677) (lf 138004682154094) (lf 114912724033677) (lf 114912724033677)) (node (lf 958563) (lf 972874282441244680) (lf 958563) (lf 958563)) (node (lf 3375485) (lf 8781442902787499622436) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 77978150488493595035746308) (lf 327691) (lf 882806693175001126) (lf 77978150488493595035746308)) (node (lf 97318390292621) (lf 94565113888808) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 138004279394312) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 111055641034760) (lf 1859795) (lf 1859795))) (node (node (lf 918828891447050372) (lf 864785695515344940) (lf 127555697705030) (lf 918828891447050372)) (node (lf 11437512784544503578646) (lf 7822320301741961707564) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709622493385) (lf 1130534359092019232) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162371) (lf 909804095509413900) (lf 3162371) (lf 3162371))) (node (node (lf 981871590588432522) (lf 109960223506504) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691389089) (lf 918834386655871030) (lf 106115691389089) (lf 106115691389089)) (node (lf 141302345441441) (lf 1130534361507938372) (lf 141302345441441) (lf 141302345441441)) (node (lf 3244331) (lf 936836693489877014) (lf 3244331) (lf 3244331))) (node (node (lf 12013887651) (lf 15033172020) (lf 12013887651) (lf 12013887651)) (node (lf 48933166948361) (lf 1035937873914544200) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030211084331) (lf 909811792090447880) (lf 61030211084331) (lf 61030211084331)) (node (lf 3490139) (lf 7969786161343779700768) (lf 3490139) (lf 3490139)))) (node (node (node (lf 7158066364012550996100) (lf 13691347020) (lf 1044926379994955814) (lf 7158066364012550996100)) (node (lf 8707709976289488437388) (lf 126450682773544) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916739) (lf 1130525561656688652) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 5903624713299868942348) (lf 16712130743) (lf 16712130743))) (node (node (lf 113260301992070) (lf 126452897726516) (lf 1044939574134489150) (lf 113260301992070)) (node (lf 9076626847213796245654) (lf 9150566939844758159404) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120410684874907) (lf 137999849930790) (lf 120410684874907) (lf 120410684874907)) (node (lf 3383707) (lf 8559964871516177481748) (lf 3383707) (lf 3383707))) (node (node (lf 990895282853200012) (lf 1117012563684425818) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 9445602264933327044768) (lf 105560230330426) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504007331) (lf 666609712007053320) (lf 15504007331) (lf 15504007331)) (node (lf 3424567) (lf 828759098526138390) (lf 3424567) (lf 3424567))) (node (node (lf 56628003266595) (lf 14630469690) (lf 56628003266595) (lf 56628003266595)) (node (lf 58829979623499) (lf 981901274113589332) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315497005) (lf 882795691481792520) (lf 7315497005) (lf 7315497005)) (node (lf 3457383) (lf 8560199065293870940192) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1105927) (lf 16644137080) (lf 8560262121186212380714) (lf 1105927)) (node (lf 26941055115281) (lf 1035944469373550632) (lf 26941055115281) (lf 26941055115281)) (node (lf 121510330785989) (lf 1130511268676403222) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153058410315055288) (lf 6124994649384040972300) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10403094675) (lf 1035927979182309430) (lf 118761215164486) (lf 10403094675)) (node (lf 11585104749883086422042) (lf 105560230330420) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825498701915) (lf 1130522265135022122) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260687) (lf 8560036929110215540756) (lf 3260687) (lf 3260687))) (node (node (lf 12819112095) (lf 136347898544139) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 1035947767908483130) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 720657306387382280) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522881) (lf 7969876227838769135638) (lf 3522881) (lf 3522881))) (node (node (lf 57727649128487) (lf 136352864600136) (lf 57727649128487) (lf 57727649128487)) (node (lf 1495254455082893380) (lf 1117015861346893920) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1958118) (lf 1071947978161569800) (lf 1958118) (lf 1958118)) (node (lf 3506547) (lf 7010528450110397169700) (lf 3506547) (lf 3506547)))) (node (node (node (lf 221195) (lf 123154362794024) (lf 8191327243009885143088) (lf 221195)) (node (lf 3959873587) (lf 136347898544168) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568621060246) (lf 1130514567479771162) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2105533) (lf 6272640659568023879692) (lf 2105533) (lf 2105533))) (node (node (lf 1252017190627065862) (lf 136348770959418) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 96114251522628260181950494) (lf 900819985864540214) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1585320401457315872) (lf 138002266783818) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293467) (lf 8191264177221939052564) (lf 3293467) (lf 3293467))) (node (node (lf 123158188531870) (lf 11543150636) (lf 123158188531870) (lf 123158188531870)) (node (lf 14295801989) (lf 954868682575216704) (lf 14295801989) (lf 14295801989)) (node (lf 1908841) (lf 738672804676943880) (lf 1908841) (lf 1908841)) (node (lf 3260747) (lf 828753601236353050) (lf 3260747) (lf 3260747))) (node (node (lf 90068884532267569981440010) (lf 14630600794) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886822541) (lf 137999044263944) (lf 130305886822541) (lf 130305886822541)) (node (lf 974947) (lf 107764488110088) (lf 974947) (lf 974947)) (node (lf 3473789) (lf 114361558663204) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1335429) (lf 11543863340) (lf 972878685722574886) (lf 1335429)) (node (lf 103915728511141) (lf 123151745187880) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085573321) (lf 1130488178260787212) (lf 123709085573321) (lf 123709085573321)) (node (lf 991349) (lf 130849266253832) (lf 991349) (lf 991349))) (node (node (lf 253963) (lf 94567328989228) (lf 1044946176573243466) (lf 253963)) (node (lf 105015777091751) (lf 900814491930394668) (lf 105015777091751) (lf 105015777091751)) (node (lf 1117015867454554312) (lf 138001058660388) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3227907) (lf 1044912086343794700) (lf 3227907) (lf 3227907))) (node (node (lf 10403094669) (lf 112157300195339) (lf 10403094669) (lf 10403094669)) (node (lf 141300197744801) (lf 954863183674900534) (lf 141300197744801) (lf 141300197744801)) (node (lf 9445746397716005191840) (lf 138004682096710) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3457325) (lf 6272631657866327261206) (lf 3457325) (lf 3457325))) (node (node (lf 29139809902627) (lf 1032244) (lf 29139809902627) (lf 29139809902627)) (node (lf 12101532535098123517960) (lf 8265096220299510841420) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 58830516477995) (lf 792721498568917000) (lf 58830516477995) (lf 58830516477995)) (node (lf 3277151) (lf 972878685319921696) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630585349) (lf 14630838362) (lf 8560262118987189125158) (lf 4630585349)) (node (lf 7449485359) (lf 981890277923356712) (lf 7449485359) (lf 7449485359)) (node (lf 1728659) (lf 1130491477332590612) (lf 1728659) (lf 1728659)) (node (lf 2039929) (lf 6493920523659648335884) (lf 2039929) (lf 2039929))) (node (node (lf 2214731785) (lf 136348502523956) (lf 972885277557702724) (lf 2214731785)) (node (lf 12886417590) (lf 1035922479409578028) (lf 12886417590) (lf 12886417590)) (node (lf 9224362949183415074970) (lf 1130525563401519142) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260681) (lf 720657308937617428) (lf 3260681) (lf 3260681))) (node (node (lf 2214846491) (lf 123154631311456) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 954873077803057210) (lf 5033730115) (lf 5033730115)) (node (lf 15235326117) (lf 747674506507681800) (lf 15235326117) (lf 15235326117)) (node (lf 3440955) (lf 8191147084731138834454) (lf 3440955) (lf 3440955))) (node (node (lf 88859811120685952419553286) (lf 1032250) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291179273090748661770) (lf 1035944470984310868) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 972867685371379720) (lf 1957999) (lf 1957999)) (node (lf 3441003) (lf 8560262115688654241824) (lf 3441003) (lf 3441003)))) (node (node (node (lf 581639) (lf 94560953106443) (lf 1044936280431722544) (lf 581639)) (node (lf 4362477609) (lf 1008926169741606952) (lf 4362477609) (lf 4362477609)) (node (lf 121510330671253) (lf 1130525562327777302) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007723) (lf 7453160222693544607756) (lf 1007723) (lf 1007723))) (node (node (lf 12013723795) (lf 100064618856502) (lf 999917870841004102) (lf 12013723795)) (node (lf 1564735) (lf 112158642372660) (lf 1564735) (lf 1564735)) (node (lf 12913288357932668928030) (lf 138001058758704) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3195157) (lf 909828289731313684) (lf 3195157) (lf 3195157))) (node (node (lf 14966579355) (lf 12214255656) (lf 14966579355) (lf 14966579355)) (node (lf 11953832472922519257092) (lf 1035951066443415610) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 65427854647335) (lf 101165002031112) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342661) (lf 972859988790263830) (lf 3342661) (lf 3342661))) (node (node (lf 57727112224777) (lf 123158993305676) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082885) (lf 16845283336) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040902862) (lf 972870983906312200) (lf 16040902862) (lf 16040902862)) (node (lf 3408249) (lf 828759099465662500) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1269899) (lf 9329000488) (lf 104465953243198) (lf 1269899)) (node (lf 100067571941522) (lf 94566456131628) (lf 100067571941522) (lf 100067571941522)) (node (lf 1777753) (lf 1130534358689366042) (lf 1777753) (lf 1777753)) (node (lf 1153058959399813308) (lf 7453250294686092181516) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 12282159251) (lf 1035933476472012864) (lf 12282159251) (lf 12282159251)) (node (lf 12886466718) (lf 100062672142390) (lf 12886466718) (lf 12886466718)) (node (lf 123710025212121) (lf 138004682702958) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277089) (lf 1044949472692207636) (lf 3277089) (lf 3277089))) (node (node (lf 2886000675) (lf 112161729380396) (lf 2886000675) (lf 2886000675)) (node (lf 12027628456416746422278) (lf 1035933475868033088) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500755017) (lf 101165136265224) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490125) (lf 6125057710773940551712) (lf 3490125) (lf 3490125))) (node (node (lf 11476942986) (lf 15033253984) (lf 11476942986) (lf 11476942986)) (node (lf 8707854109071898083468) (lf 138000118136840) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1007667) (lf 122058139484168) (lf 1007667) (lf 1007667)) (node (lf 3383707) (lf 972891879727890468) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p35544 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x129c64a4009993a31946408ca9194e032c0618008a3f70c0c14f8c9f23f3337c0ed8c02a3eb19c433691f7045e47d4181829f055a314a8fac031238600d433280b502ca05841e88c4f1892311462d8c5f040616742538ab4a39b473462646ad8ce219b403e91f7045e45d4356829f0386226c8fa8a2b199547d653791e58b9229d2651cca317f60e3c6524a2b83da28f42e68a369137285c50d85cd14291ab601891c3006a007c338866d00fa47dc11781ab0cca0b7c17e8303060a025c05a813d02ca05840ab83d307a21ab46278c4d188e317c6248c4518b608fc03c80c3081a129c101889b23251ab6338866d045e016c8e691e50b3a1ab451551e5848a01e46728ca71922349410180c3081a464a356c6650cb6167450b8a3914c629d413b862f052a1cd4356873d05a6129c654820319d547366428cc718d2336466980c3047e01dc0658009881a129c00451758ce219b48e691e500fa45d48cd91f5045e47de0c881fea3eb466c8d68cfea3e7154c1c351ad862a0a7c17e519ba2ea32ac662919b03a230628cdd175195633140bd805d239a08048d68099014a04f48cd8c9723b633c418182ff23df0a2418291eaa27344e413251ada2ea32ac662817b00ba479403e91cd23de33c410b8cdd00f209048f991ad06060bfc144831503721c2c3ed918d0daa02dc20080aaa35b47348f2821719ba090403c805d02ca34d48c780ab0daa1a843859197051246b28f9d1ef19e2476c64b80bf183146b68d682fca3df45d46558cc502f6479403e91cd040219c4336824d045e07fc01891c318fe01dc8f791af0186325c8e78cfea3df479403e81ff004e10048c780b702ca34d28d7c23b00ba02ac8c986d5060a1a8417e870b051206e28bad1e5239a080410c822119ba33c403c8239235e04f40b2816102ae34d46308c97231e016c06180ab0daa1a843859175198a47bc8c9919723e30c1414482fca36b46d4383519f8cca464c697918f233d47be0ea8c18a2eb018c0c49175038946fe0a380f4a35f0bfc8df91aea3db1a6437180f6a3d7099489c81b8a3d31fac38351bf82d247948e6822119e2086466e86710cd60bfc8df8338a3cb47348f091db0ce219bc8f291e782ba04da8f2d1cd23c246b417f51e38fda1bc28f0c6710cda08cc11b91dd810247728efc23723bb062c0ff47778fd61d82352c7ed0da5002608686f10dea1a7435286d30eee02ac00483bca3b7055c18d82fea39b473467f51d98dea1f1c3bb51d78df205b28e3c0cb00b6471a8eac2ff016e0c1420091d382d6474605591910df1463630a860900c2018c15b918ca39b473c8e68cf1062a099a8e7c157062e0bfa8e6d1ab19ba325c8dfcc1900b2030c8cd823900f246fc0b2816102ba34d46308c7f231e472e06591c98156471e36a91c58d421b9c07b51bf847201e418182ff053e0c14662817f237d470e0ae9178a383035408151bf83aa030c8cd805d02d61be437e86990d421b4438386bd015606ec038837d1a3d46f607a81b923771ba43e3870ca37303d403491b78dc646d63f586b8a3671bec8d8c7ed0dbd46be64b831719fd46b618a8cfea35702040fd51a987ca0f32894c0832251469e354870ea34b20043dec7f30f79468e1508102a3431c3c05586a90db146563329194a33f445469a519d862e0bf28cdc13d0cca04fc0a08c7f18c2466603f919481470294051919782fe06e28cac0dd022d464e13280ab0e4246463f586d0a31f102468f518d81620c0a8c5d187195546260319187831207128c2c1d512b5460e22e80f08f9b179c358c6b10f994606313868b21fa19028bfc02122fb00d40d4517b8d161ade3fe86b70fdf1fbc33451798cca45de03f8116a1ff189c87f5175853e33fa8b9c6130c1211e28a4c4870b06452239cc369099e118235ac6b50e71455e8ab873aa2e3123c32b516f8326065430e46b38d661f9a8b6c6290afe19028b5c62722b145a63ef91678fe61caa357c7e10d5e1d54184515b8cd213e48ad87f0a2cb18dc34882bd0cad458e0c78036a2c31adc3a8515f8c5e1a32399c7ff0e65457627a878322b71fcc3d351598cba1a328abc7ff0e5144b6141872d8cd244b439651558c3e19123c2c7e30f09454e3c087918ffe1e428a8c1750a49453e3f1872ca29b0b6c33f514b8cba1a242f287fd0ffe1f228a4c641228f13d48a2c7e10fc61ea28a1c549228319e4230513f8c5e0b9c14a513d803a00cc1bc513b9c4a38a41c88e18a2731c1c3f58720a26f18d432c47458fd61d1289ac2d90cfd44ce3b391318f8e1ba2897c0af016600da896c7e30fe9063e0c6818f0c3944ae0418c15225310541e851278c6a194a892c651093d448e20c80b68f371fac3cd512189960ffa88fc5bd0cfd4476284911b882210a223dc32704dd11d623d860d08e9144628c85110cfd446628385010cfd445e60584a71829444e041834b222544560ac8509082213ba889c3df081e0f22888c66906121fc43f98752a21f16f4309910d89a60b7433f510b895619a43c891098ffe1fba0fcc19103f1441e33085af076e1692882c6130b7a440e265867ea20319841db84b0883f107c05b50ff8c861a2c87ec7dd21f71ffc3fe50f98c3e16242438646a1ef187c3158644a1eb10dc21c80368b8f17142e380aaa1e716d412d85ec87af16cc1eb41e38366078a320c61f0c81) (ReplayFast.packedGroup 6 0xbfc14482a1060a226c8bc8031003a06a4940913901452b06648814118b506ae13a926c813f1a6404f813d047601748d5866503562ad450b8a8d158a07540eb9281020e136c5ff8c1717ee05fc8bc81f30066031406b871722562fcc3ed854518161a7c603833f008e005a0d5c699027a45d48e781ab113645e4018801d03524a04560489ba4b2311409f8c46835745d434c91cf027a06ac3088609113e495c09f889b17f1495e0d586110c122fdc44dc1d50aea226a61ec13d190a04fc0a08c69113e3132560c5c314351a661268698902f03d406580c71879174e02e86d70e1a02ac2e981c08d4b07cc05586a50e291c4e3f587128d3b49fc92b8c268d334a548ba92230d321a742058c088d3b45d491192950d32030c02e823f0012205c5ff807901564794369869d0e2a4a5c12c86110c1230242ae857515814a5e0bf8079047e08048f081f30b3a302c8d48c10902f02040fd81ff0402478410c803102f24a048e191af00ee2fda34cc1d5102e1a644ba85d112e11a86930803900d11a660ea80c300ba08fc05586d10daa1a6435086b90e1601a44ba8971000a17340dd51e580ba08fc05586d50d421c2c0bf922b235e154c51591e4a52b488c8ba80090c2218248e78bf903aa15d4647855d14e329bc2e18a70a52702040fd81ff040205e48d752918cca0f3493083d300720222947c17f0aba0702946c05d232e06fc2ae8cd0a5171f6c3855289819649ba943c0f518994a1606080bd17e14a0e50d85c3142d4a060e781d517f549fe1068205193549f637e927b8fb61af292ac05d03aa4952911d22324ef05841508302a4470024911927b0cca312c93b8141029e320c65f91151975488e039807700f2319c656815d244549ee0608bfca4ef0024625805b22ea49c411f80ab0daa1a843739276a4f30a249375277a4ca49d602d80f6a4e7167465c5271881632da937c05b2429499606280cb24c949b6140915705a549ae3ff873aa4d314540bb5267818202f48fe91a917e149968e18c66a4c702d418152618cca020c1e68c3107ca346a92fc0c301822fe292ec5c91701496e311828122d2190a92cc141028e318a92bc2031845495601d8068a4a718543048157239e0adc18152519972157468c524f8fda1b1a926c289232d492e63392498aba31d2884c6070cd244243e852478b822f3a922c7ed0e29484e909870aa48705d419c524180ba48aa560cac1157d48fe09f80ab011248f636887eb0d8948ee5b285c316c52b062e18ac0a353103c8d4520b880e102c68c46ab8ed602ac35586da8d531c1c38786990d521ae43b4920aa4731a8491bc6d5015548d605586d10daa1a6435086b90eca482e905806ca4671f6c3b252318e1e1e843b4522f80ba017c65b522d82f207fa915c17f037548a62ae9224a35301f433291a8a44f19c433586150c120adc19c82fca44b0d041c35223a2f2488601881fea43f046c64351cd8816338a8cac59d0682129c1e1489f80fe4652004c00923c246ac8e6889f199547fe332840d19aa445466c4cdf818a032c8e18c68913f45d400491cd0ce219ac03c8cdf113e0ce417e82ff05120ab409e816502ba47fa615c0cb2429227e66f9175001247348f0815705fe0c0c14482ad113e30aa907c069000603d244fcc53040a091403c8063241e051c065805b017a08141228079113e02dc2009214913f020c44f859d19ed483e1828c6f22f2007401881a9193e02f402191f90e47021c13286c70fda1c8a66fc009239a337a906c08323cf103c05b51cd8ce219bc14f91cf23ce0c0a004c063001206248e691750ce219ac906813d02ca05840ae815706720bf4144920ea43b485c055521b8fb61b9a907c07d23ee483c66f4a419482170c52152198b8625d28ffc23f18a63224637805b0196030c07a91ff242f1b9c909c7db0da9483e9038c531806016c11f80c118de47fc0659212a41b01f48fb806322ea19c433582ff060602dc19c8289055a046c903920d18de337c11f840118a6016c065920f0182485605592138daa484635086e701f5483e30986091822104423e47278d521c9a906cc53028e31ba905c0070701482611f919300b6017c62c520780ee01e463451fd818230428fdc04d0351002603e91f700c645d4338866b00120bfc1818305053e0ab419c80b7023647ec8fe8ccb18a6337c6378245028e01dc200805b2326030460151fd99be327c1018cca8d5b1fac3714009801201f48fb806322ea04f40b2816102ba055c3568079048a481c8fe81c5053e47e2903cc9d189231946408ca9018610348e551fda2ea01f48fb80090d5a091403c815702c2059409e91fd190e313c675840d240a30028e5c05b2395481602d803d017e480e03491918156464435c51fda2ea01f48fb80090d5a05f40ab815d02c2059409e80b50ce219b41178063040647348fe51ff98a633f402d840d015547f603e866518a633ec02d91fd235233da8fac063239b0a7c0e246ad80c6071414f8cca801319c4336807d23ee08bc8ba8665003e00c401a91c30d5a47ec05a813d02ca055c04b83d107a600240b091cc801300c48e181790ce219b48fb822f00f209148fa805b001247fc6358ceb19ca032c20684a70b3a0f048ec810ca4031f1c37a51ff83b6080c60591fd848a01e433284070b3a2ad40f987150d3a1b4c05580c318c6)) (q (ReplayFast.packedGroup 6 0x16243a887df0fe61fc4395873d0cd20a0416982d70416067c17681f298fb016405f814102d603d490d86fc97c717cc32282ef133621444dd8a0b113e25c4338865b0cd6311c05f8be3189e0cd40ed82df01452f8e177889f188e01fc14b830512e2185430483150f260aec9608c4902860bb40cf81a123ee05ac62692df0dfd1cee3e387188c8b17cc177889f052e19c430a86090cd60ce415a815d0f26185430482ef113e0a5c15a918d056e25c48e18031038e0b7c32d866b141626ec4cd827505a61cec3ff87dd0c8a282440bc58d0ca91916311875103be327a2f9c97125ae27242f9830903b64b744cd45f38cca27dc4dd8a0b05de227c337865b0cd61d4c3aa87570fe61f8c3ac873d0fc2201c16985f30bf61a3426a92c909ae28244ff864508fe147a177c29712e219c4335881718d60bbc5fb81d518de319c14f8c71066a4b5a177cbf7102e31ac14b89710c12184c0ea8c6f18ce0a9423c8971102e31ac63782ef03c231f45f18651256a4b6450552b592e20a5c40b8c6b18de4b5463881d518ce078463e92b50aca175a96cca090ea21f7c3f9872b256e266a40bcbf725b24aa496c82ef17c60a5c4b886150c124ba415a82bd141626ec504899b04ea0a0c39887590fd2205a974d2d9052e25c4338866f0c2a182497482b318ce0c9c0e88c6525a204da974c297054a31ba96cd2d905fe05840b28c7b18de4b2416452e78e364b963d086cca5c73194970c22104cd4b5614f91db25a94b7e3e3871903e5452631384d722914b6e8ed8c6a85df266c96d82ef25bb196c50589bb13920b9405152db85de25c46378bf703b607446358c67235a4b6663892d7941626ec17289c885df2fdc14b8c6f057a039c5f18971141626ec428899b14120bbc3f987df102f16143a842ef84ea01645f18297051225c432d872b0e7a0a0416982d7033e06840e882ed05de07cc6338717054a1f6c62286e7102d4b5663381d518d54b4e1c78c728d4f1c6c00b87a10d4d4b46110826aa59f190c966c6690fbe1fcc3f852cb82d64b1e8e286fc8e231f3c388429793760a5c4d682eb141549b62ed8c7ea44719bc3358a110a4145162ed8c608d671acc3c344f7a28a13da574c1db18c90a5e14b89ba959b0c5417e4297852e26b23a8c6270c850a5e3a8865b04ee0a5c0ce8acd05fa2f9c9368ad6959b2b345748cf297a3476c8e1811b006200748f081a895d30c0c0ae8c6e959b2b341818acd02ba05840b28c7b25920b12566c297258231c45668ce1064e1e4c57482c48f2701fc3328793022d2ba6079815f2592342a3c9c6710cde00c400e80d70f2606a2566c07f0ce21994335866d049a0cd40a98117023600c400e81a903fe08ca3c9c22102751cfe9118cae8e6b1fcc3c94297941618bc13b89710cb61cd431182d30e761cfc3a187ff0fc61d643948737100e0a0414b829503a203cc0d98acd058a300a566c65b22be18443368acd09aa199430486131792135c9638bd0959b16342a5473594162b345778ae90cb64b2c39a4ae984ee18bc32d829701e62b8c8af92cb10012b8e3328ae30c12184c26a84d7258e2ba2566c62f0cb6187c56686430fbe4b2e3f9873d25052b36308866d0aee152a3a8c9710cb62b3413b8750a593135433286090c26282c4fb84d713fe4b1e2498476959b25c432d8acd04ea1d46169873b0ffe1d4412f8308a58b1f8c3f052c38db202aa960cc71113e315295fd1db23c14af662992bb913e31ba3c1c7f30f054ae631192b784ea0a0a953c1ff19992c2e1828b0b254e2da295acc7f0cca2da43438c7b2567445463c52b18916118a957ca8d158a0b9454952ad96162cda955c05d232e06e49168c68a5530c546374b0b96160b841758b8096172cb41728b0aa2c30c248b0873aa54f0b9c57f52a5a45617562a985d4a54709d414052a180fe07ea94fc15d06054a760f3832702361a7461482091939227e0ad889ea50709dc17582d29423104c2ed47fd8ffe1ff48b546df8dbe1fb435d409f942245d404f9282a53331a42ce8c76813f09345088009013e4a72508c09f2532284494eccb103aa300a88bd11717ed495e1db8d209423495c30486150606027c94c82b7113e199450885db082e104c20c8d2b1a42129c63c529b820e136c63d5299a4ae0c0c15692958c12184c93fc47d24b310642ed52578c12184c0b09294a30b104c05b4cdf847208ec6564cc1883213ba5f2c05b19b2337c0a780fa813f093404f9223239e16fc16f918524b249fc94c829f17ca2ff40ed81e11932330402881a90062495a94cc09f049a488c94bd139060549fe8e7927ea52b059423e527f8ce219bc09a525982ba470c1818031003a0a7c5fe81a9235f076c64c5185813e093491191850cca284450d91cf0cde19ac05a841308320c0c290829f1426135c65f5185813e093442fc5db244506ae06b91c28147188c0d5409f8146027c8e791ab0ce219bc92f885f003a470c9039185235e4a040268136a34701840b091a290bf46ac42f91c3240e027c8e7925f014616fc16f9185235e07540eb928117be305c92bc6710cde196c309898b21fe2624328813501e215142305185a30a2ffa8d7c17f225646ba42fc09f10be44e605a85da90bf00c404f91cf24be028c11d805d05fe0c140d4928110be464c895c4010bb5028e8e7823b235604f404c8c3d0606) (q (ReplayFast.packedGroup 6 0xc540de52e380b2074401e806885d30ba407986150c120aec1719305016a184464d80a30bb631fc925857525c3170c5954c9b819631f2392c2cd05e10ba61718c9b19664b84612930518ce0b8c05f813d015a01640b592c70dfe0ba416687c7195a1c940ff81fb15de062c1008caf1932076c13252e1a60a319c03b82e3017e04f4056805902d64b1c37f82cd0f8e32b436581fb040245f2963c0cb00ee4b8264dd305017e04f402c828f18e2032c96542e3860a0b8c64d92e2a3db47b435c52a7815a05e40bf92a699374c1414482fd051e31c406580bf027a016464d92c702d9326e338866f02d24c1409b828905fa0a3c63880cb027a02d402c84f101ee1b8c3f586b919360e24681838f1a02341c1f78422993719c43378169260a04dc14482fd051e31c4079816709aa02fc02c806b00e200f40ea8c9b256d4b8e18282e305120bf465982e105ce26fa970c10b238b4714379517d8072021a0ded305027a4a740de826f18d506f609e929d037a02fc02c80770e561b8c37487eb0f8e1ae436b870d04de30a48be803903a201a294ec0bf03aa08ec8dc4d1199ba1ebc65541bd817e04f402c8d1100ee1cac37186e90fd61f1c35c86d70e1a06f40ea81d104de45f609e80b5193a05fc12080ab038247342a98ca38bbe33c2171c30502d24c14338866f026e0b8c68880770ce219bc0b49305026e016409e8d110e561b8c3f586b90dd21f1c38681bd03a2075437387db0de6032c651810d0216129c64d8c9d19d6079c0b287e099372bbc9708ca91936059494e8ca0837b02fc09e80b500b246e4034823b04820924002803d193a06f457785530bbe3372688c0bf260a04f468891b9047609046358aef18d1344698281d503a245f2651c13d00b2328c3e386e901f1328e0b480bf0d7e3444651517da5c631aa688c70d0ce219bc0b49305026e02d40568665007e45f41e691a907d234428bec03d000a329c98681d522f94c3605f813d016a01648dc81bd048e09242a98d050bbe466a651c6710cde4c1409b813500b201a403581d503a2328c653917da5c23392651c04b016a02b433283cd07a20fa4651809522f90b8e338866f02d24c1409b80bf01e604f402c8c6700ee032c39586e90dce1f1c3ed86d70de6042c08682e3197246a465d42e380ee04f430a8609094e32fc0b282bb19662c2c17183b901554c2e121823919c14c2601c803b184a047c6205307849633728f9c7d9230e326a0e6c0b5016202b43328d0507a2340c01a833b23e60732982c15f2607227c980c6090c2611f28c3c0b1230d462e14480b123154bfe1c78380a5fb154c0e352fb827a1a1c17a92f9860a09ba97bc0b525eb15942ef52f3815a465c0dc922d190946e602c920f0f421c3c0dc8011000a46e2907c0590d821bac90752f1a37603d2977c40d231d484e90981bea5db199459182e515f94bae34382f4a5d302ac17a86d725bf1f1c3a552dd990a1ebc64052d1817e02e464092d118414b662ed8c96a5af0c141008266a5ab2bbc60e52c98812316295bcce1051e313a95ac0bf0172318c60f832725c14a76065814700f20b34147810b0e5649b690d86f2a47b1e8438d4c9d993a477466351f982fe47e417882f5059a488e343926ca3f31d243a687db0f421c2c36c81c10156154c20685dd231d47d68fa8c7e8f5f062c3d751f5859a33728b0c3d119c930fe06a91a28ed71d3c3b54be3862a09ba577c07d042e07ea571d23d01552b5e0268219031606a2568c6d301551f8666382cd19c11f6604091f68f5f020410a81fc8f2706248fa4751859a042a39ed27b0d911cae06580f48d1b0b340f845f382ba0bfa105c07903e1028e14b82ef0146082c44f807f0ce21854304866d02364afc2f982b48c8b187c3a840a38c8a028c64f80a30c8a082c17792a11936266c4c3929d25b9191617782970c8a06a444f86150c1200c40c491c30575191603f86710cde199400e8051009a045c0a9813a8be70aec8fb847b0465028e177807f12e20674051820b02a645e408d80310c8a2bc40d08ac48147028c105452d85ca0c22051c97103be028c30f87510fc21f8c3aa81db033a0bbc44f807f052e05a40a9852d22f2046c0188645254217cc0d0830d15ae4a741938cc68be70bbc03f819d02a6046c8bc80310c8a261a051c97103b60674177889f00fe0a5c32d820b02d2054c8bc811b006214b42f981a10c8a2b145468ac301460af454946458ce219b40ff82348be70bbc44f82970cb62bc45778ad115c60af456b830d05ca1d4c3ab87f30eb21cf440382d30bf61a32296c6150c120ad48ed91f881470b9413a80a305a6076c8b0420b85de082c0af815d027a0a5c2f98645057a0c1444f8665141627dc4cd8a090e5614b49608c5f09ae1a1c4ff922318c114b605f8a0b0c4e26ec13a862312e2196c3c980130022033c06392b70e6205ac3ac86fd0fd21f643ed87510c0e1ebc2c0852c8f270a5c1448c7c8e5719944fb8a0b1916325426b868713fe488c64b420b852e17cc32282bd060a0164177889f00fe0a244b886150c12196c8bc80c501ae282c4dd88511336282413a8be318fa30fc39580f50dd2082c3e3809b24be1c6464383150f260aec640819f034247dc0f98c848e57053c0a6916b05a62004176c7f30e79082e01d82750c46016437186e90fd61f1c35c871900d6) (ReplayFast.packedGroup 6 0x4bfa148c0fb015a02d40b0840d027a016403b80ab0da61fb438a87730dae1f1c3a5828b0da21fac3628d070d0e0b345b292910aba32ea145c077081a04f4332865b051632cc9538be71a0a129c2ce8b5903e62f3c1e083c3059e1a04350428b8cca196c34382cd16ba0bdc5b484a7094a166c2cb8cb917d20a441459108858719941618c8a85c703ec0aa8161037a4c1433280bf018202e46318c8b192a325c6438c2119262bbc8d48c8505873244166859d094e2d6207dc1bd01f64c1409e80ad00b231146258c5f00ee0b0c96485c7189a07fc0c58c4903a244e4630824905c6217c06080b925aa313a42fd1a10375171e07d80b5228a03ec6258241037a317c96482c3260a311403b8be1027a0164332865b0b8e316c253859d179e2d643408687059e31549298c47017e02ac36987ed0e2a1dcc0f983c107861a862db8347069244222e3c2c3260a311403b813d016a02b402c866507a2316419d834b0aba315c01f838f07021d8c3b287ed0fb61a6c36a80170156032405f80b91876311c0928c1c837b03ec98286150c1205940b182bb18aa311462581bd03aa07446278c490f5e3134166913918c2171c0d98b030b9a2bfa2e3c0fb02c6312c0de81d5189e44e49828c4502ca31540e88c490f5e3134166885f0b8e1a845b2485f8c2218242ba8b628d43058c07d91390b8631822e3c6110c1215d20dec0fb02c6312c0b28c5502b2311c30a8609057602d40de8b0b0d7a45141619305188a01dc12380bf027a02d402c85c70e1e1e8436c86c101560ee420586a118b5171e12381b905c20b9c51e41bd81f6058c62582c302ca315412380b500b206f40dd85530bbe3184171c55d18b10b0e056817902fe07fc62641bd80b203ec0b1816518aa4c146228159188e02fc03b86150c120aec09e80b50ce219ac38787a10db206f419a92ad0b8e45120dec16301f6056462380bf260a311403b8c4b02ca3154123813d00b21c3c3d086d901561c2c3ed87490e2e1b3405a81bd189a05fc16682f303ee17448a241bda60a058c622807702b2311c05f80ad03f62bbc100917d183903ee30a860901e606f417182c310be0b7c15d80fb051e233c58780cb048e0b7c0799305027a016457a816713422c240bd91bc95eb04f41478247119e2c3c065805902b2489a512c40b191d268616f930502ce33f46758327186e2bd207dc1bd05c60b0c42f828f01e6185430482df0576233c5878059049a030489c89a101f6289469a40fb851e233c58782df0ce219ac0ac833501f5289603b824716f233641668a2496f304f405a80ad0cca07fc0fd803504020f448c984071a49268602c8247051e233c0609139161e01dc982813d015a49944d08b790d0e10349744b79a33e47d410081fa961f091c982813d016a02b458392ab0e161f6c3a4922305e9233e1478247260a04f405a805903aa07445878c63160e31bc6358c65064e1ebc95a88cf23f231a2587c1d103aa0a3c123813d016a016403b8b0f190e4b4496e817f059a2c0c17887490e961f6c3e3870b0ba607042ea8c96961f07440ea828f02b22c248e38cfd064e33aa584c9a1059a32745bc832705d22c3c26b817316112de666587af193d217e17181bd10be322c5bc81d519e6338419392ec96f34c1442f8c71037a322c17180f3193647b416192f102e22de489c8d0e96f34c146388077254e03cc09e80590cca0924206925d256e4b640dd870f0f421b643b480ab261a02e46828c2d094e2bbc5bc92e58b3a333296cc55d1a0549761248059018202ac36a87db0e1606ec2e0925c90bf03cc0de8c9b23da0b8c982925318c6217c972930518c601dc09e80b519120c5464380c125b2321c206929323ca321242fc1d519122f8c64342c3837a03cc982885f19360b0c638925318c5326e0ac816519150b0e42f830505c606f407982c303aa4bb49298c9aa5db09bc67042c381e606f442f91ed060a0b8c05a86150c124b9415d92ed19e64a9c065830501e6016416181bb0e1e1e843b4930d1a0a129c979530d816a02b433283d11a060cec2048386858702d430486130aa6177c68785571a1a11dc32882c2a5e701dc09e86f702191f4e3f987d30c0d4bc695380cb027a01648de80b525db09242ed8d0ea5cb0b8c0de80f3016a494c17e828924ca092496c526580b2032c09e9227a5e24bca8f6cd0b24a6325242fc2e301e6185430482df0576217a61bc077048e02b402c82cd19b207fc0fd8aef02f2080461b81b9017200e404392e50e1d471e0ea826f19d503ee147824702b2032c09e805901f61ba43e3870d25e6075464dc26f190d2c1e63d815918c5217e14789a105ca26c235ec66525da0b841738b5c85d319945838b7b05d62cd2171c1bd190605640799300837b0b8c17481bd0d7a217c1448acd1961217e17182e9037a499463e46bd85d20b8c0de816901e602d4657885f244d06f60b280bf260a04f405a80ad00b219940de8c9b238e1bf437f87db0f8e1a7c35e86e70dae47b403481d5036206bc6358ceb00ee032c0558017080a0cec8b051ed827a016400180f6a38f02fc09e816a993706f41448165017e4c1409e8059159a31bc67e80cb1936327c8f692e299374c146378077017e04f405a80ad00b21ebc665816b238e090437f80ab0f8e101420486cb252233da0ded305027a4a7464d8c6b18de)))) (q (q (ReplayFast.packedGroup 6 0x2d7417b84a7051233941e88349806a0712167c6090c260d2207dc0b50bb603ea103c1e1072a073602c923481f7172c98280650fb2481c09e80590cca196c004859b01f6073403287d90012166c2e59305240e04f402c86710cd61a0416780ab040e1b546318c85066a1f6c1668b3b166e1d942ce8748840f05642e5806500121f642cd81cd0d024c14903813d00b202ac36886d70fd61f1c390874b0d421a1c5838cd9059a0bc41449187040e32a2350d30500ca1f6490380090b3604f402c80ab0dae1f1c3a581cd05ea0a2417986d10fd61ae40aa85cb0d021a848f9803d03b601a2350d30500ca1f64903813d059a028c0f6918715d24822340d30500ca1f64903813d00b2325c66e91f502b234d48c780ab0da21b5c3f587c70e421d2c178918b040f076c1018264839b01943ec80090b36172c9829207027a02d405680590cca07341038c7f192e47d40aa815918c234d4065918f01561b4c36a87ed0fb61bc43b28111094e349c1e88d1f06760d2c1bf838f1a2d081e02c930500ca172c00487d90b360734903813d016a02b433282070d02167416780ab0daa1f6c3b287490d4231dc1e88c75119f0cec1a592d306fd1d2616780b5015a016433286870b9a12940ac8c9107a2323c19d834b07020e3c64644a5816a02b402c86651a4a0f4468e833b06961292167ca25081a0b3a350c2cd0b964c1403287d9240e04f402c86090c2602ac36b87c70e960bdc14483490fb219c43369187190208bc1018a8e8d0318243098c85069305540ac847c840f481c09e82ef16160a241038c8523fe05541a3d2891899081e09e82cd16d21a1c10387150fda1b4c0558a25059f102c0ac8d1c840f07d412a8a38839b1f64903813d0cca196c07dcc9b191631c45f38d0f199a342c0aa80fb18aa02ac06586d30fda1bc438a8773039a167425383c3068e2f3c00a811106921a040f982cf040e44220e6c13d01f602ac36a87db0eca49e40e645cb80ca1f6405a80ad0ce21994335866d02d2176c00483350b3628bc2e5830704be343c6668cf30d4200d40c483d1045e34142ce8a168d4301949828c710fb2481c09e80b100b2071414482a51a0631542058c2a8b97019405a85db001219ac3388169066a28bc3ec859b260a19b435085cb18fe3374467822f031201943ec930523ea31fc09e80b100b2071467f8289054a0bc46308749019648422e5d30500ca1f64903813d00b2172c8e94a418df205aa350d30500ca1f64903813d00b231c468785cb01561a848c945cb8b8a172c5c04a2f816a176c12d8259145e29046874a2f84b2096c517825904b602d42ed930500ca1f6452091f48d43076c36a8ca10d421f6c8c38c550dce0a243954b03a416347c2018d2695eb342c0b18c5493431b44055490da3523412467c307059a2a1a350cca119e60a948c3459ba61608f46664065816a176c03242e3a40e31a40bf885e81f71024681406581f6058403281bd837a09241258cb2837b33141238d0e80cb0b8c07d815502c206f4982813d015a01640328cc518fe325c6878d35231e01dc05586d10fd61c042cd8cdd03fe07ec0bc818b040232ac0e885c7807a068a2cdd30518fe01dc09e8059231e02ac36987ed0de202d40568665059a042c0878003094e349c1e683d3247e0a2e61c91a91a5d019617180fb02c206f49828065197e342c63d828b19b20b342cd840b1a39166e1458cd902fe4c1463d8077027a02d405680590cca02ac36986d50fda1f6c38a876503ee167469283d11a3a0cec1a5855d094b4bfc68a428ba60a31ec03b813d016a02b402c866503fe00d40bc818b07a232a469281d1080e217c2ae8d1c80cb0b8c07d815502c204f402c86710cca19ac20684a5066a01942cd807701561b543ed87650516171c6418cb3197232bc34386a08b8f233c2e381d503a23272467c66b0ce205840aa8335015a19940bc817b254e07fc64e8687190a334c350c307094e2dea2e3c40d027a016403b80ab0dae1f1c3cf86d50fb61c2c335867102c2055419a885f03720a2446786870b8e1a8464884a70d79233e206813d1a0a129c2e484e08b8f1a1c35083070b8e1af2350c077081a19945bd925d0b8f129c672459b8cd619c407d816102aa0cd42069305027a02b46338c7118c631ac634868703aa0c1c0ff890d02f24972032c66b0ce203ec0b08155094a0cd42069305027a01e40328c6718e2318c635817f03aa0c1c92e44a5881a0b8c982813d016a02b402c8665094a028c633859b240e4a6405583d10daa492c63a833b06961f6c639876525fd166e982813d015a01640ff8aef0f5e05e460f8c6500ea0744924885e894b1034171813d00b201dc05586d50fb61d94032828b0dae1f1c3cf86d10fd61b1407d8161015a166c34384a5094e334c0fd8aef040245f4619459b80ee02b466681fb15de08048be8c2c894b04f427043c18d0e129c27042918cca33346698687094e2f2a145c0b5015a016433283d1006a0cec1a581ff199e32b41e08cd080cb1034171813d00b201dc05586d70f8e1d2c36a87db0e161d9436987ed0ee61c5436887eb0d8a03ec0aa8161016a02b433286110c120a2c1e683d10aea0f4c19d8291069646a4252859b00ca4a422cdc077196a309401f808880cb01dc02c855d24560e04032838f247e30ba252c0591906323c64683c18aba) (ReplayFast.packedGroup 6 0x33945778c32987715d49288b64986f016404091f703fe32e40bc818b0492329c0e8925110bd30be02c919703aa33dc18a8ce4921b28444864c2b8182100c103490d921a34aa614c31519f90d26156872b06912fb62a985d697cf030405c8c2881e703cc0554be1a3b63392587c08103fe009c57a490d9422243257ac081016d24361da8751894e348236dc01306fd1a9e01480b68783080c04f43b5882e176a167c08103fe00d4332841707a103ce36a927b00d9019605a930501e602e40328c1f18f246a42ed8b0e858714542144065859e01920facd0b1a0e30b4253890c81f733646138cd5094e46a4669406581e6030405f8065190e03ec8d68c8881f703cc05f80b91842324c8d48c9100ca1f646429139192e16743328c8b01f60b3419f8b59191a0ed41f78b4c81f703cc05f80b91842324c8d48c9100ca1f646429139192e16740608c8701364c149038c8b05860b3464a8163188e032c07d8c81031208848fd40fb80b200f40be86a703ed03ce98280f318ea03cc98280650fb2481c09e805903ea03ec0aa815702b21d441e080ab0da61fb437886da8d0731843418d0e8db731646688d030d07032c340c2cd022112a634389fa85ef1b6c05541f581e64c1403287d9240e04f405a80b1015a016407d815702b2340c3a883c101561b5c3e3874b22720bda0c2c2cd0cb6167425384a907762da40fa81f7077e2fb434181848693317c2538c5a85ef1f6466882cd0cca347c68e84a70d0e346417b83d105120d2207dc0fb02c60594079930500ca1f64903813d00b2316434080cb23891d463a882431a051d463ec8cd08d0331646688d0301961d420c3c7db0dce12920b3ca8f187503ee0c380fb00ca4c140b391ad01e633d21e0c0b50bb64bbc68e418780ca1f640798cd102c244e468e8d03059a347c084c687137d03ce98280650fb2481c09e805922721a040798c7f18d22f8412280aa81e70f0489c80650fb219940c3810915ea2d640798165199a343c615859d1a0903ce079930095eb061c08480f3078204f402c8af502ca4b1c62a4af5830e03cc3409139260a01943ec9207027a01640b3917515ea02ac1228c370196313257acc2f030f03cc5f3410981e60f043409139260a01943ec9207027a0164084818701563114980418781e60f0407d930500ca1f64903813d0da61fb4378810d0196061c62a410981e60f043409139260a01943ec9207027a01640848af5015630dc622c165187733341228d0e986f01943ec9305027a02d405680590cca059c8ba8245189a336425384a519a61ba41e887c706760d2c3b3837f071e333a57ac3c1027a1b543ed86e7185e13540b284a515e930be36a87db0dce1b443f586f901e603ec0329305027a01640b391ad191230bc0b591f10e5530be079868100ca02d405880ad0cca317c2538c5b07a2285c1a58c5681e70f043409139260a01943ec9207027a0164079816115ea3334687824501561b4c3f68773185646546824c2ba60a01943ec92070d0204f402c83c12272343c6668245015602d405880ad0cca0f4450b834b1a01138634384e08783019489c93050fb2481c340813d00b22a3c05583c117c12f9e0ac930097c31a0489c8065260a02d405880ad0cca2c3c1e88a17069631ca1e0c3c100ca1f6466a930500ca1f649038681027a016489c8a8f01561b4c3f687150de203ec166810b002207c45bdc20104d52de622e849e960f0f4c1e64ae98fb23352252c05901ed0f0698280650fb2481c340813d00b244e454780ab0dae1f1c3cf86d50fb61b9c36887eb0df212945878b7919ba334c5748c85160e0f025bcd139094a2c3c98280650fb2481c340813d00b22a3c05586d30fda1c541668b7b03e208045bc4b7ba272129458782cd260a01943ec92070d0204f402c8a8f01561b5c3e3874b01f602c40bc87d9151e071414492f905e12de613580fa9677016405586d70f8e1d2c36a87db0eca1b4c3f68715071e0cf41c08553038e072c0bc828903e24b5c1784b0f80ca1f649828b0b81462c2694c8c7e878716741e14b07a60a01943ec8c69027a01640b18c4d0e564b1c170816a95d304f40ac83c187823362547c243260d12963409139260a01943ec9207027a02d405880ad00b219941d883cd07a20f7c8d483d3094a3374667824b142e02aa252c0350d024c1403287d9240e04f40588059048602ac2528a1718e630bc01c8a2f247e05546464a2f89aa4c0250bc6d50fb61d9419d803500b20e3c97e8380894b4c1403287d9240e1a0409e8059048602ac36a87db0eca02c450b815925fa129250bd3050e9319c433781368d430a240e24681a27201943ec9305027a0164205840918fe33748ba8d351a1e058c16692c718c1172e8d68cfc830f46b462940fb80ca4c1409e80b500b203ec635818719c205840b28009189e33ac2ef92f70196154c6778ce3072a102407b91330709061e07d80b5030e47342ed8cf0830f03ec2e58ce2830b061c0c285b722110eee12182cd0026005408883bb03ed172e98280650fb2481c07d8cc7048604f402c80ab0daa1f6c3b280b5015a19942e58cef072a1a041c0833b06824582340c0b50aa6155465145cb8dae1f1c3a5930501f631ac03287d9198e0b3409e80b5016202b402c92f719e2172c6758163258e313a2e5c7d9198e090c16686650d0e)) (q (ReplayFast.packedGroup 6 0x172e1838b368b2f100c2e58b028777171c121814900ee016405586d30fda1bc438a83bb0b2e320468c45978776165c07d4349829201dc1a445978b2e176c68f45978832347a1ddc5c7048601dc0a4805901561b543ed87650da61fb438a86f1059a03ec26a80650cca196c1dd8c8117d232342778c990b2e0dfa64cc3931a46140c69045978e2a01dc00a834303ee165c8854c8d8b8e090c03b814900b202ac36987ed0de21c541dd8c8101f610446904c81859a090c0a480770b3a07dc008810a877703ec1dd92591a4d0eee2e3824300ee052402c80ab0daa1f6c3b286d30fda1c5437880fb077630a262ac3931a6530a603280590cca2ba4277837f070e0e4c2a985df1a5e140c6994ae98822106469745c7829203ec03b86650b8e020c20a83d1006a2ba40ff8cd108160ed466e4ae98cca105404183d1006a07fc332841501060f4419d805919a22ba43b287db0daa02ac1da8a8e8b8f03ec92c8b031852092c0a480fb00ee016405586d50fb61d942e387d919a63344611c7d90682308c574c06500b21994277837f07262ba2611c41119a9171e614824b029231546118c81029201dc65b824b00b2171c0554701991e445468d45c7810207ec0ff820102f2062c36887eb0e02338c65281d50b8d320612580770292016405586d50fb61c2c3b28c811972494467281d5037600541c34c8180ee01640558341021230c46574c41997a140c65d4c3181021b4c3f6869b0da21fac35c807700b207fc00f803102f2062c64c803d03b6005c03680c907260e3c6208cbd230632d2084c34100b202ac36a87db0eca0422611c08100ee016405587af15de07ec0ff820102f2308c36887eb0d8a01dc6528c31007a021a611c07700b202ac36887eb0d8a308c01e8c57010e309262bc0590aba074442f4c238da21fac362807722fa308a62ac24b00ee052402c80ab0daa1f6c3b28cd3195a334402c9228985303ec92c8d271606337404091f705be06f40a4807700b202ac36a87db0eca347c0328665068230a41c98d331a5e30be208850309dd30a602c837e97cb1b543ed870b19ba02048fb8cc505be06f403280591a2207440bd81ff0372009c0188289051e040c6304b6583aa2d8e14791b8960f08f41238cae95d333542818cd68b972844690434981960a3c93741859a6a172c122840b00ee01640bf83490aba2ba442f40fb81f628f40c24ae983aa33aa51ec065142e34aa0c2c0fb030a02fc0608c9519d611ec67e490d8aea0bce2ae8b62830b243407d8d351a4a101c0c28d0b05e633642ce8a3d0b9732fc2e58008947b243407d8d3505e6336403b8105069233ac0ea8a7523ca4a6c51c434980ca30a417f42f380ee019402c808123ee46ac65f81ff06060bfc100824902f2062c1448305195207440dc870f0e0e1e843f586d90e4202ac132813f19d6476c64a4185921a03ec69a840700ee01640a4824b01561b4c3f686f10e2a1dcc17987d9030a3362179c0fb197e243469a80591a3a101c03b8149049607d605586d50fb61d9491441098aba0e1a07dc90d00ca0d2407d8ae902120bcc05f80b903ea314c00442f381f624341a48ae9021230dc122808325de052c03b80590cca02ac36887eb0d8a0bcc0048ce11a0e2f940fa474b840a2c1a179c90d01f60d24574810900ca285c68391ad19f504260a58077059a0bcc05c810905150bce121806301064bbc032805901561b5c3e3874b16ca30bc34382f323ce28f46734c2fa5de090c02c80ab0da21fac3628c2f19e128f612f8a3c985f020c332828b1a5e2f96102840f160f2c1c6254b65a5de016405586d70f8e1d2c5f2868725f20bca574c34900ca2d9461780bf018202e40fa8ae918a7285c8ed8c928e7f1cfc6584c2f921a4bbc03b814b01f62d9461b824500b202ac36a87db0e160d240328a17185e346a50bc0830cca285a617c24500ca016465d8d0702fe1574181828903812d964868609069218442ba80fb059a2f943438b6497cb199404180651a5e285e20786a78d4e0f4207dc0650c12184c50b80fb0fb2333418182ad08f903ee5f2890d142e30dc1a4806501f630bc0de823f04920bfc6578315196130be332808303fe00d41e783d307a2103c0fd820125de052c03b8c2e986f45d46874be5942e0d2448692ef029601dc02c8cdd195a333412480fb24721b9c032830305122f94626927719952f863f5875b06bd2ba65f391a919cd285e1a48083121a4bbc0a5807700b2199407d8be100c61f646688a8f01562ba4889840f199e285c1e840fb8106019406080b901f607fc01380b7081e339c5778c3497c3243416f81bd0cca0d2404192ef029601dc5f081fb03fe00d41e883cf081e30da5b2cb690b822d92625c039011530de1e98201185f016405586d10fd61b14046809518692f8648692ef00ee052c16f81bd00b202ac36887eb0d8a19941a4808319aa03ec2078039160e02223a8c0bf01822f846484349921a129c6938c3719a60914977814b00ee01641a480ab017e03046488ce504de0c9c67b4349921a129c6938c3719a609143a8814b00ca016436a87db0dce1c2c6228d0506060bfc1448c2f069232e2622c6d70f8e1d2c69382450296182430982cd0d0e0bcc182826f19ca0c1c64881770a2a11ca61dcd270c22182461d4c37921a129c69392ef029601dc61b80c10172) (q (ReplayFast.packedGroup 6 0x3ec03286650cb62f941668b5916ba2cec08886870d0a345c00880d301a22fbc697911303e231142d8859f22112fae03b86650cb6105c2098d211a0e2fac67a8cd4991f323c6824d0f8fb203ec03286651a3e165c66882cd16b2167468c46818daa1f6c3b286d30fda1dcc378828b0fb203ec03b806500b228f42cb837f1846004c3404a3d81f601dc69a8cd9147a0f0c692472b8e5631621e1c341078506160c28cd899f7106423e4cf78fb2336420a8c238daa1f6c3b287d91846334a5f2c6d70f8e1e7c07d84e117c933d6166824316b22d7405585990b3e1a1436987ed0de234540884a418292052c685428b80ca0a2c52084010bb645d42058d1b142e2c0a520c28b00ca0bfc18a918d01f619945208cf51976285c2ed80b7197245d404089330b3a32b267ac28b00ca0bfc18a8cf514820a2c03282ff062a463407d86650c2218242ed91750aea157449880b6999f19946844c8980ca0bfc18a91db19112906145806505fe0c548ed8a41027e3222520cccf051645d403282ff062a32c4032828b05fe0c5418291db00ee016412480ab0da21fac5208c88999f019414582ff062a104c67d4c55a42602aa49dc241232d0a2e14580fb1276176c62a8d02991f199404092e51265315661b8d11196524ee1458d07196603ec33286110c12104c68185751273342461b428b81f60a2c20089390bb624ec610c665020a19c43378b031a3646a4667493b80ca102c5818a171a5d24e689592ef1a6a102c67b428b927224ec0a4807700b201942ed81bd01561b543ed87650516310436887eb0df2199427784f11a3644540b68c8e8517199403284ef00b234bc68f850318aa0a2a49dc0fb0cca1844304841108322ba45a18d0f197524e607d80650cca30842ed8d13197e33143438939127602da689c14900ee016461085db037a02ac0de80fb0cca1844304857519ee344c684c55d1a11344e36987ed0e2a1bc40a480fb00ee199432d8d3517de2f94166817f16b22d7408881f116ae1a1406980d10b62156c8844c219a2606f4538814900ee016405586d70f8e1e7c07d86110c1215d4610814900ee016405586d50fb61c2c05780fb0cca34cc2ae8b5717960b34175868719b248b40e04d33829201dc02c80ab0da61fb437880fb00ca199432d8d3517de34bc5f2840f188a0b345ac8d2396ba04442cc859f0d0a345606980d12211344e0a4807700b2105c2098d211976346c1a0824701561b543ed876517da0e1a688c6650c221824687c55d0aea34265e585c3179134063f6877299ff020c1e646db8db6044267bc6650c22182468e8d1f0aea1a1c9238bca994b016405586d10fd61ae4036800510bd308665f84e1198929c607d86651a3a32dc68f868716ba0b3466887af194a0744533490d995a2bbc612428b86fe0e1419d8341197a49446934107985a2bbc66640fb80ca03ec1458107017e030405c8c8b194230848ed82ff00fa324c18a84111951041e083866501f6019453884ef121a346c28186090c2611e493b8cf49957176c61b490d8516340c083c0fb0cca019453884ef051601dc02c890d020e176c61b80090816338467b8c8b047e0e4c09f8c8381561b4436a87eb0fb61ae43b2806b000e0dfa083c90d14e20a2c07d807700b219943088609195630dc2ba840b18820eec3b287db0daa02ac09f8107194233fc88a8c830aba075451b4cff8c1218442ba8cbb0aba48ea645c665191533de68385031a1132ae53885da9917341c88a8c8a921b199407d806514e213bc145807700b21824309890d0b2e328c2ed8c371606335c1228cfd015633dc6828cab1a4133f6082813f1136322c156830299ef0d04031806500b21b543ed8765070e154c677c1c7005a329a66bc7d90cca13bc304861319aa3334655c50306060ab423c490d94e20a2c07d807700ca01642ed8c37081632ac62087650fb61b54055813f121a328c6488c531915328e332911523b6341a486c28b14e2176c61b840b00ee0194655805901f631043b287db0daa02ac083813f0ec21fac36281050ce219bc33283b11946327c042803901120edc4868ccfa22a04da620c40b0cca0194277805918820cec1a08cbd24a232641c24cbd8cca32d604183d09957091412481bd05fe32b418a80811953463405b4c418816199403284ef00b20dfc1c383930aba3102538c0fb16860a2c07d8419186e104430886091a0e32a46738009197615d42ae81d514e132a6032828b01f6104468382ff062a33ea380cc9118fa316a1ddc23f049232ba145c0fb0cca0eec05f828b0e013206147859d15fd2d0e2088d1a851703ec1dd80bf0172308403e80c11942327c16680650cca18443048c8109de329c2ed8ca3051615d48d483cd192632ec1f485050aba171c1d48b42994f018c05b4c8181f610546404c218cca30d488a8c209947199430886090bb615d465191151922325c641859d05e5328e6908d2f0b3a2432650c665190e44546734c9f8cca326c88a8c8515de308264dcc3515de3352646ccdd15de30e2640c3bb0172030404e80fb00b210445748d2119ce30d41a08aef19aa0b342ce8be90fda1d8c1bf806714712fa63788715190124363088609121a32ea1afc6bb0fda1d741af45c787260e3c68943bb81f601941dd84150b2f020c33286a687770eec2cb8d190b8e0eec16683b91375) (ReplayFast.packedGroup 6 0x2d64695859d1a42105414543479422034405c80c119ce341c64d810f859a03ec33289b681a303ec068810f0db20d1c8ba80090d0649c40ea86808db3043c06880fb0ce21994335872b068e4bbc34186db0db20b345ac8b5d0ba234d488a8335192e1dce1838b348db3043c1a392ef186e1b64685474b840a2a2a174c6bd05d11cae08780d101f60d1c97786830db61cfc205872a8e7f19c4332866b186e337469a808123ee44546628335192e07541838a3e8db7043c9778d2f1a561b662058c208d0747346784347a256043e06880fb0db6043c1a3917500121cfc340c66514ce170c531459780b207545f24347821e019418186db068e08e42cb8a11051201dc65d82ad18ba032c0a3926e8b2f1b6c1a3823900ca043c181828900ee01640ea91970e1e1e8436c80ab02962cec2ed43478db6043c508820780ca0c0c14482ff060a016466a808123ee46ac0ff8cbb040205e40ea823b23d5043e36d80d101f601dc02c8beb021e1f642cd80ab0da61fb43788347040e340c5f58680840f0d1c1038beb00ee016436d80d1021e1f642cd80ab0da61fb43b986d10fd61b1407d86650b2e341c61b83c31a0a020c8d4840f0e9630b22cbc34717d601dc02c86db01a2043c3ec859b01561b4c3f686f101f631121a3c10f0fb2332c668810f0fb23354666820719ba2fac03b80590db603442cd80ab0dae1f1c3cf86d30fda1dcc07d86710cca19ac1a386bd05d20cd488a8596868f1f6403b8289054a0d1a2cbc4e11479081e5f5807700b21b6c068810f0fb2166c05586d30fda1bc42cb86831a0e104c2ef85530aca340c1038d0c8d0703ec340c0771889165e3ec8cd50826177c2a9856519a2081c66d410f97d61b6c03b80590b2e06f405586d30daa1fb43ed86f10e2a1c2c08789391a0603ec0f38681037a2fac03b8665059a2d64088801103e20814930868324e63312341cbeb00ee03ec1668111018a19944748b5d00ca01640ea919724560a242e481030d0524e60878d03021e32dc0878beb00ee01642cb81bd0db603ec33281d512721c8468f85c914cd24e60878cd08e43020405586d10fd61c8462a885f051205e435e81fd04020992087cbeb00ee01642cb81bd01561b543ed870b0da61fb437886db1272043c1668cb3186e07542ae922a821f03ec03b810e927318242cb86110aea03ec3328ab3127232ca559c0fb0b2e30bc5f5807700b206f405586d70f8e1e7c36a87db0eca1b6c5598cc5195a2f2c62084e1197d2f2e2078c31068232e2559c0fb0b2e1824308857517d601dc02c81bd01561b543ed870b0db601940ea8ab3161e199466e928d0aba2d5c1758bca956703ec2cb8c2f0c1218442ba8beb00ee01640de80ab0da61fb43b986db015e10442078c8f03fe2acc0fd4c8f99ba28f42ae8290985f182430885750cca32ec6848d2e8b2f165c5f5c149027e322c520459797d6165c068930b0db603ec03b805901561b4c3f686f1185e32cc622c2cd021d30be36a87db0e16104c02c81d52549165e36d80fb0cca32ec2cb8d0697d728445f54c2387a610925f5c6db197633546838247010207fc0fd8149156705e41008c228db7034407d8ce70db62fac530cce3001232bc67886710cca1844304866d0aba15d45e48b5714c2074464e81e70b3a07b46728ab3235208ca5f5c6db05be034467385bf082632aa36dc0d119c60344670814900ee01646228cf1049602ac36a87db0eca1b4c3f6877319ce03ec0328665191e1f6466386db17d60e4c51e8c2f19d1323e6788ce717de10446204c4581a228446734c29859a0a3c57e459783aa165a39fc1d50e7d308e03b805901561b543ed870b01f607548c981b905121af25f7c6090c2215d43328ce1195e33c467587e18d0e15745e546db80ee0164068930b01561b543ed87650da61fb437881e701f61f8436d4beb99c2061467843bb837a0eec8cd4be5815e07fc0fd8179040247aa5a1ccdf048232ba517c06d0d721fac3b0837e8b2f0b3451940d180ca034420085970bb64bbc395cc211a39165e20084030516285c2ed8b028517165c69040d185160194068814919fa476c6518a4081a30a2c3ec8063020a0194338866f01a228bc8ed830305120ab439580b700fa04da395c07700b23344069824501561b543ed86e70e5528be068828b0fb2018c07d80650d02176c6878d07186e285c64780b68d032d0c66880d31a0634740c2c665059a1a1c5ae40d39a3e104c68d40d185161f6403b806501a20b7c1818289055a034c2ed917517ca032c517818519ae091493740d381a20a2c0328303055a1f6407d807700b2034c8ba8a2f030a104420a8cd51a4209143404be581a20a2c0328303055a1f6407d807700b231746268a17048a316c340c0ab0786340436940d38c12184c67d40d185161f6407d807700ca016433280d10bb6059c05586d30daa1fb43ed87730eca034c5f28681147a13bc2cb8c2319320d041e18c2897cb01dc02c828b0fb203442ed81670156018c07d80650cca2f9416688eb016d034614587d900ee01640688b3b02ce02ac36987ed0ee62cec14587d901f601dc67b8a3d0822105457483c31a412cee20c84131a55034614587d901f601dc032805917d6059c05586d30fda1dcc06880d3999a341c61b8a1707863412068c07700b202ac36987ed0e2a1bc426a828b00c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae43f586e3018a129207dc0d301a201943328109059e1f642cd83b5037a050c07d841509de1d8444f8c630a1231e20dec6650106034403286090c2606f42e88c74837b199404180650c12184c2e383b9037903de02c86d50fb61b9c07b8c5c837b034402c81bc8b8f034402c889f037b31ac9038c7f0182102c05586d50fb61d940de88cf19790b3e08480d301a201641678099014e03ec20a8cbd0ec20cec1a5889f08da31cc6358c7518ce171c01f81d5145d0b3e0698b0701a20b3c6718c75196e030444f81d515d10b3e06981090cca020c03286090c260b3c2e8c89f0773045c01983d1082a11f2167cb07030e034402c8c7f18d6319c925840b018207540de8cbd069631cc1c78ca50d5200340dd41bd81a2103c63c418781a2019402c8417059e32f4019834b22f231cc6358c7518ce31a401f838f0182075403686b90fd61c1c952410981a2028c36d81bd0fb21c0444f8a3d0db606f43ec87010cca01fc0328117018a034c36c889f01a2028c3958a8f02120164338866b0772347c62d8cd300f2061c05592ef0ba234846929115066a289418389cc87731b6c0de87d90e02199403f8065022e031406986d9113e0344051872b151e0164338866b00f61a0c0558405080e0ee469a8d2f222a0cd464b8307138d1a0e06880a30fb224e20c3c1870da906f608480d10cca1c3c44f81bd029a050c07d8c47222a31720dec0d30db604240de870f0db2227c3418a6319c51a0e36d81bd01a60424387889f0c2a182415d80d101461ba40f386bd0d06101420383b90e7e34ba35ed2a1040201ec332807f00ca045c06286d9113e016405586d10daa1fac3ed86c50d721b9c5308a170d7a4c240438c2500d208648d746bd80f6016405586d50fb61c2c36887eb0d8a080406880a303aa464c2e086bd10be06fc1db800502f60a3c0458c490432307250bc059189e243465746e98dd2347a084c6db01a6034405181090fb21c0444f86d9147a2a3c50b4a3f860e05aa50bc7010cca01fc0328117018a227c58180d10146016450b807b015624e636a87db0dce129449c8c60942f01646698c5b00f24722395cce5198e167467841098db6034c06881bd1616227c08480fb0e561d82084c0d30db606f4585866500fe019408b80c500621854304889f05761b645818613147e2d9427784790922140c50b8c991a5e32ec03d810896cb1b6c06981bd26062c2a51fc1ff147d2c2e58180d10cca31fc63b8c671616050c07d92b318c52c2e03d80d118d603040844ae996c63162559c14d16c529c6251910894c732e45b28c5a8ec3034403286650c12184c0a6814301f6311c277850508f11b6605f80c1243e2f9a2cdd30b0b36331a1e6c41318f1034e06880a300ca199436d80d318e230dc03f811700660f342ce8d0507a2103c68343cd820e034e36d806501a60f343ec84a90db10f361e680d300ca12a438746e98cca01fc0328117018a227c06880a300b201ec203859d195a313414780f50dd21f1c36b80ab017e02e4642811b184d1c3e0688c74879b1b6c06980d100ca0164332870f01060f341e883d300660cec1a5917918e631fc925803f071e102c1c38be10ec11c3e06980650db606f4254870e942f268c4ec82eb13651c3e58180d100b231fc6338c770e0215741a087af070e31943b4817b03a21e8438781ba89531994254470181a22c2a069c6db01a21cac07d80d30fb22a3c05986db0fb21b6444f8665015e019408b8031018a100430a8609038a0a2415a8701142e0f0c62e8cd500f249ba380c0d1014611ec137830511d2298c2ce870094c7318463e8c9691d3313463e8c848db30344051806518f231fc50b929881a7034439580af0146019433286d901a631d408b803103fe33442ce8d19142e346a395c0af01a2028c032866508222ba420a8c791a42045c2ce803103fe335236cc60901a20194309872b142e1b62395c0d101f61b6c0de80af0146019433286150c12298c44f8117057600c406281ff147e02fc05c872b11d21674648811b18651cae30486110aea33643ba872a94c7100405780d1014631fc6338c77253201ec3d78aef03fe319460f81790172315a51fc40101a2028c02c8a3f00f202ac36a87db0dce29842ce8cb9121a316a530c05918c224346624a3f880202bc02c810f195a313403d828f0156485c9434a3d829a318462d89398b3a3132486c28f01e923a664b811b18711dd666e855d19591cae66e8cad189a1a1c1478b2a8db7176c50880d10c12184c20c86d998f21a0644f847c895301fc08b8025016d0f0e06880bf0172324c61a811b18f10d1e3bb86b8820f0344032866518e2333403f8106821f0344032866518ee334c083d221022d03ee0a6815118be227c63d40d180ca03ec06880bf0182041c0878be7190e339c03e8a610517104c8e78ca8821f041c06880bf1911041e083806501f6034406080b9068e0a2c3328a17021e30dc682859d14c601dc07d80d1013a041c1a3810f186e019468180c101720a2c50b8d0507861dd43ed876506820164033837e821f043c083c0fb01a203041a380bf020e2f9c6508cc700fa47dc5f78ce2820f03ec06880b9068e02fc3328c8d193e041c34087d909523362340c0d10172243405f8c9f068e323407d83470c2218242ba8ccf14e10a2e3328ce71a0e34bc64d82cd030a) (ReplayFast.packedGroup 6 0x106491783c3010207fc0c5800917fa445c8fe928117da1c8207bd139001203dc60541878af6452a07bc0d301a20bcc03283c3059a199488a80d3160e052403b800917fa061c88b8c1500ba05fc20280f70fda1b4c3848747015607c41748b35051209748cb41f180c20b340a480770cca0c1439282890206031408886f50f8e1c640f8825714650f360048665222e1d2c5f842f38cd619c4069833501a2104c33282f309de1d2403282cd079a140c004866517f2304c1838b37166a0edc59983ef0842301c598838b18110f3606983c3801230021ddc6d701550bce335867101a60cd4171c0090cca2ffc6008bf9222e0b343b942cf876e2a22069c00901a62fda145c0090ce219bc60c9117182a06141798bfe83d7199457f8afd076e2be2069c2910c12034c05a85db0c2215d430a81eb1972349c92882e3016a176c69386710cde05540b18d250d0e30ec16682f319a507ae06980b50bb61824338866f0c2a0a2c15d82cf02b207ac179caef026d0bbe0048c1885c70aec62d828f25c22ca20f5c00917fe0b340f542cfa6020a2e06980b50bb6058c14540d381a60a460048c0481a7034c04081ff004e0a4406882cb882202da148c0fb051718243088575001219945fe8c191812445c3f08c14840f2b8c04541eb80122ff45fa8c81183106f634282cb14e1061e30a8609057600243328bfd17ea301488b8c2881a701940698109021f2c241774109801218443048bfd180a302c60c82cd0b3a15d41798c0881f7284406840f78e2a1bc425380090cca196c5fe8c0517be05fc1668d2303ed034e5088c790bb628440328d071a422cec1668665094e26da068c0091821028e66c8cdd0c22182466885750eea0a42032cbff0013019406980fb01460bfc181830505120ab400480d123b6226c08784150951034600480a3030e034a004c0d301460194181829f05fe1f64338866b01a203dc19c811b23c2002404f8bd10d39002605180d301ee002403280d100fe018c18180b708320ab407d8c4f029e33aa07bc0d101a6028c0328303055a0a2417f83050fb2476c25481eb021e10648ba40d181a6028c0328303055a1f642cd40a381a6019433281090106028c44f811700660f4420a82ff0606494c1828289021d028e084808301ee03ec04c80a501a60344032866518ce31ac0518c6905fe0c0c0ff8305051200d42cb83d0814703dc0688c6b18ce075408480d30146184430483b522ea15d49258a2b142a47848d48c7882130194332810900fe045c01881ff0cca042403f8065022e0074018889f01ee034c06880a3037a45d439581eb0236478404f81a90d3907ae07d80d1014630f42ce8ac0837b034c032889f05fe0c0c929830505124964087c66500fe019408b80c5113e03ec0878c7d029e3252087cc47028a317a084c0f701f6026405280d301a2019402c8c6718d607540848081235607fc10082ff060605e48f7410981a21c04083c3cd0bb503ee06980fb0212041c0878187876a0022087c0d301f60424083806506060ab414482ff060a1f64041866523b6043c08b81bd0952031420b88e9048a45d2087c06501f6034c08482cf020d04260698065017e042462986d8820f03ec04180650cca03dc087811700660f4420084170776041a087c0fb01ee034c06880590c2218246338c7518d6075411d818722ea15d4205855d05c621ec94940fb81a6034405180650cca03ec3ec82ff06060c1414482ad021e0f0c3a8810900fe045c36c80c523b62844474859d22e9043e06980fb00ca0c0c156829f05fe1f64338866b021e166c03f81eb00120ce41458ce70472081a0f5c6650b3601fc0328117018a034c0d5830305120bfc18280d1014619c433791db11d204ec12281ef03d645d44db89791422025492b89b48b374a54380410f81f6019403180590cca166c03f8117018a02dc20085c5015601e403d810e8b8b034c03283030512016436a87db0dce03d4069806506060a7c06892bc837b199403f8065022e031401880d306060ab414482ff060a1f64031805923b612a4474840100f2475405581bd188d166e06980fb00ca0b3e181829f01a231ba07dc0d30c2a182407d8109113e1b642f9929f062a0ada084c0c1017e034c06892db18c503ee06980650cca185430480fb05fe0c0c1828289021201fc44f811724a60adc01880c5062a07fc5a188e88213034c03282ff01a2319c11d92a918d503ee07d80d301a2028c08485c522e9042689580fb81f6041e332807f00ca045c0628031113e034c02c82ff0606494c0ff8305051223a403c80ab0da21b543f587db0df21b9c0b580f5188d03ee07b80d305be03446358c7718ce03ec2008407195503ee0ea80d118ee01ec069806500b202ac94986d518d21f6c385924d060503de06980d100ca185430482ff06060c5495d82b681a7034403280590cca034c07d8c71258201fc44f81170db200c401980c5021234141e88401082e103c20a810703fe059c6858079029e03dc055410981a203ec9608c710cca01fc0328117018a009401880d30db2028c03d810919661f64666859b0b3a30dc16783b9029e496468543b980b206f405542cf8806340a0dec0590daa1f6c37386a101e9042606880fb258204240a781411916342a084c0d301f6338406892c118e2199403f8065022e035c62186d924aa)) (q (ReplayFast.packedGroup 6 0x1c8e03a8722840f01d4103477580ba217a2e9c2490ba51dce05d923e8ee301ec61546a980be1aa23b7c141240906f612181bc8d1b01e434644e1881a13821a4c24706911db602f928e8ecb101491247618cba43fa3afc577227503ee0a080fa894b0504252475d82824a723acc07518951d5e33192828ea3002488b474f80a206a23a6c65d23011d2e32e915e80db0164036406980b201a2037c05900dd01ae02c806a80e3016403845a98cbe16a22d2c65f0b49169e32f85a68b47197c2d145a18cbe1682257c661095d12ae33084aa821701dc08541b980ba06e2045c075011507ce03c81f2821b01dc086438380be0e0a1c0c05f0701021e03a8086877f01ec1df437f80be0dfa1c3c05f070d0e1602f8384838301740e041bb80ba06ea0dfc05d037d03e602d80f881eb016c07a43bd80f60ef2044c0750111023603a808c850b188c14242838c460a0a143c623050d113e310844e88a31884228444d8c421132140c6230501190e30f86428d13197434442d18cc60b42258c661096112b633084ac85af198c16b42d58cc60b52169c66305a5191e30f864688971884225468b8cba1a2a3a4c7e30f691cde3f187368dab1fcc36a47478fe61dea34fc7db0d3d1d0e3ed87b88e7f1f6c3c6473b8fd6268234bc7eb0d2d1cc63f587708e571d643ab47258eb21d0a390c7590e611c7e3d687aa8e371eb43cb47198f5a1e1a38ac7ad0efd1c3e3d6876e8e171f3c3e047078f9e1eda382c7cf0ef91c0e3e7876c8d471ffc35147018ffe1eea37fc7ff0f611bd63a787a28de31d3c3af46ef8f421c12374c7c70f3d1b9e3e3878e8dc71f1c37f469b8fda1a6a36dc7ed0eb91b663f687028cd31fec33446d78ff219a236ac7f10cd11b4e3fb86688da31fd433446078fae181a363c7d50c0d1a8e3e88606802f1a8c00b469f8d3e005a34dc69b002d1a5e34b80168d7b017449d46a18196016c8df4337827e0cda34ec62325451a1631a91708793020c1e4409780fa025a0e2c06303890f2e04183ca879f020c1e741c980c607220e3c063038d072e03181ca83f302040fc41fd810207f225dc665097512f633284bc897f199425f44b98cca12e2081c06102051a0e1d8810683ff02040ff465b801230522f9c009182517460048c088b97002460345c780122ff22e2c00917f5167e0048bf48b3700245f9459980122fc22cbc009182d12a60aa83cd80c2470219bc0770192042a197c3ef08490ba639782e38f9e1c7a167c0c124a90a5e1f98510851716e433f413380c205540814131826619f4098425d892a449a12bc23d01860c1c13241fb83e61c6c3d086cd010d06f603c8149059a06f408541f78292017412b411180ee04440dec1bd03ed07ae277843b097d06f639d86f4822f1e843a6410f866e19dc197410782122f8c05140d38fd61bba055c02500620712051c10901a6028c00481071816301403d81190236227c004866518022fd49428bf117e608f402d814d0082043c04386c70fda1b4c0558c11080a445460a410f8012080410292a117fd041e0048c050012302c06981070fb219ac33883350146227c0048c0124be2fd45fc814d060e043c5f980c70012227c5fa805b2595043e0048bff18022f7c33886650cb619b408f80d717e208cc8bc8205255e2a440af8a95150e16642cf81bd1829041e051889f0c2a182415d866b0ce2034c19a82be81f7031c07a40d38522034c3ec8063014600246058bff01f630640688107182a1a1c2ce8a0a820f01fc0af82ca81a7028c03f866501a6054c08b803103fe028c069889f0c2a182415d8009180a046c0828297113e041c084c0091805041e19382e9001219bc3368bfd18162fd45ff828f076e16740838c1914220fea069c2910146227c30a86090576034a083c1091609034e0828297113e01fc004866517fa302c5fc8bf500ba091c03d8143051e03ec60c84070b3a2ffc95087af15de07fc1008bfb17e200c405d8043040e45e41db815f16461a1c60a40a381a6028c3ec8107021d034e069829081ef018c0aa82a50205034e12e82cd03f607ac05187d9001219c4332866d1802034c07b828b14662cd412a8a8b180608bc0c482ce8517002492c911681ef028c338866b05160cc2069c0090cca306407b80d285171f64145807d0012300403186710cca19b4167818917f608bc1018a8b02e2448c88b42cf80c6182430981c5054a49fa145c0091802302c338866f0cca19b41198bf1079a081488a8a8d15160fec167425d81461f6403241fb83d609bc0f8c009064e300a0f5c009180a002460580a303d619ac33883350fb2002460082e324b207c20f5c29107a2028c0f587d9001230645ff859d059a2fa43f687631812101c1a088ef16d217241c341eba4b2002460280fb0515028e051818580122fda051c0a3052104260f582e51631028e12e80a30cca03de88a80d081a700245ff9117030a3052051c0d301ee00240518bfd05de0f0c0fd8009222e3054343866514ce2b5c94040a381ee0424051425d8012097460543d18012302a12ec0d301ee0f0c12e82f380122fe212ecb0700122ff4177814900ee030c02e840701561b543ed8765001248a46044257819624320fdc0810ce219b48ef81fa83e3002460c8bff17f2167416685ca81ef44e406980f7010207fc0138b07029201dc89580b70826) (q (ReplayFast.packedGroup 6 0x198c3f386d721ee321a1b4c369085132ce03e80810b7608ca24bc49708c132be447886a995b09cc141484385b601f403f8842995718e423c48f58b6223d245ec1a104e622f41404bf989922fe2654c61f05d61d82650c62b0c52235a490c72d0d3923ae3ef91670d3922f639087e9111d08a611482c4916718ac455c61f115522c605680830606028a455d2cd111f16143214843899a05d409b48378b622482114cc79010601f400d8081005a1a440e282db12760c9c18b81750146209c41b88ab10ca08a40d4888f108622f40f688eb0cfe134c26388b111660edc73f820d208523ae05780810b72109c12c9044908702044754229862e0c9c16d80810b7608a241bc08305b624ec18b80a3064e1a4403e807f106e134464f867f0272039c2d582730c460a0c390914f1086198433448eb994223ac1668fc91b6a07547f048eb9fae3c7c1478fc2908716ac31188eb0cc61b4241bc07d0056006c040807f01e204e433c84d3098e08cc4218273106e0a0440c81a1103d20de31187210cc220dc40f85b70cd132961db84aa889b10bc2264ca38c6a11e264fc08300fe130c64f493b80fa00ac00d807f127604c2650c07d010201fc7338f73040a3dd264fc435097d3276137822c9937188c4614c938d22324a64cc6d30d62179264bc5b103da0b5c2d18c958e161d023e6c7cd0da5324e46e82eb12b132461378232991f14bc30e4c8d9612168a645c6d30d6217a2644c6630da9319e3318c6698e31c8463846b58d6a1fa2643c5b111b1321621483fa9903135c2564c7f810601fc63dc43b097d31e601580ad020531de31a865698eb1ac43694bfd97fa112a639c6610da931c63f4864298df06440e34c6ba36e03d2634c04f012d319e2d881ed0fde49ac1684197832e066430e4c658312071a631c2dd012d1a5e02e817b0d2d3186193826698bf101c1a0855d070d317603d84050e75316e05e80c31a753166316868a98af055c05b47fd8ffa1f7262ac06108e9314e30f92cd21ed313e12d9110989b2be42d14c4b8bce312635887e494cf299c1bf4a8b95160e12105c2050415311e11c823b1ced30c60648c30988b0144078420b810e4b9c1054c43828e032c0854c418e3e1b5a61ec0b90072142443d84228fab011c3ea4c3b872e112424446df872e112436f806a9873031c0658e348dbf1b7c0754c3781c245da61ac69b0d7530ce02d91c89863051c3da86f3021530be02a803682fb05f4104820a985b14d431d861c9857102c2aa83809853050490e80f8984f1c6c40287950e16170c2d085f70d113096245849106f11d568a78754984307b42e19050845308bc119812b023608a40c28065059a0a4260fc2eb21ee43f48ac4c1d89a6025409d4c198ff6149260bc4c908c130562e1868a9827164c12e4c1188c2185c2a44c0b886a1182604c6210da5301e2dd867e980b2f441ed4c038da61ac42f64c01809e0fa41a5837897ff09cc390828097fb1c6436b4bfb898610d42314bf988664ac25efc5ad17bd2fde21a846497eb0b9416a4bf386e211925f8c63d08f92fbe31e82b497db0db42334beb8d26146a5f4c6d30e16169a5f3c6170a96152402a834d06f12f96219846297c30dc42a74bdf8b861692199c17506652f46380877897970db48a14b658a6600da5a1c4d7095d2cee38c87e722a92cd62d983d8945f14cc5174b31886a12e2594c43b09752c8e245851e82e705cc05b4b0b84b60842584c70b0da52c1e33485f522a92c163f7827524d60b5a581d2cd0c812bfe13a82d695fb062c0fe4af9a58a1efa574d2cd22a92b8e21784b0801b01743b49233234e48dc00681ba958301ec203873a952300740d446c78ac21c1c3634a8f87022a2e1a3806c9513016c3b2913301e92a1e266813a94e300fc1c7838114cf0d1c0354a6394c241bc1cb906494c30e3c1c99068947b037409944eb89d610ec25c45238b7a0ff228ec5230cea14723f8c0870fe205b2519c15b020528be29880369457053414780f4944b10ec26084e309711df61d3877c942f439420490d0942b134433f49b78f8e25e20fbc28f03ee46ec0dc49b58a2a10aa4d0c2cd12c125e6095826f064b0cb4192867e927703c42688136927310cc23047c7844e1f1a486c17b25c646d40dc48ef864219fa474c06b119f1cf4044489b82c6040a43dc3d30111217e113867e8fff0b340a4810a8ff7059416547f982ca448a39cc48d08661ce23fbc33d06fd1fd60b0806123091fce0b680890fe3493c37d42af851206fa154c2af055218723f6d27d02d91fae01c80688fc709d416847e1a4ea44c400b4229845608a433f431986320b223ddc7bb0d710b0614482c08fb71cec8eb47d78a0610a23eac44901d51f4601381a88f9f080404b41fb818208e403c8205007207ea3bfd1b50d791c5e3bf87168f8f0fcc04b43cd82c20f32118c147019649d2116c2310cf608b23e0d1bb0d411eee35684a48f730fbc04b47b78d921ed690d92748f630a243d547878f0e1b223d6c6690e560c2a1a7c34f069a18723d5c069236e1a82326c64d05811e8e35b86888f431b5c3cfc71f09e91e5e11d81cf0e4702f4021820d0e451e3e0bd820d03451e3638a86d68f0f49ec034477fa5161af23bec6510b290a5e214829708490ae631e82ba837b03240de42b18562183c15c477ba4620e021dcc0630771) (ReplayFast.packedGroup 6 0x41448218487090225244958d03117e2554312863d11b632b46748728a0870e24821505187121e7c821904b890e120449590458c72340a821c0b32095403e2b983890166403c821839b07324114825c42921ad41163cf80b316f210a485e5043871202cc21490daa01f0e24059838f072a403c21490cca01f0e4c1ca857307121e7c0598b79085243b27e1cf73129115ce1c480b31f8615cc1ca8ff588523bfa2b9c38901663fd22b7c5730c1615ba7e1c38901663f0c7fac4291dd93f5e2678be49f870e241c78393199a3f0c7734fc9816205da7e1c0631da615dc3cf85451d9207444408f73a28e191a79bcf3707360e4c84b4f37a1260e548544f1f9e3e0e641c790969e3f42241ca908e9cff424473bc38f2115399e1c48ccc99b7336466d4db58a8219fa5f9c433099e2fca69ac6270d1134ce0e88814844b08941334d2f851e091c6144d2b8b7a02541ff4d278d560e1a692c31702ed348e172916a9a430d041de4d1f828e472a68ec0b1004a45da68dc0b11a330c3c180480f80ae0a3c123880f1851345e3ef916705012a3e00a8005151d345667a84951061344e24a8cf49a231ae43bb837e916b18dc15e88b49a1f18d432a4d0d84be0c32538c33d14e1342e0318dcd1f96076c8064d0980c637447e681db201d341e12f88cc9a0b073c0e88dee99f702cc058806119f5340e030843308f133f62ae81cf10f133ee23c843b09dd33de13790768f3f1e7c67acc55016602c403084ef0c6a10ec23c4cf18d2231da677c025003203c2671c0b1100b0b6c0bb479f8f3e11fc42288590f4b18b43d2479f8f3e1634425479f900a338c3cf8ceb8c6a22d23cfc825108a216423f882f05ce1e7c3a54ce38162018c03082b10c6e22d417f4805908a216423f864b100a209415e882f19c63344425862d0f3e4562402c80510b11e9627a87a519d343ec673c5c90d11201631788050f3e1a22402c0630b7e15cc2e4884a8f3f1e7c402480786121cac4034ce5839e37c2671c2e51051307616e8c1c99c3453c3d44cdf90421a744144cdd898e19fa66dc0631b92402c0ed8fc699b307540e88fde99af00541c34cd583aa2052669c5bb0aa1334603188d2999f37e40e88ff4999b02cc2144cc984761dd2354c6a90375331e263813a998b0cf41c5837e998709240dd4cbf81e232de2688460995f02d40bb46f7a2de0712105c2cd040a1bdc08580030022082a37bc6f7240248f4365868d000a021a105c2390415328621e83530c39326e12081c081eb053407a4c9385ba04dc54380d722ed05ce0b98942990f1c2c3ca4c6d80c633ba633c43318a318f430e49598d2644d24a1c4cd0a4124b621d847c917316b426b88b90c0217e42d091a50d11248e2eb91749173135c2d68c27117124863138640922b14bc4a148d98c7a11ca45cc4d709551e363c683d69153170429485a090d30b742de809504650da61b1836f006d078e4168229015e02b40f1886910fa0c0c2ef888b05d6172484341e386d2078c45448b1866209342f348a98222235c491882d0cc60b6403e80810b76236411988a90b5a093431187cc83c70444416866305b201f404081e30b76251c11a88b90b5a0674363c6231241078e4168277045204441b481e3005a071433182d9116202bc03e802b010218c40d985bb0bb224b411a827f116a15142c9853b0c3a10b448a85c10a52330c3634915922a252e6e48937a02e0e3c80c492d8c6a078e1b4882d02220b6411480af00fa02042dd85d9046608d4126819d03c52196804901b0b3a40920f1c02d038a078c4a588dd110a25440d985c12049078e65086430fbe1f948b387110d3a22a445c81e310c9248e2e088d886d308a42bb8369124622d4496892f929615f4442492386d2248c496c5850af221f2491c369124618d444249238aee161c2be894b122623d6348825c86d320b411480af015a0da43198303124623744ac82eb11ea2542491c0af0b0a21a444582eb10fe23d62ed85c3210d234e297857086d320b4331811105b201f404083690c3e16142dd887f046a21942d6819d12410da61148577116a20b4331811105b201f404088dd04ee16ec4a88235118616b40ce862306d1232e31988b58d221952449c5bb04690da6368914f050104461b488d311ee08a4465862b18f222d416f8caf0c56187c44988f5010201fc3ef87dd0e661b5433085ff0cbe33246288c6d052a09040bf81470196044245ac3690452232c4498c79005a21ac12c81c504d6209e79b900b051e41621b4c82704ee0da411488b10106020446988a3125a327c49b892f124622d44a8492f92a2228c64d84cf18ce324c16d828a925b0da446988a3104e24b44a8892f12b1250e2c78548925f188413b891985d6319a469c2db0d2208a4056830304d60cc240fc02d03890fee2498c7686d308a440f836907f520f687d868a87f7210c46983fb1086020c040883d09a6131c48c892f127e22d60f683b72095181e3038719089520f616d883780fa00ac00d807f01e204e21fdc27710860b6c03e807f09a204e407388b525721ca4935893f03da0b44175894286d3207c41e84f10c3e198c03e807f05b6134409c80e706d219a439092b910450da626880af010601f42d585b7106e0ff41b483fa907b32dc41e848302d2321c65dc71f09f932e626983fa996f0b6c49d4c878c3e)))) (q (q (ReplayFast.packedGroup 6 0xe6c559868f110e1b34440481180c23d842838f5c88bf437c2858fb080873664235834300863864712875f18aa240c1c4806300c20e2c6e88d891c5238442a28dbd08be1a4c347850b04de369c6f681cf110e220406180570c4e19143ee90fb0d1245642058307102234ba366c7fd0c89117e1fd8525024e36d21fdc0290032117c132c4cb06f1010e2358d9918aa018c28380431bf237246fe839107f6216442a86270c8a12143ee883921f64114344855d1095010e1c480b3084a11ac1a18d9918aa02841328042809308ec0bd820d040e022c1be86c9251606ea021c6cd07a61424283850112060e240308057004e010c70d8d8b1b5236fc70981410092229433f8dd50b7a0fcc711826b03fa35442018def195a02ec44b8206914b36fc0318dd3182e37bc0e782db112321b412d82dd10b9010e36685090a0e140448180431b72224488c88a51bd2305e190826e914b018c6e681cf102922466dc80631b9a009c2de83f304d607f46a58de9112e073c42e40438716368c021828a901b073c664404380c2360c0a08db7004e0b7409682db04da07f46a48de70176225c02187f08d9b240c01385b90e9e0b7488c43498866305a132c46b0686366462a890307da4464132802705ba1d3a132c0a1068611ac6cc8c5507a60f7c1f783ed06920994406826f0d9920361a4824d01420d0c2358d9918aa0f4c1ef83ef07da09944818891223109962848903101a2294132490380c245ca452c501004e25643a7480d8d96446419086cd9be237a41c88dee86930fb41f783df07a611ac1a18d9918aa1424050806300c2151445282650d9644641878321024237946f48dc71b3e35f46f58d431b22100c05d83488d9738841e14265860a093413282d9046d09964818c5b00c2015c01381fd101a311c65682651b7235dc6cd8dbb028234ec20191d084cb018c030804301161b2c36686e30e4e09940e78d9d1af234ee0a0816e995b018c11d82391b89311e62d806300c2015c6a58d3b1a7a353469f8d39188e05040e784032325240e013820103fa225c69e82031a81238e6388cac914b0fb42358d9918aa0f7c760911904de15141f78890913b16b43964897840a08346d748918166009c16e81fd0bb622444718d431b6208246ec489181620bfc448889d114a225c17285c31c15238e12d88e31216240c0f685c31bc13b0605882ff01453af6014801907d6117c1bc4ebb8cfe3ad61f684249c4f081410343c187820192710c0b3005232f40834dd581660f8c2124d99868635742354d6d805200642dc83789ad7432c28a8fac9ac311746774d5d891633ba6aad0b117c641aa674c5b9084933961c48594981b07447fb45738ae63ffa4a4c4cf1271236e2fd828290f30a3c859471180c640c227dd0d70736436a235c0a110890d0e1a18eed0686359477883891cce140c77783971dca1424014801917f2138c2354343871202cc1a18395072613ec7818eff0fae3c1227dc34301420e2427d8ccd071e3b9c38888778a8a3b22388c0631da615ce0e8887689f70e241a1838f0726018c03080570052006427d8f011dfa3b5475a8eeb0a2a30942a28ec307be3b2c05f92e31012289477b803d02f61aec68e83411d7a032c34d44fb97f2018c03084e309f63acc7698ee71df615142828ec91a3a3b0475d80bf01961eec97144fb8052006428185091dd211ae1bc83ef1a3a04c21a1cd6d01420d0a1a2c4291ad10d0e6af834307220e2c6b48d6f1ac60a4c422838900ae00a400c84e317f213ec889854506f2355c6b38d5907a60fbc68e807b080634dc6068d54868735ac23585031ad10a4e0318d5b048e08ec0c1cd6117c635720c0c18303021a8a146c55d049248dc919838700260d141a1926f05260a3432086a30fb913ee2848d68814313c42b980a108d7399c6b441e58ece48cc8989237001649d2050c4f10ae60e2405980a108523862050c5730f3e0284235847f090e0e44240904b1256252468188bf0c7a236c440828703661cbc38881e488d715cc1c4879f19ca21e427d855d08d521e62df80630aee15542b789490b1221e2672c389016610a42ed8e2a99c30e3470847a9a0a219fa27dc0b300c610a46e8446b8b7e1e7c2b980a1071202cc03184fb0852389c6de8e250b2a11ac29d857489f716fc3cf80630ade3f0a27cc85522aa45b43238625109615dc66840a18f3e028427d847f090e12044958d03117e18f446d84f919c232b227dc4fb0f524b1440a90f910a902862b98389016610a40504c0f8a5e152a606c0430ee51c3e30b860b08f11c266728dd48abf191c1cf870f0fcd02863cf80b300c637440508e25090e412c4a4855b8aba177471540a19c4e06741c4879f08fe2de4708833d00920e347148809014237b406680cf8b2a14bc2a740cd8b7609aa050c0611b1205040318dd102f6303460781cf0186028411d805715a2332434d855f0ab6033406786a30fba190442a40a180c6374411d80611b1202cc058805701420df420181bb1c421c2434d80cb1b32255625a84ee8ae70e243cf80630ae625545bc8ce9201e0e3c6668d332055414616d82c8a01f02cc03184291a6640c2674c95508fe13d43d3916719bd2556807857712aa0e4c7b98ce8a087091c5b14ce992aa0e4c1c7900f07121e7c0598063085240e486485451ffe074444049558f3e) (ReplayFast.packedGroup 6 0x359c69b8d570eca02ec91992370492176c6b84183808622943d88891068a13c420488771ad20a4c1f785151a6e355c05d81830a8a356243bc7b11122010c45283450092053c265840900c6346c43b8d4307de0fa47698edb1a663bd26a1c06300ae392c71d8e3f07be392403d846a90ef0f4c2658049029e194468d887707be02e403a814f08120e242ca85450aa6350c031805708d63b140ed88149a87018c02b8ecd1db23b1c3b2834725c521de43b8eda9a37166c26fc0cd1a5d0126265859b07a60e240308eb31a7a0fbc28a85131c663aa433f81450092305c757404980c2354c05c8039072a3adc0318ead00ae075402485451d550d162cd8043114a102444883890f62018c0308345072a137c6668eb31da6053c68d8e4b07ea0fa41fb8ef51a5e3b6c699c07b00ae11aa68dc59b071233341e988771db6033468d8d2f84de23be19488ee9a37116c8924877817200e40318ed300ae0754024887689bf02cc7fa434581660d12149c07500f634dc1f48d668307018c6ad817b052601846a9814f00ae48dc17b928b0dea137c68d87750382073c14781829a3702cc2a985c90bba35c2452c8a51dda35843d84c5b80c2185c305847c914b22443d880430712399c6b0850d0ba234f4289867f0a2a00a400c8ebf114a0de4623c49920a122966b280611d6202fc0a784f107a60fbc72380390fe5224644888a519dd2246448838900520064452837907be010c0598edf0852289468e883f094e3ae2452c89107121ec422e88a494c3145466648a581662fe421448918f623584770485d8fd637e41cb90888fd70e4c1c58df68d671acc22547b180861e1e26a8c548a0f190c8b4828288d703040ea823b0e7630cc35c800300d10a36146874c88bf02cc0148cbd239e028a1fdc6930cfe0c8c28f4343a1220e4c8504321814244ea093c127217e0e6c8614127872e0e6487040a187260e54876404387120d0c2358d990086117c190838f0726049c05083fb214211ec29243fb87120e3c1c9812708be00241fd8d3d0cfe0b7416d826c87f702cc846826f18b61092093c3fb219e140486440a180860c841a1846b1b32117c28380a1024e1492050c34308d6366402183210a0e0e4c1c7806300c2049c0508fab211a3d5c8168a61017e05043ae81d504762d8c1448d1b215d02861a1846b1b32010c19083930a0e049c1ca806300c2028479b8fbf207e3dbc83c80bf02821d740ea823b16c60a2468d90ba81430d0c2358d9900860c841c9850700c601840508f3d1e6615140ea8f2705ba04b4731820d10b902861a18d9900860c841c981270142018c3c390111f2e151405f81411fd61fb497147878686366402183210726049c050806301821e1c7c6854502823f3c01e81db00d21afc371816f060a0c1c81380b100c6048417d87b11ef11e1e02183210726366445283d307be22441f782010fd61e1c03d8ea09123010c0ea889105b6311a452c3891a7522460ea885c8fd708ec0ea839307a60f7c3c38e6d1d421514201876f1ce51e1e0ea80c100721e1a283c45f0a0e0e4c1c78009071202cc031806100ae009c33f8d3d219e3d5c8168a610a123754060823b1f561094863814107a616f41f9840303fa3a5445290528a0f0e4c1ca838f001243b46da90c886433664021832109f61c4486b8397217a15146998ffa86430d0c2358d990086141c22f8009071202c403180610a0214243f590931ebe40cc7d880bf02822244870839903b242fc69e867f064241bc11d875d16c60a2468c90b48643009c1908d2f1ffa00f4031903303b201a435d86d904da05ec10081a29a7f09049204d2f843e1d3a448c0431b321fac23583430a0e14247d880bf00c640cc849850108be00240508027112242fc01f8d3f25c601a47fe81d50e9e298c2dd8d2e9a7f01847af85091f62050405f8063206602c435f86e302de0c14137906f0eba0c1c144830121691fae1a1804307120e5c3f5908919de0dc469dc0b308491fae021839b072e11ac1a18d990a0e1424280845f00120e243f58fb3218634ec69e867f00c23d8c0319037104a346c14790b69a7b02cc75a4d3b80c23d8c0319037001202cc144875d20e610941f68d2f982e19fa656c1d112191fae021839708d60d0c6cc85070a12140422f800901420e24059842511223e9c3f58a6304de316e190911f04d51fae0308f51028202fc031902901661094004875d03aa0a2414790ad18b60c14187816f0cfe1bf41f9927b0fd63a4a62dc0b105f5229601c8e2691230e24059842507a611ac1a18d990086141c284850108be00242a283ed07de19fc45282db12062242623c25b10d92ace48180c100c63f2c73d803d041a1e1e3c38758920709340ea8d0a914b002433f82db00c609bc8068f931d0e3f9405f8039119e4b8a408d24f0111141e22f8009071202cc86f83972182436475e851f024e3aea22fc69308be1464408850704de41c2408c26f20d91466349839319ee141c137907488bf0e24059806300c2015c060845f071e0e541c9881103aa225c86790eb1eda43bc2a28519084a40047de83d307de00f40a080491d49225e34980b100c2142c2838fb91ece1d74144828f060242e2408d03d0a0e40e222fc0631022117c81a85070e21204684a85072121117e11d81d5102203043478693112e117c160875c912f)) (q (ReplayFast.packedGroup 6 0x89c2e88d2f07e23eba1acc0611e2a031c0318f8900760e2402b8029003239a403a80b914c61b24043808904020f4c3e88f8125c605ec35d869b23620d640758fa7088a0de2531c0611e2a031c0318f89243628ac5f18fa490f304741f9806319aa3e221f9c3f310f20474021806300c240c47ae906d10f7031c43d4903888a03aa43cc3f3023a010c0318061212240c47ae80c704de0c1418a887918f91eee06387ba90f71eec167450188b60de222ac2cf047646421f9c0b100c211540a081431e863d341f9830f05fd0fce22a814100c205147b080430ba2039c1c48e67223214041f9813a88ab0e24059845508511a7e90d80c701f606bc34f473d8e7a0b3a2adc9031a1607447f24455823a010c05f803b01ce006422a86fd24f601a42ad887b18c600640138c1d04d606a4623487ba4f6018c030887b1e5e1ed606387b490f71744073838901660b3c2908425183a0fbc1358a628a431434290455b8086039c543811d008602fc01d86fd24f61bec9278389016621ec2ad4c479206342c9718fe48fa300643e84a1791de099a2adc67d0cf617440318e8d1cf60b3c6978e8688ab13c408e8225817e05b208ec5d100860e240308df91b0a031c08e8e1b08aa36940a0927524361bf42ad8e190a1a285c05d80c31a9637a429083f311de089250bc4f100c23614495c14102d9156e1c4855a924f01e40bf869a8f6302ec0444455871211542adcccd1c31115608e855b1c3504761c48927088a00a400c84491c1a0de41e98d6d090a12040308d85018e039c269892b1a96010422a811d1b2a04e40a382dd24ea1b949278089017a1ec222acd4b01ce369409d80bb08a9047623f85d1023a19fc3c38e1d0a1633d44a0492b871200a400c837907de3862493c47f01ce20e42688be48f6331846f446cf924e121c495426580520064264826488ab01846c28141018e018c6e680b100ae05b437e921b01f628ac1448d191c090f8e1ea8088873b15241a2c61708c9010e1c480b3068a10a402141fb893e133c024c43308c9010e0fd8dfb009207ec0218e190527338471440438086135403081fb1ad21ec41a283890ca2449422a8292868b07ec02487b100860e741f186cf068a36942adc5151c310d161a28da30a2a38421a2c55b0a2a355c1c683451b55156e19e84090166015c6b4880b1b4e053c0928d4f08f637b450b876b070e154c2ad4a1780ea08ec05e82f68d9f0f8c0fd87b11b4214546fd43e3873a07ec02487b100860e241f181091abe37e46fb833d1bf6143421886cf1a8a04b429046cf8d9e02cc05d804510f721ec21244319bf21024059876b070e154c2ae85dd1c050f8e1ce81fb00921ec402184cd086238341f18d648a43144c1f9867e87c717441c48e190a260f8c6a583f3025a19fa1f1ce190a2617440a283890176011467480b300ae009c21283d30b7a0f8c0fe8e171bba10141208207040a09ac6f443f381660fcc2124431808613540b484cd08620e24290489180c618e42b8480b80c23622218c043009207ec3d8880b086219fc2898d5d1ad1202e26a8061260114863398679112214823f6cc490bc91ea61c480610b3e362428685130f5110c6218838d188e358a218c7ed086219f4338867b0032009c32881a912b20b223f6c67b071210c432880ce886335746b7439d83f61ec40318d5d1ab507ee3d8804309aa0e240318431073a0e640fd90191da2202c81b47a9912219fa0fdc39d007e0e6421880090f62010c26a838903f6285c66484f10a1a14542898ce5028a1ea433f80bf0032009c16e87ed0352333a3d4c5130a1a00243d48ef319d319fc623cc4719dd1ea6289850d0ca200243d44ce59d7e3e6c4058fb29993399c50bc39d073210c43d8804309aa0e248488eed1016436a452c28f0eb91fb63f68068901719440308025003203c422a8595043718e423e41fb88620e24013880b03f605fc0bd889120aa086c7fd480b91223bb20fdc431008613541c480b300c200a406688911eba41b40a780c103aa07ec4058553199216e420283cb142d22460598ce890ef083404541fb816600a400c80270b7216ec21283cb0bb207f404b90d121ba41540fd8e988437086c3a741fb8b3a07ea1cec0490862018c814839d03b22052407c52f0a910e7602484310f62422423f90c3073a194438188550fca191a227c23b0ee510c61ca838f008601243d883890166203c2278e7f08521024218444f80860e243d88049071e0e544078409016610c42148ee700920e3c1ca80b30712010c3d88409101e10c421490cd068b135443b83448863053c23f84f10926122c42a88390c8e1f7c3c1844f086210bc93a84dd0dea1bb243bc0610c7211f422a8cee901f11fc0308f411eb6194442a86470fbe459c41092b910510a3602b80bf10122154407828d10b10d163288ce480931ec41c480b300520064452804906f211741a28877072a1d9477f4877871200a400c837908ba02cc6b48765984a108a1a2c019071200a402487b1112219441bc845300861354030829388fa18f416240498f62009400c91830091060e0308145029e35d2024c043114a102444883890f62018c02b859b068a132c024814f03060a4c1ca8eff1dae34f41ef85151df201ec2358edd11de30741364293829e1024059806300ae35a46ad82931ade0f7c1f785150ab2) (q (ReplayFast.packedGroup 6 0xe3c004808b0086039c8678ab3036234f413283fb06410fce63080fa864304741ca804300760e4c03190ef207a3a948738cf700ea0d0416786b90d2e151480040fb8f0e03ec3cf885481f70e240598429000e04741ca838f0726018419090c908ea13547b98063207215142b94007823a010c07380fb0716001c70883f3065f0e2405980b100c200a400c8475065e0de45fd84ee87e7047407d838b000e3844190808b071209941f988550d1e14940318dd1016615146de858d08f617746f68cfd1c550fce07d804301ce12145fc8838800f010c07d811d01ce001c63083890166108c197c06108ea3f5c26a879f0d9e12042428940800f0e2c063838900c211d426a83f509c60fcc6d1814124ea1b94376924f0ed60cbc00343f3836234741f943f5908a1e7c243885487e7039c098400787160e2405980631b96001c425855d0bba3852003c0b30aa60e1c212800706820f4c3d88e0f07ca3522197c06100c60df442590450c7220e423c84850c2e21542c6857081f7010c063811d01ce0e241978da9028203ec1be84031c4a212c93a8e23208a1b945598839249e384c1ad8047106a1ec41f28d5081f7010c19788091b52018c6e9808b023a03ec1478e090282018c6e980c717c637bc11d80c3186503ee404814100c6374c063838900ae03ec37283f3242a02ec0618e251aa237bc0d88e13067a011c4938aef1bbd0fce0318dd30476091c6f78be31c110cbe63e8e24836b186c15d408b811637ec04580631b9204740da87eb1bee37f419e832f0dda399c28184311bfd0cbe08e81b501160e243f58dfd14c2022c02180611afe031c6d0814124e906d61c480b3085206d41e9804301160e240d88d45008201846bf80c7065e36840a087b70f610cbe28a8c60836b010c0738389016600a400c8876836302cc197408b8116019c40a41af8032025c48182010dc21bbc0d14127805200641fa8500811704741ca80630116049c73f901d214a4b8c1f941278086022c08e838f072604241c480b300c6049c846901725c60b3c7f9905b04d609bc1118429035b14344ac4127808600ec045806902120e2409381290a8a336a094cd3d016609bc212842904d60fac4ac4127871204741ca80b30052006479b8127213e0f7c3b24127823a0e54045804300c6408c167905f25c63fe40308f4b018e3cdc01d80690712015c03d84030682049c3728a611f4603ec0a0869f036248da093c0611e96018c81180570d36249c0d781ad209a485410a8141029a099c7d1831b2109022e08e8395008600ec1c480b300c6018402b80270d76493c0938f1f1e6e408c7a590a502521454063842307a60f7c1f7909f1d220d040458927040207f482641278d76049c0da850f008601847a280c7071246c4927803b005200643c783d307d20224747450f808604740308f45018e018c80e86b90076426c03d83410d2e0fce2a28ff6836b049c66481298d721ab435d8043007604741c980e70712018c030805710120fcc0da8f9f1e8e407c55980fb0282031c84e8403068204a21f9c04300c21ae43568f9d1e8a0d0e0a08297818e49d2094c1290d3506d61c480b308521afc371806109e2140c0da8f111e9205140b641b580861ae435680c7036a3e84113c14f24e906d63dd8042825306d439d41278d721ab408e838f0726010c030908d21163d0406381270a2a12947cc4127823a0e3c733908a823b0474093822707122984848411d823a049c1138389068631846664127844e047402180e7071202cc014801908f6049c287812920de0e6c836907310ee174414b8e870172018c80683d307e61aec97185451fc90fce05c803b102104a62878389024e089c021811d007617440608723018e156c1f982970e22075411d82cf0d7646c42a28ffb121a0a2448183f507ee04a433f832b0c99240e01480190f1f240c1bc43f38ba20e24059801907e613ec531842318c614422adc7230182039c1c480b300c6015c2ad84fb0f1e2acc62e839b206e435411d82cf0d721aec9278c3d188e438a62ec0c10166018c02b903321a608ec16786b90d76493c61e8c4721bd2ace014801907be444c5fd83788f1f3a7c1cd8e9a8ab71c8c23d803b0712156c38881d5059e1aec36c85451ff61e3c74c455b81ce02cc01480190ab621de2118bf906f1156e43b85450ab521de1ef83d3018200ec03486b90d76493c2a28ab3047621dc88e8c5c90ef009c0458877040208140fe8fd898bb015c74e8e97188f053c62e4723818200ec2e8838900c601847978f5f03aa0e6c7ae80691ec61aec92782971cba34ec1e9808b041a151479142978166006414b83ef18c50b060bd823b0e4621e418286c925160b040dc4879841a021a287c11d044e0e24530847b00c640c466a906c824f089c08e83890a1e049c5308c468a1f089c08e804301ce0e2466488790a1e4494024c4d10091143e08e8227199221e432888550c3e11fc2bb85d10a1e145c667867f06460d6416e9121103620a432388350cc61f7c2db86d4999f0474113847b102a150c2ad4cc98712298463ece6718c3142462a4c47a17a0e6486d4a63871213ec69e8126843f087c3e84879a1ae0e5c85e43f389f60fbc09343599f92143c28b81290cfd089e08e804307e63e6c43c8f9306b209ac1138a630ba20e240598d2f099a108c7d74a6384d6) (ReplayFast.packedGroup 6 0x5b43f883d30dfa080493d8069142e1f440c081d503b63c720c0c38f00c200a400c8c251e7103ee02485030a2a0184003859f023a010c1c48d8d030603ec21881b707f6060469c41b78812018400c81b118c6048c6c183d307ca35cc19e8d870192129c1de91d90219060603080070092047428a85031b1a060c2048d7500860e2402080bb00c2018c6bc8057035a35f411d8ad1249e21e40438d7704021f4207dc67b0f510336030802700f201d46bd8d39043a07f2024c00710160e2408e8007002e099400380610b3e022c02484df1e750126003806100c63354798401780c2202c1c78f54800f047400380fb002e0e3c02481b7019a3ea42828d6b029e0602066c1b7000e022c08e8017071e0e5407d8049219a1944031902b008600240a0887b0302419c86580cd09fe143a0dbc0070116047400b838f072a03ec02490cd0ca2010c23f80e70712127c27c84330fce119438f81b706f90126003838914c20e240598049085109e626784648093010c00b8809023a0e3c07d800701160e2403184f10a0601240a080bf030240bc43d83f4830313c40218017023a0e541c7800708fe031c0738409044e2fe4376849310721bd442a83f309b9012603180571f5a3e1c0a78409035a11ac7c8401781f6001c045811d00860e2400b80490302127a024c0e7009106be268846483030e243288ccd0525005e00380170926215200bc00708fe03ec2c186470fca1c0c3ef91670fba010c0738bf91072187c40480c7023a018c02b839f067a011c1ad8447106a16e442c8627002e374428181ae802f197487d8181002e44c41138a2b22b106be62d855b0a9d03ee003847f01160d5c14685770ca221542af800701160a34328847f0712018407d8845093e13e422987e70e3e13d416284d517e103ee27880fb017e010c003808b051a19440a080c724ea486c37e816f060a0b2207dc00701160a34328857706ae11fc03181af01f621542a2852f0c7215d440a86470b7e1f9438186b1073e17ac0ea81db1efd03ee0458007051a0e245308545064215dc1ab881508f603ec13c8d0886430e24045828d000e151453086510aee0d5c23f8063073e37446de87030fca11ec3238ded039e2202186c45b1b6906be1c4808b0642001c0d78a61051a19442bb847f0086039c0138855109618a432087df0fce1fa48b3871f0e560df41328bf90a2e35b433f832306b220bc16e881b03fa337c1868203041a3a020d7c00701160a34328857706ae11fc08e804301ce0e24014801910aa212c31486410fbe1f943f387830e061c7c1cf837d04ca2fe461281af10720f7c512883f085b10bc225437d88fe13f4422432188be0bca146c0070642123c04580070642192c146835708fe018441c8493108a1e7c26a847d085a112c3c187a709f90c86404828d07120d5c003847f0086031c08e80290032215430f832106f2127c2b991550fca1f7438188590cba1464668884b06f60df42bf839f0076128c0a7814d0d99128e278806300ae49d437286ed0dea1a6c3268a6107be140c7c78fc11f6e060425184dc8c9b018c030903b1f760604282842d08f9146642a8389064215cc003847f1ada45543ef91670c16156c2a54321851a001c23f8519108a13e465d87e6851b001c02180e707120c84278864d093e2fcc190800708fe193427c87e70e3e1f9438188550c3e13c41c4849f08a605041ab811d0166018c030842309ea13542048c5b08fa224431e884b10b215fc32e839f051a40ea326c32109e20e241ab800708fe022c030864b0f3e13542478c5b08fa35b441c854b085a112c3c487210ab7067466f4321800e21142498043108a05041ab800708fe031c08e88550a3220e493a86ed0dea15cc2ad915508120c8426e45738c4a18a4668884a8ab7001c0218855101205041ab847f018e047403191550fca1f7438190fb10b2456434485bf0816092c2b78c33109602fc2aa839e8a331464021452b82f62032145c4d3051514961958fc88a33039c5fc450f91de0b22280c6c506821a5a252cc4109f910c628685130cfd0fee03a8079004e0fec6a082dd03f90fee03b807b0032048c63183e51b2d06b671080b304de033421481ad04d50fd60a080c707ea486c37e816c87eb089c5158d54835f0e241c783950076031c0318fa91f163eec0d78e6b0a8a0fd47c141af835e15147c141af80c63e2c01d800900ae07440bd81af07ee0fa46978fb51f2a01ec1a08c35059d0fd60bd81d100ea02e497186b90d5a47a434b927506f602940dd41b7823a0e540038043018e0e240db845b024e1294014801906f20f4c05f803b00c61b94898924f0d7e1ec40348e7d1d4607442a28e70836f134c0db43f38c8e0c8621786b2836f04741c780632056050405f80430076031c05980570052131c1e490c500f6100c1a084a518661b94376869b0ed606dc1c3427983a23fa207dc24d00c6075481d8d090a8a40aa003c38901f604740038393071e09e4864826500c640e4045878721d60c8429283f308f641d21f9c06319aa40e2190c11d0726225c28c427981f6010c003811d071e00ec1c980c701ce018c02b83f310121e1c1908bf909c620e442c883f0c4210bc32e844b0f021e4425584ad08060d040a392750dca1bb48f1869b0ed60e1c316852b03021a8c7c68279066d0c861c4811d0726)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x146a3f9d1690c8111460ce828085070a0c22847f18c462ba23f5c2731a2d1f9e29787d18c7218723e7c35101c644bc65a47bb881e10a23dbc65d09491ec665a840f07fd1ea600389168f4f001c47d479f819e15423cbc61f0c4622fa3c7c0b502051e2601881fe8ec302d43b047878b0e17923c0c68f0cfd1dce38087c88edb18bc173868a8be318e423945258c7215d2258c63508e50c8e19185ef0be2169c64384b086471fbc292879106451d961a9834b0a9106660cc818b0a951d860ff803519691bbe2bc86ef0c0b1814401475f890612145c847598c2e182c239474d8b06190239ec36b1229157e32e855e8e471f7c321471f8daa1b443ef914f11b6190a370c58d0a5e1b82388c58d101d1bd63de87cb0bc91bbe3168ce68dc318cc2b546d98b922ef2367c10308f9049e21f861c8143028409346cb885e2b8c8a9844a8d6710fc07f8bf08d5310fc07246a3804e07fa34fcaff22ae1a7234bc5c1177d17363fe91548b5314a42e685a88d1b0dac2a746578b861d32326c3750c97069c2a74605a58a1912301c491075115fe2e48c588ae7054c05b45638c060b5a2afc6d50fbe19122adc05b1851149632f8be88a43197436a87df1241146632e85138c4e22aa286cbdf0b5a2c22282c25f18051406294899889ff2be45ef42838c0a0a0a27ec663160913ee32e862715d113e6966864689eb197432f8af089c300a469744df899a324a105c23d0415128e3178c1e892f02ec3f8445f829e2a220fbc24703ed115602e8926889f170c45c44478b5a309a1fdc041010d0fde121868c87eb054427043f3848a1db21f8c61f0ec10f9e2648496819b057c06643d989a634aa1dec5ad11510e46173874a86fb0374519437b81721d62014c02703fe00940589179240e01842cf8185019617440148665016632d41e884030d96018c2e3823b028e028c929925f24f20c0a1acc56300ad0cbe2ae81b8864718042584321891a24e2186c07700f22bfa108c211061a2142143c0e7050d0c3e0ba8942861b16ac186865f0c4601ec03a86d30e0a0f62186c6230b5601ec03c85b9123e197c5848bdf12490bee0b4824d06710b3e24c8656842308442dd888d04b2218a108c8bb0b7622342d5807b00ea01e4108871d0e022f7c46342c1990600040078a66852717b46248646851b186c15b4265867a0e0a12bc20304ad087620b85de83732a3c35441b7883206c60b284ee835b05fc64d41a3a13e42ac2ce904c830716d4555418183022e5c2e08b98830317242e18b9482f718ec297856a825315e42c28a46814302843af41279c52028605084fa824705ec12381b8823b10d425d40fb8a6e00da066c41512a9029606e91a2811718e42b540578c16184430b8049a2de071a021c8450906345442a40178aba330a003c061002e018c003811d008601241c98f330712167c7b3838f1eae04a466a8f3c809301842cf80e70712362c1c583911b12360c6c78d3d036204a469c8d7d065e3154030859f223215146bb820d05ba206a00bc061000e022c08e83890092029402b80171aea29846c4401780c2167c1c480b3005200641ca80cd0846005c78b8f6b06f2149418640cd871202cc21484d3019a01842cf80171e2e0fdc292867e819b0e240598429072a01842cf8063002e3cc478b8f6b1cc215147e484df1e4a0c143cb8f3a80af012403080070b3e022c08e80430712018c066803b071e0e5407d83d30246015c6668f311cc2137c3d8873d1e75015e1e9838900c2018c02b84c51a3a049c1f583e11e5a396c7838f53035a01d4201844f1e71049e1e9806300c2005c7988f6b1cc23c241f3854500ea1ec40648f650a023c92091c0fb0712048c09383f1002d048e1c480b308520f4c05f80610b3e02cc058806300ae005c79883f707d234bc7b28f3b00f6100c1a0823b059e1ae4398873b077a051425084ef1ed103ee1c480bf072a00ec030859f0166018c01480190846005c7988f6b06f2116c2a284df1e4a3cec0e8817b25c61aec92786d910f2068c3e78e60819b001c03080491cce3622052c049000e04741c480b3014a0e3c214880a814b022c0248ce300c2001c08e8043071202cc0318057004e02946bc8d75019a360c6c4842303620f4c1ef8d391b0e010420183410f621b1439883bd094234746b98773048207fc6bd40a599c619f433d80610b3e018c01d83951cce005c7b58f310a8a3c940e88f17017e4b8c35c86bb249e02946978f3a814b47a403080631e6205ec11d81bb06f621e473081231e1201dc06486968093001c045811d00860e2402480fb071e060433d80a4830300ec28685030a26145427880610b3e02cc33f85211a7a3c4c7ac8e5b017e051461187f2814b0e541c7803b0a0614541c480b100c601840c080a50132060c0a181451ee23d647a78f35035a151418782fb1e7e3ca414481d51219060e04c806100c63c4c7868f1b036219440d685451caa3c3c78581d5058106061c7803b0a061454030838900c6015c0c08f131e1a3c640d881ad0812395478780750172075411d920283030e3c281838900c6018402b80bf0302060c0db8f591e5a396c20481ad02463ce4783823b059e01dc8c841b780c2018c02b81b107be395c7328e5f035a102403d84551cb1060e03080290032318c6128e5a830302fc01d850d09e201842cf80630fe6) (ReplayFast.packedGroup 6 0x35be20284a71a4132e655d8cb897df186c5f74d6d8c1a183c0724d6b8a620d9c2a4420b817a082a275c4c709d521262a8854b0a620de2419c849090e20ca6b4d1db014534768f186ba9707131c5c14a8785b605d454344eb9a3a12fc275815f016d359e31d8570887310d421c91769acb14cc0d2854a833306640ff4d6382a645da6b0c13b026e035c6224b8398fe350401b4b2f965e2e0a63ec63d18f9357e8018e2d03a240fa6aec1ed220d083e0f6820e9653138c594409f8786027c2cc4b698cc6197c5b44adf95be1a745a74b5d8cc2198c5ae443786ce10dc2324d5b83ce1f8a093c639024d35660ab81769aaf19dc09d4b4181062d026aac6651aa917162e290471d1208247f545c58b8a080c1068e828b8b39cc1028fda87830f0c05183c10b89355655d8c509a2f045468b4c51887631426a9c2df07e1027e8d5809f040a01926a8c15d22ed2a460188a9096a300a409b813b00fe353406b81ab00a6028c5a0c34b006d2cfe59f8b41090a2d4259fc483167d148630f85209a9f0f3c298834b0a9d0f068d583c09a9b00d4018866522ee470c05a8d4b997a028a6a4c3510791351667d8c549a87307c2394b2f96d60b845974d41898e110c08a8d41183e12fa6a0c4c71a3a12ec1e58115225d044e08984ba961b18ec55d861c96032c045864d3d807601aa66cc1a10d3d2df65be8db319b23f1a59fc487167d34ee0d0869c88eb059423a4d19853a11e25c9cb93214532e631e8126952f2a642418a96957709ec65c4aad80c634623dcc04f0f712a7654e8abb09022ab2237c46f08d2187269cc43b1a392df65be8d38997309f401b4bd78822108a439c00710e52f0e82b90bb059a3df25cdc6210d3a16bc396446b80ba11aa59cc2c902112c3659c82eb16192e4e853868721012df60ed81cf1b912dd67008b71a0be07548114b658c7a10fc13e861c88c7134487a803701da118a15ccb9b17262d920dbc1b709de058c15c4b6f812a32e227ec62309f92c165828b7116ea12045be4b05960a12142418b6e97372e6c5e1848117ad2e4e2428483172534e68058cd91bc50b0602f82c09a67014c0784b0185ce0b945804d2f82022fc23c0c4cd0f01036606c80db0c3934ae2c686330ae1345668a900b03b2378a291c4d30a45347626384b89a3723ac3224c4189ae310268cc06101620bfc1584d17888612ea68ac1d703c23722685c5b3115518163028d34821f0b140874d098b86452a67ec981090a25f267bc9ef090a27522b6c6390ad933d62e1898a913711e444d84728d4f105c3534cef89220eb2674c63b0ad9339e32e865f1781339617383089243170c62589208d6f0b9c35b857e99c7107405b4ce189a2118a668c27319a21fc23c7cc850f1d334623f8cd108c5337e31c861d01f714d407d45cd8c4e173266dc5c30b45335621e85350fa120f630c808a8f9320f43e446a781061a9a668c0e71565333e0828134999b123c5f24659892a1962664c1b32075330e29486310b8215860d98560990f321c2d04cbb826a04dc02580f0993702d42114c938b0a097c1494c8f8b0a289a645c177016a109a1aac43d06a913ee30f84fa91eb164c47a4c85882a33fa641c2590bcd32061ab80ce98fb10f430e4c61881e33fa62ec5c3142d31663c88105177531368d887628f9b096c3e64c4784b6322a620c35b090245742164c3d97d230d6027813898530da42a44c2784b6179a612c36f0a991a262e1862f0d11308e32e865f17b9307e20a83ca97ff197c36a4bfd8b86096c50b4bf38a5e022a59dc52f0a992aae3158b3b08592a8655085b70b5e2aaa550cba10b622a825f4c09702712eee2179100976f170c2f24b97803e00d41bc4b958cc2197c5e34ae989ae189c8a391549283197c4a04a8f951e1c8414085ff0bf62ba25c8c42f19012e36626864296e7198432f8bb696db18bc345409189a616e4010809106ea1ec25b2cbbb090e2e320c1c5ad03052cae12c820e961309cc3158294960b2c145b94b0784aa0c22582c48716d92c0e50089d7090227c24e8c9d10906121c4e749d193a212144f54aff80fa020c0578c849063001c4184af98c4e18ac3148b2a95e3187c36a4ac38a5217042d147ed8b861fb250ec5830b0a287227cc61f09f12ad6056817712752ace311912c8f1f33fc3c7847c954b198432f8bcc951f1fa458347b18f620ff2075c0eb236605b2544c34b0795299e2e18d34889f0edc2274a6394c616bc2d88aa694c72b142db8bb4921b16b448647ed8fda2482530c5ad0b6a2ad2493c5ad124d291e2c6865891b716b446d4a338b6a2a0a403c8070d1528ae0d08280942f312c322495589a222ee21988ba8e7b16e439e4943831e06a24a0c65d0cc22f3a49cc1a110191fc631587f090a3198442849278b6a2b0a486c5b51589240e2da898691f70d2c1e748db8b6616d455244b18866123c25848bb891e118245cc63b0a6e1872454c61f15d1225e80e81d51bf5223630f8b02910311fc49c44f789ee455243dc4c3086a015402884649017188c405487985ce444243bc6230da91abe3578642906b1c8441a4863838a15c2428c42f101d20d62fd82808dff1bfc3ee482f8aa2152c1ba8b64903710ec46c48118c7a323a407c62117f91fae3f590f6901b09cc140480b97fe19a2404c00711a1114613984508ffb0934117451b881e)) (q (ReplayFast.packedGroup 6 0x204e4e88b028fa3121c4f5477b96022cba384cdab131111de080863d08ed044e263811287e7102c1f9855d0ef51aae6378c650469074e0e98ff92046074470041d38d5607640e98db28d573f1c0ef8dc88bb334545ba41d783a607646e141118e12176408881d70e1217640888db08bb31c240ee81df03a6371a0ebc1d71b5912ae1728e20893310cc3e842e1898e31ea0f7c5b903dd08a61b689150cf20c82004c0090b0a20620f7c4cf06e235da0f5c36d064102f61db85af190e12aa046c07d010219cc33b8234804716f4886401b8b6a313a004c08d017a07bc0f5800904de32ca004c819001207bc13381df03c20164041807d00e6006c040802d00fe06a40118fdf1fce3dd47f28e6f1faa071c152829f08060d041ca80b90aa63c847f08381028e090c35541eb9032077c0f080090c6e07bc00d8081005a01fc2bb86770caa20b416e82670352008c7ba8fd5053e0b347f0400983de0afc0044023803600b413381a90221002601180ad015e207c0f785770602343c2bb8009015e02b4041807d010201fc33986750cee1a3c2ed81eb04de12f41198b7104de21c4445886b126621820f7c577116a08a446581e2822307640f081df1f8902f647b888512a2197c04681df0b5a1b1c461408d817a00b40e38111011a02bc03e802b003601fc2bb85d9125e18dc170868f1b42126432980f1102607bc28a8130902721f42c3891285c315dc45a80af0bb20b8426986e18b721b82170c02d038e02bc21381ef10fa240412f8dec83df0b840f78dd68dc32bfc1b58d7685c3155c2aa903083df156470f4111817a02342bb826f116a24ba05ec08d0aee05ec05785da811b15dc49881e304de02340568302811b020c03e8073010201fc08886e1102623744a8890918f223dc49f82e11b26376c6a38e071bca36040f781ed017a100c0a380cb011a0eec1db920102191b8608885770dc2218c49e890090c700b4297863310c51b8637088d7127b02bc2ef802d039224f46e648d7815e177c4a688d7128e170c1738e0a8dc302bc2ed86e0927f020403f8ddd1c0a365249ec5591b8924ce172808104b63084831893f09ae24ca088c07d010204442dd82d9046524c601180ad015e207c2ed856e897f130425f491d927a251c4a68931089e24726e2c0af0bba00b40e480831b9e02046e28dd70aaa251a6e2cdc50b3a375a731c433091611e2702c2cd1c09373670f85571b9920be2dc882e9b13170c6c44e618b721522325c5bb06ee192a72fc65f0b5a22a2638c62b18e220326eacdd500d539763bb878a9cb70d1c6cc4e5987ca103c2124e5782ea147a72ac34700dd38ae27884269c53120c4fe42d784ea07b416b45618c621582713d0231e960a3c8424b8d8a5217042bc8b8c9c47079c3fe4e218cc6444250ac2dd1429383e7078be49c3b19843684e1b8b76152a65cc4cf06e2118235accb9006d0a56175862b0b020a5435a86449b8310ec6a4429583660a52384ce1b0e12370270dce1b03aa07447f64e1b9fa2076c8094d8580b23612327c6710cda08bc1e043198c9e0c626c2c05b00be361211cc059018208e41dd4d3589ae34d2075c0c7028203aa70bc04d012d38566a5834b01452aae2418aaa9c272fe4264848b1c1f014c2304e0d8c56223a704c6210c462652701c5b90aa137fe04091849bef41fc2ac90149be3091c0df432f88160cba1afc03f067e0f541af8def817201b2191c65f0645119e26784669bd7188436a44998d1e12643294c49989217b26f4c5b51805207e40f80b69bb300f46ec4de7807a01aa6f1c5bb12b1378601c80869bbf0b6c09b4dd983b601a26eac6bf0dce12226e5c34108060e026dec03900d536ee05a84249513103c54442d384ee0b4a6dcc05506ce00da6dbc5bb0a9136d60c881c4983f00341c08775801e00543ba435986b231942a7451b86a612fc25d854d0696307a272c4e50a3612e25dcc68f1771196631a86589b5f14d42b843538c2e12ec25f8353183d36ae4c2848313011e7626e810d23c61e72654c5c90af232a2458c2df0f9622c26c5cc1505be362a6d4c43f08f1157e30f855e9aa7170c6a98335049a285a37ac6f50b41369e89484729b4b01545a04da387ca109a6d0c68f093a194a5b8cd1516e1367e2ae8557212d29462d685b314a10236201805f00f6051c568924f011903ce02c80f29b3b45bc0e4422d810201f411688609b37053c14b4cc5881233126ccc40306820dfa474c0c9027e043236fc39707aa23a2112c4f3028a089218fc03b0dbd0c4e18f83130cfd363e6c78752823b130c08e4d97818201b23c6c5b30f19364631a89069b1f0bb46c648f18cc6197c4784d8d84ea0b4a14ac2770529213e05980b1091a3154277836d181513de24184f68f2f18d442a8639109618d43cb857910b2157c2d6884e9a0712346814c499892190a695c52f00c634aa6c5c24d06610d162dd83450a9d36262c282590b6a285a5dcc6351771148e04a8522861f1a4c187464d8b7a19325f0c5b917c10fee05d83fa965313045944d17898e345a6b2c5bb1ac9361e32e8b689817130c6054d8384964bea0f2c05b03c935fe2ae8c5f246206fa5dcc4930ca52e2e02983788ebf1d7c5c58487177135f62d685b3176535ee0ff82349af3135c3a54d7780fa020c1fe4d7580fe020c25f4d7381fe11e26b8c0ff056d) (q (ReplayFast.packedGroup 6 0x314033926e81cb02ac082857703ee35b441e856b0c2e0392229c31506010fde0188a3c87eb09f4354401799ae005a055c0010156390c07f8302860f2f8c72042f58822392a0c9c1d91a6d02ae0fb80aa81bb000410a80b68157037471a80ab1c76009401580011ca602dc7258411081e391c7278e49094e064a12bc1ff1c79064e62f855b07e902ae48080aa80cf064c01881c5032607dc729824b00cd07de0fb82158826392a0fbc0250056000405b41939c760094725816f8492394c0008413126505760a7814b02a238cc71a887d1c85054e5f18e430d7e1b8c137847b060a38dc0a1816a827b07546cb4123922638da07bc0bf00d5003e07b8e4080030004725400b951238e2000c0011a6d00162ac8e468003391c0028e4302ba38d403b81571c6e02fc0b28e4f02c238cc61c80011c7604f4204822708d6347c8988e3f04821afc71e92e30f5e38e2002c0051ca2000471d813d016a091c0058e3302b6058c0aa8e351c9e38dc03b80bf024638fc97c800f0df2054a007c0011c76017409e800e8247002c71981551c6e02fc0b18e4f000a394409e80b5060e048c0a9c16f09e213cc21483a71c99048e0058e3302aa38dc05f815b1c6a01dc0b18e4f000238ec123805d027a1be4007c76f0e75002e0008e3b051e04f407c80011c760a3c123813d016a1bac8988117234e002c0e881d51c7238fc720826b04de11ec10a83051c6e38f417a80bf00f205fc0d685d30aa61774729400b800238ec147813d2086048c35e80c1160238e2002c0011c76076400580bf1c6e05540a981571c6638d4721828f001e07dc89880050d7e064a005c257000238ec0ec813d1c8e15641ca8c1f048e390c00591b700e10ee60cb81fe84af000471d81d904ad0b061ef842484af027412b876f1c9d095e0008e3b027a058c0b28e332086390a0f2c0c11a6d002e09e816102ba002c7194195818237620c9c06f072a391a007c15502a61f0471940019a6e064c00081551c6e02fc0ad8e3502c2390c00780690d721b043898727032a07146da8179031238f471c825707ee2dec71f4195920200020c9c001016202b460d803d007e38e47228189038e071431d82ab01fa24ba033c8d71c8500067198d370002019a0c8c3931c8d019e71b81571c86056472781531c6a019c0e289510512394c350840d04961bac1dc81170182114a033ce3702ae390c0a98e35001e06444d08e3c800334dc00780bf0002394c4a881891c7200f403486b90d5a019c16086e880cf04f4033400b987249d2000cd37017e003c09e819503ca002c0008003007a49bc71c823f048a2c02005c00f03ca02fc09e819300d2002c635419380b2003c09e80bf03ca1eac9018e35049605747214067a4ea057461c400f9a6e003c63281cb1c72076c4988e3f00ce38ca007caff1ca234dc02c813d0aa615942b38e531c8e102c0078e3302c2056c0aa8e431c6a38dc1258077017e29c45688e45248a064c0e28db502f238f41fb820104b209ac71f4193816202b460d81c312620aac07e892f1c71003e57f8e510aca394c723840b1a6e003c69b81c5031238e40ed8e3f00cf09bc69b8e4103b638fc1938315032638da007ce471ca6154c09e828901f21bb43b58385070e019c007801324de092c12288dd1c852bfe69b81df03c238e47208e3f23120a9414f8e33058211ec71b4951838e15947288e47038a0a242a9813d1a6e0e5457f8e4f08122404719895107092bfe0b1816502b238cc1608e3684cb0994722447582c211d23b7c4091c8d1ba697b8e508ab71ba43b344539b0638fa161c3a7058507961448db51c7a091403c81c5031238e469b876f032b102c72341938582394469b80bf1c8604f405a8059183607941449189038a36d40e58e411c72007c01a8195032638f42a985670aca076c30e8e471ca638fc205893d14e249ec7228de707120e4c7268e4b08a609bc60b8379065209ac882842883cb0b047288d37017e390c97b8e531c8e04f4125840b03ca156c03c800f1c7a0e1c2a98c6e9513151472247c18d4238d2160c2c12272394a160c7c11a6e02fc57f8e3502be393c5448e431606077c71c82c11c8d2c0e727840d16060a248c48e390ede36d403c8e3c9607390c72780bf027a483c08b8d82858302fc09e839508120b0411e8243160338fc3d78e3c95ff2a2409e8d3700ee391c2aa840b072a07341dc81df031238e21dcc0cb00ee04f41dc4a899a6e026c122824b047e38f47218e3f032205840ae8e331c6a1ebc71c803d03be1eac51ec289038927ae2aa83951caa0e124e8c00913a2390c4f588dd91ba38f24e8c24b13a127ae12289d19ca6104c653495192a21d9a3e0c5e31c7d07063e081c092a344c407c494d9c660ab47214947820638ca0ddc14f029605147198e35147a38da00ac013002a49d48dd81ba80231d9c3b49131234e49d400881ba927f0e4c72585031c9924f603c8243246d24ce1208af51c7924c60e88e41054a38ea497c34f185d244e1378909864e3902480c2a51c8123de03781d903be38ec8c48e3891bb36d446bc29f1c81230e03c807b1c7a39242078af49117075469b488587be2a2243ec0a51c8121c65b18e3290d739044358e370266037471a8149233a390a435c13f06fa38d2431c2210f712186350926d188520b658387551455207e864838f1c49) (ReplayFast.packedGroup 6 0x8ec725800d03ca06e4000814f0282393c71b8e41127e3492005ce4b1a6e00140f2800f1c7608ec0ea800d04ae002c72981b9071e39147288d7f1c920056207806c801b157401e4003800601840068403002a3922006ce4b000a003c71d823b1a6e07540f2800d042a00f62ac800b1ca5005672580012419000e7258005001e38ec11d8d3703aa07947198e41002a154c01e8e53001600241ca82570812393c02d85090006390c3fc83171f91000e0ea828f1be21c348f491310d7203d4001813c807b00140078e3b0476079401e4015800a003c71d823b03ca0054729803d8816085200ace4b000a003c71d823b1a6e002c2ac8771043a3922008c14d00cd003e031800503ca34dc02c80011c964834724807b1c8e003c201834103c2076c0058e391c82394c632879323120a9411f85531c8638cc0a68d26801f392c03180010022393c2088af5016e38f4004800b001d004672580051a6e005c0008011072a002c7298015047e0d04201807b03ca34dc02c923724660e1c11f81e51a6e016456086b90aa631946ec8e388023100c03d8e4b00c600140f28d370022002c729823f032207340798553007a07da00ac153029e251a008c0051a6e000400480b70826394c2aa823f02ba1dc2007ce530b3a21fa002ce3f001e00147288c1b1c8e0054725800b1ca609bc0c983a31c8a0cf469b83a31c8a00fc1c4840b07021dac36180108153109407c842900e316f44ac406d87460b02033c28910d638ca00ace47002a09bc00280671c76392c69b89091c6e02fc20080b3015e0164000800b0596103c0b78e531c9e39240a2807b03e9019e135867d0cf2001400784011ca21aac0368067024501b66da91890469019e69b80bf0cfa19e40e18a711c8a15146bd4015802a19ec720847b027500561378c1b11de3902008c0f701c9003e0078e3b000a392c0058e530aba391a007c55318ca31bc137826b05b2224a002cd37001200442a98223000a38ec0388c65001e38e401e8e470aaa0e54729806d082e1ae40558e48800b0014008ce41002a2f8c69b80631c76076403080111c86091c0334015801234dc00b8001183600540ec81df1c7638e47208ca72312062415382a508020a6c008892f1c8a29c4723401581ba15dc062856f01ba394c0048d37002e000465384011c8e392c207841113a239247278015231238e413281030021005669b834101521d9c96f807b072a0a240a981cd00220ab400a826e818b00240628e3b00e2319471c800f04ca391a007cd37002e02fc008800f1c6d099669b8395007a100454540c581ba394c0048001016e092469b8401018a391c12bc3950371031669b8017000200440628769234e0abc08140dd80120372111cd3703b2077c71d81f798ca38e20ddcd6504d5022e29a808a832306ec0a9c14f02a22532038c001194d019e719814d10e1002e2098e51000207dc0a98e3f047639440388e41001638dc0f2841300ce39341d386510852165428185531c9e391c3b781450019019e72881531c7e01c469b823b00ba002c71b81e5082600040c882230746391401f8815016e019c03f813f1c69019e2098001016e230c03392028447104c000887510e602da038c413000201c44458e3a8017104c0008d37001607540fbce3b00e31594636400b843e39340f2841300e2002c71e86b903ee4bd471d421f88260b0a005cd37032201b401f803d001507de8f485d51a7d01c669b80011bfe001c7238071068e3664724821d0aa6221413241539ca2104c60d81530327109407c8e4104de23bc2de826a82a734dc1c483a31c8a00fc720847b1c6e02fc0a980f681f310942658428802b390c18292ea802338cc0048e4b0002391c1ca809d0132026c07c8e4f0596018c71d81930ab20054008838081f338cc7238395013a026407c80c5070a018c2ac8e3a81f30e543b3876b22621b0c07c82270512000c47b40e5921238da062c0011c9600248c28e53016e391c20780a906823922055c7771b3102a61ca8c2a80b738dc69b80ab00b638fc0628e470806392404e80a900c638ec720840118360a3c6568e3904d6087c11184e122320f8421340ab80ce000416540678106019a02dc00100c6016c71d40679c92100c723405b8eba229414483031c85005e000802b004a00cc72380171c6a016c20084090806393c7248e4b096a0f2467180cc80b7016c72780250056000417a80b680b700c402d8e3b147a016c71d8031056a154c0e3405b815638cc033828f00b6390a033ce4703ee394c2ae82b480b7019c71f80010512016a062c3071c85019e0558e33029e019c06281e5186600c407242158aba222c00640e580f2095a006c00d0eea0e1a00bc0250056000405b8017042a394a00bce4701ca38ec2ae80ab1c6600041fa801703ca0ad471f828f1c86016e2298e40802f391c20580e51c7615740558e33028e01dc02d806725860bdc8d3876b07ee38fc445801687ef02ac71980e51c760fdc720828f1c860fd4000845287ef11ac72343f59c8e039471d855d05120ad672380ab1c660314012802b000202dc7258411081e393c22f8e4881cb041407280ab00620fd40e440e58062039446b81c481cb02ac0828d6d006203940f28e3f038a09bc13e82b51a6e0c9c05f8e3681cb0394728856507ee391c729846b881602ac7198077028e)))) (q (q (ReplayFast.packedGroup 6 0x15fc42a85810c52222c41442b1917e231437788b68053000c16d813b0162018c0308025056200a4088800f0aee0b7c8bb843b17e213543d340298052217a158c00300c601843518329063a0ac2351c6730d4608ba1fcc00305b6006401280f1027632ec04b80b100c200948bb843b17e203342dc83f88f4f2154366885888f7124442a8c5510b21354377847b10951e062618bf68b9b06a408840038b9a000c4188d130591173641888910b9919862dd8a148cb3138c496447b80c2315438784d508f5173616480028b2317044cd457f91e224a448d88ed17362512197c2dd012a16f411b409985ba16ec3c04007813201aa001c831000620e40038301899207aa003c0031072213c4184003904220c41c4800700060cbc3cb884510aa010c2bf84d50602189c42c4301a2aa1f7487d830110b115fe3108061051a11f462d882508761fac87b883f033a1f7c3308aab0daa0d5c2d5854e865f1244197430180c601842e6839105be0c02197c06300c2215462a870f09aa216423d884b0af21b3416f82e706030ac4412428d80c601841468bf084a711746994007955a15fc0588301065e000c0598d2b04de17743d482e7000e094a2bfc809065f09bc00180b100c60184180832f0afe164405985dd04de196446a88670b92341c8304659800615fc2c880b1060202cc2ee826f07120b9c129432f91be221c12f882684a7018c82c908720fe37d480a825f04a6098c197457f8cb202c41808003000e018c468891705ce34ac4898df71221000e3d380030afe22e4483457f925e23fc001806300c221b4137886b16fa1f7c3ee819d22ce43ec45688cd05620b7c2bf890a915b2034456492f8b1e000c031886d04de1762489c06300c2389a292c5ad0b821792001c90b1226149400187a68a4b018462a870f09aa33ec2928d9092271e9c24889129243076c6e949138f4e018462a870f09aa149448388918b262ee2292c47b0dde23fa23dc063112214942bb847a9213014c61a45718c32183c30a861b0dee15c2480c27704ea2b2a1cec5b906e2133c1ce48f7833a0832071c0e317d1126e2c9836d0936194c3398675182123ae305860d09362f2a46ec0d908b2159235ac5330312152a2b9c07f0ae512ce25984151a91110e63e86b486c3112402383608883199430e8443088200da05ec5290b8202f246bc629171907ce0bf824103e5230e4748d1d10fd22e62c98658914b163c0bd48938102448a445c8eb0c810bd62428483153104c617a813090ff00ec05f806885eb331c35442d185ea0b423d8c0950b7a1ec243eccb90c2e2f82405c105101521ce4c8899709022652438c48f01b91c7e30f871e90d718a42c08642907b163c607481f8a5e01b2405cd8f06151fe62d68dea8f9f097c296447789d211da3e4c58d17711f062e185ad19311eae6b28c28840f02ec103478b8d0e1e823bac5c908d51dc630c80488edf16b45d047698b5a29d23aec5ad1335091e12382432011157609f855c8e7f16d4613453582a214d20fac03f03e91cee2d68cda841f16c4107423980f208e2272c4c109c90076018801c841705241054727880634821a3c693068d01c62658070813f478404f4713817236f2386c0391bdd1ba631c8dae8d83103c6d146b789862cc2355c4331c251aa60ad91988d4b182430885710bad19f632e880a8c0f188430344eb887613aa20cc2d91af506de20c81b68cf7188c54746058b6a311a00ec01d1a8117563388b508ba71994628456f84f622e225bc4b70f9d159602891628abb02ec0b6455b840a378229ac24b25d50c46188831d0cfd0a36306828c89db13b440f839307163842276d0d7217a0e5c70c43f986d60fe2270c5c9193113160e38c650a66152a256c4d1064112962e482c2891318cc4699189181d11ee2df860488d716cc2f2445f8a5e49642b544538386066a1fbc693099a306407243f59896190a1f0c4cd22a10f26217844d095a0e160738cce870314bc5f0437386ae24521a3c4cd1cad0cce319858d0ca50cc62da86d0863f163445a43078b6a2caa17bc5ad12410bd62e185c917b10b465ed85c117b90b3626285b9078a0d941fe42cb882610a2089c4ed02250b0e3e485e4858301e435242b588f2035444d42af8afa330a153c05308ba44f4078404980920ada147c48f22c909e62d984a484cb18ac12bc61f259d088e32e86b6842b0e9c215420d86d6380a04ec4890f161cfc3bb86fd06fe029c04e816c84131024279837f1cba1222101c7630d760dfc04e806a83ef103c1e441f5872e089493e80f683cb032418f41d9826e012c09a41d783da03120e6c5a3192a0b420dcc47f09f101c63048070832728bc2a641918c4644420b7c16f2082401c0e88e3082df075c6eb81df1fa505761b9827882a714bc2c78c24829b0b7409a413da10a41341668f7a8247103c1f28cfe820738a44f6400d801a3a2c73a82031d0903e6339867b066103d6210912081e7057c8bb40e58d260b6c19940dd886632e2062c5ad158502ae2e0857b0bc901b62dd854e80cf1cb449c405b8b7a2dba01ec6190c160aca00bc7971a8900461f488fa801f0b6c19a400d801a41241048fec801b08341028fdc801719d46ab400587d231a2001c495059100067238001014e000a000c0170002002c14489470006002c0088e431a6e00140078e3b03aa) (ReplayFast.packedGroup 6 0x1c84334808b0aee0a0c2978e1b033a2874406872921f6160c31580b10c963594004821b002e18fc4d982c505d6042434585bf0ad922b60308b13158e2c4457b85af0d8d0a0e14180b109a2160c4568061086633444c8482989aa20a2141c5830505227629786b28adb18e437b856c8e5b37ec1ca909089f70b1424583f6816314bc0588577143a160c0308e1b033a005c30f8585144e292444e880c816302c42c18585148902c627d80b10b0622b400b80610c3e1b543a989a319fa270412d8ce513b102ce33d819d01660d5c59d4451916e02ca058c4fb090a22b42bb82830e5a287422880b08e5b1214030861f0e590a0e00b8c8e81632cec60785ab0ce619e42dc835705b61214030847f0c3e19a436887210e4a1e1414180e7187a041445c80b1152d22e61f087b9150d02c631f875f05ae02c2456c5ad0b6a2a6a27dc8b9033a005c2c188ad117e266c56d85b109f522fe0ce80170fd6323a45cc5771676303c2d5858306ae018405948b78bfa112a456ca810fd629ea449c43b0bb5203e0f6880f0c023232443c36706d121ae331865f1519215616e8c0690730d94730476f8b661dba2fcc5850bf120862bc82ca832703b40778192903710fc433417b86ce05ea359c3711cc117160ce85c4873b13442bb85b9073a380c076889288f7174c299847a89cb1334349914c888716b42da8abe859716b42d98bb0802f161400b82ca80ab124451284e50795005e00b857710361acc02a854719dd110621f8d7280ab18ec40d86b3122a01540048363065214bc2bb80170c7e110c16488211aca110439e8839079e028c14f88d2907313344ac4821922a0154435444390361acc48a8055021224540048442903700242bb8c0f167619b4359815308870d8c194852f0c7600242bb84430386234a3b4c0db1a651ace2c18964802f161400b82ca8bf315e451041f9806a07e22e2c54d0aa2185c8a044a38b0a15e442a8a6888cb16ec2fc42cb8af225ba0fcc033004245fc2dd88868253160c094408b8b0a1da200bc017011618ec004857711a6070c1d5830908be1aca045c1f9011615dc2978e1b034e00242dd8d6b0866359401b80ff0c76117c5f8408b83f215dc2978e1b034e16ec2a48d650c7e002424f8813011617cc1b2882083f314bc31d80090aee07e4548917f059610cc232854700aa128c27b86b51035119600485770a9219b433c8464859707e40ce8a1d0a5e18ec31f85771026234c0e181a900aa0b2c2a441f98a5e00242bb854b167619b40fc8367093209ec0bd41f98aee2cec297854b0b72005c31d863f093e204c46980a103f209ac63485c512f90b2e2d5867a82f714bc1bb8838802f18fc2bb817b002e0b2c2bb852f1c36069c2dd85491aca0024215837106ca0ca424f88130be6110a00bc57702f6005c165c73d084d05ee209817a802f15dc21585b9181e14bc730805503520b2c00b48a589220eba449c5771ad600242a486170c22182c23248918866122c23b483f907e028a445c0ed035d221e0048577061213ac2a4486d81fe0aea435c63b03521ad446948678c7a35ca374c32918cd15a630c860b098a0ada045c63b06f22f9c24f86e9011615a4239485f832e08ba42cc4c10cfd21562418a56822710ec089484f806a07f2425cdf503be3fc2422c665086a187241fc107013d20e610d84f69063186c155847c905f0b7411a45698ad232ac08082ab0ba633022b2c485132111962b2846490530ec435b481b8d4a005a3aac4e3103514b634e87550a59209e0e18d66904b19748bd48218652110a40ac43d0bb520261268c488ff70b1485447b38b8611aa1a4c48b06911d2e16e82d3812a134c09b411d85d643ec935874b09aa0b4c082811c801f1a4c0ba800e87ef05d442183f7068d1eae747909b07aa422a021c04302711ea68bb8dde8e7f07b42e080c50ee61cfa3d3c26f045d1e5e12d83f48007000c46e46a38006224a2b9c0030ae5110600184408887000c2214565800615922fcc0030f550fde00183f68327000c0c940fb800603ea2edc00319bd1736001920c8aff000c6d245078006461227bc003161913ae0018a2e8947000c6dc447b80062e0a231c00309d5107e0018b4087f3000c6aa43698006118a194c00315750c76001882e8613000c1b442b18006315a14ac0030ff502de00180b6851b000c20f4037800600da10dc00321e905ce3de87b2816b000c05a8dbb02e506d618481e7049a21a2059c80f0bf222a2058cb3f1689018e314825680c3197c32e8b988087358c09d4017838633a2001c01700061a44609883080530cf41ae4017802e2052013c27301ce141a012c69305b6490a00bc83108f61e5c422838910aa340c00b8839107e010c5748858803316cc1494017898e005c23d884e802f005c0b4847b108a215441c8859004a135426b8019104a20fc21d8028804b189c27b40198006018c03084d5051a18f45f883170369005e23d88450712009400c801701e2215441c88250086009c42c402980c211f431c8829052a212a013d0f70fbe1cd400182db00c204d40828b91107e10ec41482950946212c26a821a802f11ec012801901e200a400b83a70166018c00c8027084e307413585cc8053000c16d8019004a03c423d8cbb0f2e02cc058806107f23074014819d22ee10ec5f8847909aa11fc2ed88a50562)) (q (ReplayFast.packedGroup 6 0x2a2c31588bd153218fc545870911b621ac3f84a998bc205d434982db0c7e0b144a34a9786da0f72226cbbb070a1132547c2eb1af117f62fe84f8926316b44984a8b933616b400f862b09ea095a1eec58f16750e7e1628b7c852718fc1ee41d5873e0a4c0ed81d51f99202631f85b307bb202411b822f010a36d41ee8c8102211fce31587f312712a262dd8236950b157c4ba4a8191b6007c1144a7b89ea13e250ac5ad0b662e1c2438bac941f16b42d989e28a43187c36a85210cbe2ed2228ca0f08a22852537c44b154214845374a758906280a52ccc6f0f4d168e31e861d08f20a8405145618d2e1dbc2d18b1f177a158452c4a6f96ee43cc5574839940e20e450548df8b1e237a535c49107c129a637f8a84869f16542cb834e8947128c4ec454d92e2256c4b781d712c108b62ca854c815b0ddc1b38c670dd214e405682670459118e349846280ab1a4c02a4a338b5a28ca25dc4c10975240e2d68902814310ac050406380c613e2116c081015e31b4004807d0459018e03181028337066c30e4a5f810201f464e422d801a0444116419b8336086a52ec9f9076e279252bc9ff13fa1bfc4d54a4f8b6a293a52ac365019d28e65af86ff16c1237602688dc946f2d4c5aa86ff15f528c621787d28d1713e4345825682e70edc1de8173055d1bfe70686ff055d227651c8a37113a28c2527c25907e9283e2da85b3141d1ec626987b08f9b16d43e64a4b8b821b7a121c2430482409a524c0630abe281a522c629140d1a2e314862b0d1528f62158cf8921f2e7c5748b9c8f7728242e18a0c8a3f28d428f43fd8f760ff236cc09700851a5e34b85c30db121663328cdc8d2f1a5c5e047a38cba1e8a252c5b5155d118e3328858879b18b425243c785a2248a0d8c3cd24c606c423e411382260f1c231461b8c3611f23d5c08300fa1eac48743ff8cde199433680a31c2a0ffa20dc41b016d227e31c80fb0ae9050609f8141030a227c2cf4a358822109250ec89b0066369a3c7c78f00660f3a0b7c5d702dd20568748a1d20ad049e0938815006d28be18b80a29453118433c854e944f289c4b843c7878e02da513c96d12ce25ac2278974934313244ac485d90ba26822aac5550aae156484c4555a03215548124921924234146df81d51fd5248680889211f9d28866e8839320610ffe1ff8cfe943b16748784a158a422972000c03b00720002396c72d21490b0e2e182c29427424473b8dfa93d737ec1c9909093a3294c1db8a649343268484649c583da1b7a465c58d119526b684c90250ab242aa4d0cdfd071e424a4a8c1c7056d25367fb8dfb03a240721ccd0a51bf60e64845494784d60ce24a2c4910ea924fe33284c7180d1ba627586e88f030ddc0778780911707bc1b8888a8d9f18a431386ce9267189c4cf4789865e21a41ec805b03161e242bf49318b662c5a497c5b504ad24b6040807d192124a61ad80609237020403e8234916f163c45b49178b2a3592067c5b9019e380a488c2eb0cad178648889ad1222007c31589c90c861f743f490fb0e56282c3b68ce50bc2157a488c01f122216b4489c55f1361244600f865f0b5a0992485c9950906265a483c2fd19e523de30f88ed8b5a2ffa475c52f0931235e2a283d891a309bc19748cd8d2a198245cc0ef01da13aa454c3d9083e016a44ec5c108d5224e1c78e008bf302e42fc48318c1e20c22adc0b90ab520e62d688d68b0316b42c0431d8f3a0c723b4c58f17e504a62c7812887c31a4c1f0445988b21da2410c59311d50076019801c8bab19bc2ea479d8a6220e2338c6710cda35ea37ac62319111b7e32f8c8c8d8f102c4f546b58b5a1bd22fcc0450dbd17160a5879c8913163424440ab8b5a02aa2c0c5810abd15c633186c685eb2a7454b82f5090e2aa22b6c9c5090a27021a7c61d069e11645c544a3890a27ca1cec66518fe224a114cd8709f1038e2e187cb1002362c2f340b382ea133454380d71bbd022e33c866d0c3a0364071401f904215e42c2801f002e28a400b801f073a005c00f808b0e7a26944d6857701162fcc2df86390c3e005c114801f0af2161445489ab119a1e8426a856d0c3e1fbc38086d50fbe005c2bb91550bee16841db8ac901662c6a114c8ff0115007e00f808b0452128a00fc585113a022c251873d0aee15e42c288a91042005c004861f0fde1c042e2812917e622e42b885bf038a007c01886b5031219b459d85db06ae10ec2fc848314b2292c4688a548bf3293c5098a6b146a357452f45c58b0a022c2bc88a918a5128e2bb808b0af216144548821002e29bc32f85f90b8a128a454c5ad14de1cf452848218b0a15e4045857711da25ba251c62b011615dc25188a90fd623dc41048a9894622a247fc4d103d523c60b28302822b045459448ed8922237e45f83ae91bb088404b48d5861e0e841a348d38b0a25722f8c43b09c617c2468c3b70f1923364d58483134d17161b68a2914de197c2e248c581ce1e022e2c61f0cd21fc4139872108fe171414048bf94222fca45ccd65116f071409448ad84ee325a44ec6630cbe28e2445c617111613aa406c42f19491b3e5df848317a51a2e5928483163915b6089843b1a2e1b3a1cec65d0cbe2cb2094c63911a5022e045812885070dc41ce40b1858a0422045c283143a15dc2978e1b033a02c444e858300c2005c30f88ad101a) (q (ReplayFast.packedGroup 6 0xa8c1f8883885f3007c32389210fbe1f9417686b1113a1f8c4cd865714450a3603185bb05f20a34126801f07eb0a6c36781030546283c1fa429b803e361c14d42f985b6139423183b68537283c27c428d8226018c2dd82db045e32cc11b808f18de00642eb85bb0c7a0a34036854b06c60a6c47d83a306520aec08080a30c3a11c420d428d8c7a18644368a9a80c7006420c82f90226007c46d8d8700c6210c1468a6a883309ac00783799b0e007c46d806285370dbc1b1829a86d3185c3088770869b190c1a2c645148904762dd82d9023a08ba151c5c90b82282a0c9c01f1b0e064a116c47f11bd064e5078a48829b01b41d28e1a823b01b429981fe8227044c23f80190c7e053416d8299032616ec3cf881306ee0d9c08e807d042e0da4018822c85330f8451a8346841710cc433819b86ee0d9c374419384d60536089847f0032007c10582db032616ec11782370102023c0ea836706d20ca429982990b760b6c1178081029a07520c9c4d1022611fc00c863f032620cc440863d17ca0ddc1b380ed065213ac37488450cda0a8a0c9c19b0325076629781d91451082e089801f0c7e204c23f800f068e0b7c26a86cd0945044e16d83450032007c31f811309a20d342dd879f06ee0d9c1bc8d4f023a01f410b8329045a03fc10581d111d5082e2ca859711de082a116ca9b006e386c1168594823b16ec11a811d0b2a06621bcc5bb0f3e0d9c1bb8665003a327c21a8a9b09ee13ea1a6c26b06890a6e194847a83a3028c18a8108822718fc54085bb0f3e2e5c20c808f06f20d3400c839f227a10e424f85f3185a01f42158113144e38947ff81d121420a6c81c44398b760b6c266817509ca118c2ea80110146470c65d411d8b760b6411a80810a5e01b431d864b06ce0ca420c87d9108a353c083819708ae04721a2c019003e0d1429782db150216ec117823700da32cc047853d06ce0ca40a6829988560344633414d89a226840ba82f703fe0a9c6a6814c83b30ddc1b3863b0a5e0ca442288fb078205ec8d5822c8337134416d863b0a5e00940ba8843001e0a6417c829f2356114c336819b102210e40ec453d972e07fa229c6930cfe118c151cd4f078108b613d8452824f186c093419385b6134434980251086003c14c82a3053e46ac2ca83db0a7a08b430b8193035d14f633683770a7a066a1a2c63f150216ec16c8345045d13ee2ca8e1a8897236c11443db8a96184433f43b79a9e028a1cfc5950f3e013c42443458b2a0a4e6b281fe841715a42a540b382ea133405987a8839f03fc32c411d862223bc15940198032007c4988912811b16b44ac40199b0e0064315801f14a2095a013c64b110d0066315801f1516073c149811d0032009c2dd8d4f0c861f7439987f10cc202340ea836d142a18ac4a088aa804f11fc268862b11b6082c0138bec841718ac30f888f0fbe4b148b389390416121c4be4019823a178416d81cf151618ac00f86410fbe1f743a390fb0e660edc2dd8d4f0fe22504330808d03aa0db400c88091156250431585ad15322ed45478ba680332a2c149801f076e00642dd85e105b618fc11787d9073d0756268806d11720d1208ec1cf151618ac00f811d08fe009c5fd411d839e327c3c0801d09d610d433282930bc20b6c545862b003e18fc32087df0fca1f743a387030d620edc2dd806d1c360d5c1b683670856165401b880907b61e1c08e8b8903aa159c8b743db9b0e18ac2d68a99023a2ed200cc24d00322ebc5a4891117590ede46d87f310d622ca149c5e1039e18fc27d420b9c3a2ac20e7ca8b04e618ac38485bb0eae17846a781cf111e1f7c3ee87330fe21394105806d0a4e14bc149862b0c3e120c5ca8a310895082e3ab862b0526073c241848506ae1d5c2f087090b762a2c6a7862b111e1f7439987f109ca1f7c3de87350e8e007c31f8561107a1d7c15c8a15171e2e141db85c307e2285c1ed8bbb04162f7a2b0c5e10e1216ec54587571a9e18ac44787dd0e661fc427281cf0906295a17bc4e5068e0f8420884250746165a0e7c709039e01b42978527003e18ac32087e50e0e1f7c3de87570b760b744a082f70ede158434b81e70ffa0fd217bc01f0c5619043ef861f151609cc38481cf00da149c3e9852f0eae10bc17b8ba70dfe2e92225cbc70dfe2f12149c76f16e622aa0e7c3570eae178438485bb1516353c00f862b0c821f7439987f109ca25041498c0f1aca175c0e4844b0ede1a5c1fa9007039e4102225c62b0c821f9438387df0f0610b417b8ba5055e2e9a17bc62b1a150a4e00f86410fbe1d1c2dd82dd05ee1dbc225883d0526243c5d1444b8c7e16542eb8697074a0fd471781db20090bde1ab801f0c821f7c3de87830b760b74225842d0c0222f45d38bab05ee388c39d48bd9282342a3f8c0a305be2c240849281159a0f0a3abc7090b760b74545862b003e187c263893f0c861f7c962916705da1fc42f08d87117a238c51b92b901ce053408287570da216b454e4a37967e20f451c8483146d2a6e2dd853309d6023c20c4787969a2d3c37f85c30f0e2d2c41e8b3c91c72a2c00f8709098e0b7449f85bb0bc222f46c3862b0c861f7c17688e301ce05340828a9b0eae22ac72f8a9d8b662ed254dcd87153322ac72f89598b662d3245ec2dd065a08bc3ec832d06562df23f8c4c70cca16ec4ac85e08e13) (ReplayFast.packedGroup 6 0xc46998138838b0714149c083015e210c02d41c58f3a0b7421c81c5183a035c16941c589a616ec1498869064a0cb419382b30c1218442cb82ef0caa15ac0e2405b80b6148c1b58428836b107c07392b90e52459c9358753036a1f8a20fc4d3012a0b7460e813902d2202a183c1a1060d101e32e8878840f02fc3ed4167899a135414f82a50d260b6c0ba800f061e09ac6c28201180e02b417980a325de05040ff816718c2005472c83d30b96166402282068583153c336861c8493288481c41c5803e0b420c0c1090cca19fc0e28181004218443048033006a0924083841f0ba215d406885cb071a17ca124c1c50b8e0bbc124805d030200d41e185e301460f4417e81ff062e101c032864f05e6497c0bf859d22fe050410082c08bc70bbc3088609004200cc01a841f0ba215d406885cb0bc617ce1c585970efa17ca0e2c0350389060601a81c50cca060433fd29722721a9c05141818c22182417785750301196631f8a550031195e2668d608c6718cc52346418b6a320a12bc669106a095a30dc19d019d18065f086b3033a15dc68d45fd8c66205a2f2c433091e18d415a8ce0839b0bac0e6420f84aa083a2c5c259041d16162c28a4e8af7007c2af42e98b5a007c62e420f8342083c1748d3a8adf069c0d2803680030004035456d941a0bac4de45698b1a386a151c01f0545159e12f852c8acb12441a345618b0e17b229ec5b90d191496349847a8a4316b42f24517931207b44de4507803e190a27dc969090625b2115c04d18c6385c115911889df0e542c544e1995e10a223dc5b9220511d602c805f1bf100f601e847186e2380a22cd019081240821f3c26f10d1086e20c821b07cd0b7e16f80a288af175c177442d885a0c22229c43d06aa11f420a84ee88a316ec6bd444b8c2e184429880488873359401b81a70639012631e8329009200da216c1c706d1106e2dd81a706ee1e7a20cc5bb0a6606942a7421b8c2e192c10d43698c7a0da20eac37103a90ff664288d887ef122c21988d887eb122c06e42cf8c6e0b3a1f8c57b0ee90ed632087e50d6214921d2c4350cca21ec4a143a38f4220a43c6439f8b6a31d464141878b92061a1cec53902050e162bd81c2859f1a3c167437987fa10aa1b4c27d1ae10406080815917de2fc21a7c4d101de24240d741c38cba1382093c63d01f6070c09342ff810201f411942f5812a0b742698c1d05ea04da17cca7513e50bde1f683ef0baa139217ac0d71a650ace89c8507076a016a155c3a5074e0f6214dd2b9070a3632052cc3f014a04d205ac15f01690a3624384f884cb0994590426d8cba1b42116c5651329076624587548333208424d409f8cca44540518d69013e046c3a8417b8c42203a0b0c5b30f4105362d68d52823b163c45f408b8b1e0eb2031c2db10b1006631f801900c600f4045811d0a5e192c036836714be0ca459c88ea823b00f4297808b00da16ec41e806305ba14f43d340ad85ba24fa045c03d01162a5c056411394261eaa056c063003e006401e808b11b62a0423f80ad128209a421981d910662fe4073855f0e3e2322056c665193e10d4605856f02f5022e01e808b0b1e0f74031863f003e09a41648ff920be08b431f82c906ae163c32387df0f0638040ed84508117018c00f88db0332236c04586470fbe1f943c186b10bfa29ba047c5b3154d00f601e82dd0b76018c00c863f015a01b452f860b0a66053407f81ff09d6023c11a40ad807a0b740318019015a0dbc1b18a5f06520a6c23f863f056500f605688ff007a0de207ec36706ee327c194801d09d62112024c0ff009102b601e80630c7e1a5405680fd0c7e006401e80ad09a2007c540847f110220cc5f2863d06ee0d9c076811c81fb13442dd82dd0b2a0f6a056c63f007a018c00f8695015a0b7449f81130c8e1f7c3c180fc822718fc15c8a150abd03f64a085bb09f20b2c31480fd06ae1e7a07ec76f085a397c2d98ba6815b236c6c384f90c7e0bd458281130d9e1e5a01ec4cd007a07ac31f8019007a018c00f80ad14be07541bb843317f2122c4338160815b18fc00c803d00c6007c31e834911222fe4355848b0eaa23ec07680fd02c202bc17f826d084a398c05180ad053a0aac4f58b7d10e905861b3863d023b0ca4275834e81fb18fc00f8160807b133403180190c7e0a3401e847f023a0b7441b80fd06c60dbc19482b38c7a16ec52c82c9056611d417f411d803e236c6c38a48807b018c00c863f150200f407ec06d0a660b2408e403d95020b74031863f051a133400c836f106e0bdc70d84eb1c36182c2dd82c9029a296401e80fd05fd0bde1d283a305924282146c01f1b0e0a3467b84a30b5a0a8e3138256851b006400f863f089616ec3cf85bb051a0b74266913d1a660e7c021428d85ba16ec2668755144a24fc28b879f054e300409d419999ee15b42518bfd19f905862ca82c9215105361648368823b071c31e8369007a058417f408b89f217d404541138d2e12140c0408b8c821f7c44685211252339a031c0190226018c29783dd0b1e054c41e8e1b0cf219b41b1836d0c7614bc16d883709ee0ca422c808b073a1b62031c11311fe018a081c617117206ba031c113003e018c1468103049a0c541fa85bb07ee1394308814c8207018c14682df0b760b6c089801f045e04740f38c6f03320e9417b82f90206))))) (q (q (q (ReplayFast.packedGroup 6 0x116436384dd204a05443fa9014808b372409680150bb2074c46e90191cf2012c0228f76825b13c480f80291d9e00ec80b839708923752090c885203904660148ecf01921ae4069810d029605248109015082a0ac206ccdc9017e036435f86e3081e109c278850302da051481040d9817e00a4767803b081e01ac1c4842481af04fc0148ecf01923cac6e480bf0f6a07943799017021a030e250911280a7030c51f404b881e13c402585731f09012e0148ecf028a02ec0b686fd0b9a486c0ad82971e5501160148ecf008201d4204805f09e203240a5803f203e14547c280bb0aba125c3ed86fb0402478c0868337094207a40fb884f201100fe0148ecf019210242e284a12226405c6628c4d0fa900e60ea901e8053011480b80391cf204947c2811f1eee04fc01484f11b9200fc05f816d0dfa49ec4a5806a808b00e473c81251f0a047c7bb813f025a012c014901d1b9240642788cb1017e05b437e86e324f601147e38de7032a0e4c805901f0f8e10c2022c7b907de32c443182190456402c8048459047100e680e80391eee04840298f851b9202e40229017005213c465880d7203e0e84281843120420fb40a2816d203215042a386fd084a408c00f81d30e86104c2aa84ee81af01fc05c84f120320e4c38986bf0dc605b4112814320420a5480a403980a63e146e480390172011480b80850052133427881050aba04dc37e86fb0cee49ec927871301120e241e9901d054e147a029cdc9008a405c01481191652407428a9113203e406c0ea9018808b011405c8dc8808b00a4022901f00a63cac1ab84f11b92407428a8f8512561bf493d894b0e25014e022901f005213c423690211b92407428a8f85028a05b437e927b02ce1c4a022c0531e56035c6e48f7708fe011401484f1072e03c42fc871307a6407480d86bf081e1b8c2ae8f850a1212a431e8dc108e5035e08c8f8520320e2c09783d307aa407480d8dc903ea408425a8c6080a7035c3b380532031035e01484f122621b8c118892b1eee04647c24053867a0e2c1c1837f1b32154c205901b043a4092014c0d707124074014901700a603641e983e51cf204be0228dc901e31c4c05c88ce81b3407410480538052405c6e4803f2036035c1c480531cf21c4c05c83d5119d014e06c8053203e11b4810901b203a035c80c8403074e408c6e48029202e04bc092811f1f0a3ddc25e80bf094e29c42be896a80a7372480d80d707124064029901d0052405c06c8dc900fa04947c281f5204210440b180b681b33cac80d8029202e035c1c490191b321d8c3b3924f226208c47bb8119023e3e1473c804501760f8a014d01d01ae0e241d08dc9203200a479580d9203607146cc8e790ece44c408f82b281b3372480c901f01b20822029c1c51cf100a6014805301aa03c2009c7770d5a0dfc009927481af40740c082cd1f0a035c80b8dc920320aac35c87770fee447422c42cda03a372405f82d31eee0b3417a86b90e62446c21586c12042406c80c83d31add0bd606b90171b9200fc0c0806a859b035c80b8dc9007e0b32169c0d7202e372401f811f059b39e416680890d9249ec0c08712859b0f4c1ea8c9b0b9a406a0c0c94b01af035c0c040d987de0f7c73c81d52035035e80c802901aa035c89e8f2b1eee08c489880d9203e372435f83930e2640741f78e7881b300a480c849f196218d406c8dc90a7214fc81181d3072a25920c0cd3300534074014842b03020b3480d8389202e0cfc2228321025e39e402283d506ba1d6c3bb8d9920310b360148208830300a40c08209881e109a0c0c1811b920e24014901908ba407c222901b04124084149c411084d08261a0820903aa0a4c7c24181885600a680c8029129200a480f83ef07be39e40c0901a856708c47bb418183aa3722014c3d3088a11746e49017007e060480c894b00521bc436182ab8e260a4e0928e788303405c6e481811f0907561c981c58682100c68887128303252c05f803f00d6406435d86db0051059e06a8253126d05661c99018822316cc64c40e59cb64062054c5d912c901b625a86a880b711b47954035883235942c98b96806709bc088402382820bca010c2dd00e200841698033004635340ff83e6806701c41f380330cd6008460e82dd05a6035c03f8095006a15bc1b282cd0a4632843b08c36806b0cbc038826e806719ac0108c1d05ba0b4c06b807f0c1a183c305864d00660c74036864906d6176c2ca40338066008460e82dd05a6035c03f80950ade0d9416685230ec245da019c07107cd008604a84d305ba016c0548035006600841b282cd1152148c28a8351197e010a054c05b012a0b742dd80a9083a144495f8d4a815301c4137878880b701c4657805b09a6025416e80a90d2a008c056910f1ab232f404883ff1c2a00cc3ce84e100860aac65f40a980e232bc02d81590f3a134c37080e500e232bc0548cb482b301c42c9842911ae2342072c0710ade2342054c0711a2e05640bb4071852607540e285450a460f64207807102e202da038c1d5038a15141ec8523081e06940d3829309a6025416e85bb183a0b4c06b84b70ade0b3465f82ab22ee1aa46a8815f14220de4054807101ca18540c0865b02ce0aea0eac29309a6025419781d505660b7404a82f508321142159c2dd0b760c9430986090c2218543388d4d0582) (ReplayFast.packedGroup 6 0x62445b810916ca0c2408e83aa80733194006c20d0032002c01d800d0aa219e40f58a5b0c4229cc0228a050b8214a401c8a191afa271451d400d8016083400c803b14e6011450285c10a5200e450c800d06de0d8c023843b003229cc00e84c709d6146c1fc8105145a22b451d404794a60d5c53989d1077a1f0c38a83d6808b002c1068019007629cc529800d0c720f740a9883d0a5e04a41b1866d008a10ec5328a77023a113c4528a6c807700ec1ee820d00160064006863902a614bc094876906c620f43368045087e00e408e845f22720ebc1358469024e0c0c023877b058e212c8424047858a03e2022c4f70ded00ee106801900160b4402285d70075011601c826a807700ec0228e3103b6401a022c1e103ba370a01dd07b1be6077c7f740398016083400c800d1aca334c70d835706da0c24293852f140a071c01d8085003a00e46be8a7314a627442e08c050b4100ee2dd8d6505ba386c29781c70032149c6be823503ce00e452d862114e6292c502403985a205ba006c08100fa0034014c5bb105d0036004807d010209ac00688a280370b7454440158002004e6cf89ac8017125412e91370c6a1a440058da901fe0afa005c25d0ce618d424d8691092a2ee41d683af06d6004c3ac854b1916311424a8bb90016004e1d6836b05260eba005c49504ba19dc33986910eb2004c12e8495075a0dac1b780970015004e4968464800f256c00d89628003407400a8f85000e055480c80291d9e32c46e4803b00020e241c983951296407c811851524d2087c4028305204a004c01c8e79008a0f4c1f583ed011211b409c83130d8a40841be90150e8a0a2429a4045802a3e1480e8dc9000240641c9901f072a408c28a8214807314541f78214802702e473c83ef085500060148ecf00764074000901b20320d0402f80151f0a01ec65881c51b32080c73c876b2362046c3618f7700de34f406480c10d3603a4805819f12f23f1c02687c6800f3cac80c8001203600a47678dc90076004c0038d98802700a47678dc90076004c79580c70002406c80c83410806017c00a8f8500f60e2480e8393072a407c811821f204a00e4810814f044e1f8437286ed02f234043b583bf070e21942e78c33018202e48058e79042e07f201cc015223a3e12009c0291d9e3cac000901b2032100c00990171b92252c02387f7000f1d9c3b591310d86001c14b4013a03a0f4c80c80131cf200e46e4403f8a122f5a01cc001203600e400a80451f09004e795901d07a6000480d9019080600547c280291d9e32c408d8f77028e00fc8058dc900760304009901f008b0e844da4013872601ac00986b8807f013c4db4015a03a00540a280291d9e01147958343243644c437e86bf007e026c0b583051b92012c43f403f802a011479580291d9e031c000901b080a051403d803f186501160298f77008a12843544045a032014c7bb816900b6000480d80451b9202fc02c8389002a10140a2807b040e2b442788d010e4e0f4c215405b82b601fc01480b70826409411f82452016402413782db15de04c2029cdc9017e00a476780590002406c00a8405028a01ec25388c311d2480406983bb0df205ac182804b849e09bc80540459b92000480d80291d9e00ec05f80e500d50056000901b002a100c80c4015802a407c034805b204a011480a8143002a407c8108001203601ec0148ecf1b9200ec05f80f700961aec35f823d048e493c371900b0d46014c0af8e791eee085c80e81e50f72405a029c14300523b3c1fd805302d60804805830504cd012e02c804a80b7005480f805b00d305646e4405b808a405412581430002406c03d80291d9e372402c803b017e012e8c880f6808b372400a901f02b202fc0148ecf007640840b2901d08222c3c80480f70d76493c0228e79010e156c100826b2015011603e8294802b4074810801508221f5a01fc0bf1b91005680c8001203600a4767838908da366401f8f2a800300540008e78802b01a400a901c807f44cc1a14015807e3e1406c8014807f00540008e79203a103c1f28515084d00060428dc9017237240909017002a00a476790191296000435c87770d5a1fdc0538459052e016a00ac04b204201147bb80151cf2407c80e840f07ca4064715803e8097005473c804b00d30f9480e404b8242405c259841500523b3c0228f770192005473c901f19621f5436e80d300963e140958cff003a0d4c250810d028e05247959015055204ca025d01f008a3ddc025901c808b407400a8e79008a40841f2840f203e046c7c283cb09e600a4767833b0696405c80c844907160272022c4b50245005680f80291d9e010400a8f850176011480e902100d23ddc25a9113202e11240368f2b01d613c40664069802a3e140229021203a407c025c0d702c6173200ad01f010600a47678dc9017240641c98713002a3ddc0f28119203a030c80b40159b92407c80c83930e261aec36d83b1002a40840148ecf096a40748899017067a0d82022c3b1002b372405c901b203a407c6e4840f002a109c0148ecf00760f4c1f283df1cf2405c1cb80f0802b407c0148ecf1b92005421083df08ce405c1cb8449139d0056278901f00523b3c6e4803b008a01a435c86bf0d5a1e6c3738d9b1e56005461d9016802b13c46e491130942135404180291d9e00ec00a90232032)) (q (ReplayFast.packedGroup 6 0x3a40ce800304be14b44d941198b62000c0808061116a012c02389a28203275c030810113b1043643e8018820316b415140e584be0ba2061c2eb16d902ee1f081750f72377a050c65d0daa20043a986d10e6e0b9c203830b04c602ea04bcccd0cea1a12027c4cd10a9000e003804f091603744b389750b66000c4b98bb90aee16344b785c90c5a0f344b0914b05d613541fb895e8007001c1a4836712ea122c06e8967060225945fc88190032160c2a2853f0c8a165c3f280030d6218e41f8896e809f013c4b9801f021a2a12027c9690c4204340038bb90b1a25bc2bb80a0800f013c04b80070b1a15dc4b48621021a25bc050c1c312e9001e4b880a10042256c08685b9000e11fc04b89690c42013c32f89610da61c2c2a6871106ae030a050c9670b66001c23f809712d2013c005896506b602842dd897112b62584061d21901c902864b3809712d2013c005896506b625b43108be712ea1974620896b098e028426a80c3097102864b6809712d2259c32e800708fe18840b0400792ea25b4027800b12ca025c4b484810c6a1884080858d0ca61a44086800700420282003c9630cba256c003878b0c0904362d985b512ce00844ad41018c6a25bc3d284d509ae25ac21d8472812f013c40c819912ca04344ba8635091e10cc4388967085616cc6948097020104364ba804f03322594438896708fe16cc21986351032012c04b862302030e144b7404f92e6013c080847f01ba006400f819d12ea25cc0258d1b12c104064b9804f009604340ce810112ce16cc33d410192e6013c02581190fbe459c0804119a2aa191c315801712bd043600c8471070221f4246859482030a1c1b88467091a07ea027c97309f6013c4b38019033a16cc4b9867b0095013e4ba897309f6013c4b2873d12de007c080404f8b06013c4b841018c4e0ed44b840f98cc216ec6228d330a9d0116317804481ef0db410d40f182ae040202bc52f00ad03ae29b882681d314bc2b440e38b5a038a072c65f02f5015621d805481b316d458540d79102204a069c5ad0585033630f825681870ec43c640c1802e191205dc2730eda0e4433e913f081a051429540398b5a22ca009c03901822bac0618ad5017629f44cd89b9063e2b2c480801315d900e605d8a7d143e266c573857d1372075c3de8038818729f450f899b01862b9c2be873f1371030e50f80c115d6030c2c3800b15b1030e4cd8a7d0176287c0608aeb0b1a0c1413482590cbe33b41cf40bb8176266a060ca7d133616c42bd8aec817f0d8c48a40bb8b862bb2053c5b50dad027612c825b1485026e12f856081130b244a840878c46308c5b383a304ea0d5c4628ab280df188c025406d97c20062025c04b00de26740368089010d01b6037806d133901be31a804b091e10cc4cf882300de264c2d981991322025c4cc862d030e135425840978b1a18cc2978653228619ac348837706ce13dc15f406f90e2012a035c25f0955012e025806b045a21cc4ce8097014d01ae005895d00d6264c2d9899f0cba144c4ce404b80d6264c04e89910b6638244cf804b00de0e144cc404b80d6264c2d9804a80df026c037895d1c12267c32e831f091216ec4cd89770b860e7a053c0a70f922662053c06b132616cc70481c3133d0276005806e813701bc04bc0970b0e2572037c99d11a6267c4ce862700d6264c2d9865d111901b6036895c80d701bc005806a80df01ac0378e09133e21cc5dc868f0aee16344cc895d0b92026c22b847a8137267c32e82dd073e25da04bc9910017164c005406f8b7201ac4cd802112ee26340f6899f0b8616b44ca8e090cba05ec1ab86df0e221402035c3d3132a267c32e899d0c4e01ac4c8806f0e9a1f7c3fc899a801b0b240064087803e13d44c989970b66187c0438c988113264c2d983011322267c2c1855e810f264c2d980871322160c2438a7a810f16fc3b48591133101be23f80dd045901b60108977133e36244cd406b932601ac39e89990c5201b41da899a80db1cf44cc862900d6190c3f4872b08fe1ce448584cb0842267c37784d517d614744ae898f02d23432035c5830af2264439e899880d32974504406789922c8a02fc2eb135d016e05785de80b316dc3684013923217bc00940538d660dc40f78102809f16b43f6404d83660002025c98f131a382433186690e5625743e7899e808f188c033404584aa0b9c403403b8b5a16d455c40398f961902009c5b103da09dc0e6400d807204a400580010096004c00b8a050ab2003402380451d19003601c8369001a00ec00981f90ade2bf2022c0390252004c00b800b000228142ac8df9002600e4000800b0252005c502855705120e2402285d7209d004e025803900020a241c48e01008e004c74880452099012e0848039001a00ec1b4863d009a13ac232917f06520adc23783af0f720eb2009c0471c0200e4094800d00760004144838903162b5c2168e91211e1c343d7835f0d72417c84f91e9047606fc10e8012808f00e42ec81bb007600e41b48129001a011c0d3844b08c9011e01c826b0bb101163bf870c8077020400480830076068c429403b815e00e409485dc807300341c481890072154c45b828908ea00ec03f808100fa020c0048e911c02413484f90971ef602e46e584030ece48cc89886a11e960ab48428149127900ee01c852f001a) (q (ReplayFast.packedGroup 6 0x6c08f84d111fe0102024c8ff004e16540178398808310ac2de8378804f006c22e800906fa01fc47f870f122e009a017c0090589006e21981af06ce23fc0168433035e13446668bf9001201fc010802f0856006c0d2856f0a8a14fc07082c5021212640e4872d0151006e00d811b253e043a017c4d1199a2fe447f800905ba0b14084842b0b760c94188813b0442048400c908100be2832016c0090bc2134466682c705fa1dec679802b89a233345fc88cc802b00b401580888013010447f80490b760b7448d800901fe066c017400985ba00240208c67002a14cc21987e70c7a1c3c028845b180e071c18c82ba80a323fc02485bb005f00bc3cf4049801201046338015005e0b7429f85bb09a2040c28782fe802b23fc004804118ce14c429984330fce00bc16e80150992133c028841b009101462dd80af1236108c29f8112802b010416e800908661f9c63385330a6216ec017841b002a01246f1892c802b002421980410fce319c2998531005e165420d804900ae327c370891d00b60052020c10900fa0104245802f0012021c051829f05420a241e880510b3e20fc2e3810700f606ac09283c3030a008c92f823b019649bc34c84010bb9021e03e866f03d6008433285bb005e0f3c2ca876480fb0104245866f03d618440108665005e002431e84330aa6042403e8c8519fe11f420b82a50ae901f6084828901460f44150829f0d06167c2e383c3047601445bc81ab083206140ff81c102fe0192028c10901460a7c2e383d10d060f0c11d82a10b3e01ec33282890b36031c16483170046497c9378699080a06dc32d40418cde008433280090866118447d8433021218442d1402f801210cc247895506e200bc33586110cca1a1447d85a2805f16ec4aa848f00120b74633853f1236082a004c00912aa002430c85bb0a9e01442a485950c9615dc0ce8041069200bc13e82710c2a0b7421984d1035e24ec06b80e70dd203ac03e809301e235f402582850e5e1ac45db8bb3010e2f52049c271012603c632387df22ce0a1402540939afa2bcc2b88b6a80fb321467f841701e1014600484ac80830024017827d04f6186421984cf0b7a35dc028803706aa1d2c1e280f2801309f430a800900fa066a004c02f08660024245847703b2137a004c09304fa09ec30a82dd0b76066c1b68d7b00121514020892d051e20cc42b4093805e0b7422e845b0275014616e84330b7a024c0ae80511af500be01786190c9503c613e8831113d00be01786150cc100be219802f0916142c46c402f8ce60b74017832905fe0cb455a402f8cea10dc33a86730c2a00bc192863d05ba10cc09283b9046500be01780f102ed00be13e827b05ba0cac55a8037005e09f430a819b0cea0cac45d82c881e709f40798d2f22ed022655a8036806303fc13e80310c7a0222075c53106a9022e045858f0e7a206c1b1836f01d644bc21383ae824f35f40108926816f31140108a90814b000c09380b711ea459431a85e5014a04b44fe812b13a627b44f08a07188227d2095c43b025504b647a8299014b1a4416d80a50c260a2a093c691066502de47a80b7024e029616d86910516134c33280a4824f18d48b281270257007444d4127853245942a98635025636742f28126816f23d48b286910aa6072c16d8613051610ec2f280b7024d04ae309866f014902de421834709ce13a405b4127806610ac09381b3134e26944d489ab188226c2093c2490065029667891650c120b6c50e80a3062e029423c410b83960132064c65d104a1b5445840b984b2097c54940a78cc6029a041cc0d1bf5020621982b480e71a744dc4041a1520a2403f808101063df482b80411ede0a94150903f21762f0c0bf814900e63c0c06481bd02162054379928b00b6154c0d64073a15201047b7829d0102415c15282a1048601fc5e1807d1d4e00ac698828900e63114268843318ce14fc2304073a07e400c6af871702f90106040905700fe3df485482890d42032c37291e300823c0c039829f0ffe42ea039c07f1efa1a8437591a70dca493c92281470196020c874807d1d4e020482b8073005a40fc12086bd1abe1d3c1008e2d03e602e41bd83b324dd0106144807f1efa1a8437280cb010643a403e8ea70102415c854804110c22f0c14f903f08aa0d04870406f937601bc4df865d0f82000c0908587001600ca090c9bf137a038c4dd41198bf6040600b864281c723dc313801f0e45030e15e8108806700cc4ea4061834215c2022c623032215c4334824d033a1c946ad822e8067000c019897d024201844d180c3138201144ec40c3818615dc019811912f9030e03089a30242000c019897d0c821f2c8b389390095018609080610202000c019897d0aee22d44e0804b041e26ca030c003006625f412c810100c2030c4e9858d063e27041348ced0f99030e019897d000619043e587bd03ae26ca019c5ad020200cc34882d90096030c15e88b5063e15dc4d989d913a618b437a80e28187030c090c5c313b1030e09080c313b104864d1804b00060404400880322ce1d2415789d3024e03a2061c9a3018626ca019c0330aee000c4e0825f0b5a0404030858d13a617042f387cb10ee012a019c0031382097c2d6812113a615f42e085e70f96459c0258033024f067434e89b2806716ec2628032824327044ec804b0202) (ReplayFast.packedGroup 6 0x286a03cd08f1126425a035c5b30c4601aa03ac5bb00420eda034c6230b0e09646f440678cf2011202dc0190122222c03640518a7a0062017c05113ca28242d7865f0096188c36a86d30f961c143858a0d0f762edc2f48577005e0ec43c68b3517be16841ab82050a4e36dc4c4402f9412197c0208a0100a227942d7804b0c461b544008a0d0f7600bc02d86b709aa058434487a308fe26bc31280fd1815016e0208a0100a2279450489f9089e2832028ca0900960084028402f80ce282428b806f131216c4025802f13960b6c02d83b113e2197c31180a70da613f438c871b0e1604140628a0500d2134c63d89f9094e01d40b4813519760f2406a80db08fe32aa03ac04b0082282403389890b6201bc28b8a0109fa016c311865f0762041403484d318f627e4253915a80d3012c5048067131216c4037851709fa041402d83b105c201a2033ca090cbe019c3dd804b0c46000c037806b8ae21bd464c87cb03ba17a2033ca090b5e00844f2405b80ce016c0108003141216b40f389e500d628143dd85a500ea1f0c2c3871513ae0f5c2dd837280eb16b42d2877308d501ae29485c10afa1ad2033c02f1396016c033819d141216b416c89f10cbe16ec11a80850042279459a87051811019e02d8a09004227942d7804b0ae20482020ca0900ea27942d7806b005e272c34984cd02ea019c056801d141a262403c843500f612fc25d851b076213542bb804080f7012c4c48a09020a01bc28b82d70e820b8c183897280f3012c01789cb05b628242d7865f13e232ec01681050e4a0b5c037406780ea27940358a09005e272c02589f900d2019c4f8807900f628141ee881f00662624001835b04b206841358fe280f710bc0ba84cd05b60ef405e87bf0f8613543c2871b068e11fc226407993f2019c4f8807500d200bc4e58175099a0b6c4f28a0900f2235426a880d088e283203cc357227a0f5c65d8c590ef1019e03a8069005e272c0ba84cd05b627943498a0906920d5c47d83d70ef21e443808067077a041450281350a5e03b412983d101f202ea03bc175099a1a4c6ef80b50165019e03a806913f200bc4e58693095e13540334075941200bc4e5806b004226242d8817505b61a4c14585b910b218444fc8be10a9e27c41ab82f710a211fc1f0406b80ea453c0354075833a017e02f804a80d7012c50485ad0c4609b4506405f8d3a01ba02dca09009601464c4806f0b1625ca017ca0d024225cc172804b04ea20b44c4802f036a2792017c5b30096188c035402d8c4219a2015c02b005a141c015862710b500b6016802f0fbe014402f85b300b5017e962802b0c3e09b442d405b8042247a028c65f0b5a2bc4015402f8fbe00bc3de807900f62f7c8b388a7118e222449c88e0805f1f7c176802e80931f7c30f8c72805f00bc4cd402d8fbe00b402487df005a266a024c7df05da00be18688f2805b0bb401688c7061a23e2016c02b00f601e427f80c0805700ac0168049005e2072024c02d1132239403b807900a100be017804910550146457869f034221ba024c2e500ee01e416a874105c601d406c402f805a229c47c807700f2231c66c8888805b0084017807700f601d403c8b350ef249ac01688f3120a2fd44a9402d80f601d459a87790e0249ac2d9807700f200b42d3856311f100be03b807b00f223f4492891f17be1f143928bf511cd00ae015802f006f124c052402f929e00bc015869300ee01ec03c80ad024e0c8c49a402f9142253c44188c10b6201d403c81a1005e1c74109402f80f601e43808bdf12ad00ae015802f12ae00ac423802f126a01dc03d8b4309ae253c03d8446805f0294420802f091e20ea017c211014a11fc03b807b00f22b8c365879506ae1c2c017899b118e16a4388884c805f01ec03b8ae30f321c94186882a805700ac348821100c500b603d807500f22cd45e88bde8057230431189570cba01ec03c850d129d00a624780a4804f0bec601401b8012009c014802b005a006c26882dd005204e404a88ff086606bc09a8bf9004e002401785bb0a5e10ac084832509320c4c02480df006e42042b689ae806f006410c8545003e3b8c09e8f7b18623d2a017c027005d00b60138009058a00b400d84d105ba00a447f8135004e00242dd85950212359419281c90bb2000a016c029005900ae1638109005500a601488ff004e002401b82c70bc20bf43bd8df5210600cc5048a0d135e0e6c0284037886600a465b8367001200a421982b50c7210cc16e801b069e03b4004802900b600dc47f8027122d016e2198c791956078a02bca130065010668485c30bee1ad2014c009008200a417e40518c5e034a020c041005316ec014845d01da0024028852f0932106413f405180360b74219834f01da00240f184eb0012078c22e802901da009c21982dd00360d3c47f80090832152401b827f19aa1652024c00905ba10cc31c849904fe063442f404188ba23fc0138009058e17843bd907d1bea00cc1c7907e8053009c00d8009086600a4245845d00820b1c2f0877b120d010633286110c1206c4051878f0e961ec40b884a908a500a630482b4804f13440048433091e18d415a8ccc80370024219837d0036123c651401b8036047c07680ef00fe0024219802f004e18e407d8109093209fc0c681970051009e013804111fe012401940418692)))) (q (q (ReplayFast.packedGroup 6 0x7c32287e50d6202e42f5404f803e19143ee90fb0c4e305405c86af152501361b584210c0500a633285b9005213942f04029805210842dc836b01ea138c594849102361472014c4c10c7e00a432c80cf06ea013429c8c7f07f101362dc84c10a96185c3058d75039e0c72014c5b90cca18fc27282c915220674332801f0c8a1f9435887df22ce10ec31e8a25031e15fc014853b0ba609c4140875d176e266a00ec01d009a1ce4009863d074a00f2026c7390099007626181eb009a00648bf8c9f003a21ec261866503d61ba4009403d80b600641c08c9f007901360048012808716ec08a84e31a7215bc3b289450b290106047808a807f018c002402d89720012012c033007e284a011c0250cda0b6c016822f0fb208dc197866b04020c141e181090b8e017411d92810082008c19a925f0d3244ac03e40418cca0c1418b811b0146061467f8c8524ce2904200807c805b009416d804103e200b2020c095009a182430986810cca00143a8812301a100b6337866d1af6353409b402582120084012802d01460c5c18a879300460f0c34c85d70b1e1a92016c3890cca19b46308cff11f60f3c20b85d10756245419d82ef23ba31942c982c500ca171c14483f2804b003c21580d0801f133434981751086378c01080ad001e01dc02782f3028200b4110802507861a6492c8a11061d00b62668de30c22386c01680a50ca20422016c02100320102007c693015a00842668de30b76010c007883d00320f1c03a400f908603dc2668de302ea00b41108025001e05d4179814107861a6492c8564809b199464281d0808712740524037a356332a01ac4ed075200ca016c2dd1ac100ae31e8d190c3900a603c8032804f004c008863f006617840018589058a042401380290112127c272854700f100a631f8011002600cc16281090bc2150c2a284e5093e2172013c0330022160c009819d090a08b463889a68027006c025801311b6004400f8086802716e4008819d0c7e00cc2f0801301621392009c1ef06e2040c0108283004e004c4dc8c710c022c9a013c0271b0e0a32013c08b090e00ea008c019002201b423881ef0739004600c8021003e00cc00880b3015100462f082db003216e4272817508c6184c30486110c2a0b042ea82f700220c3c47880a2800f00cc24284a504c9001600389c7004e00140014027804e26a2002c00500520f4c06580c1014a009c019842b0096161c01586511a5a01a44c185bb0912072c66489f4805703043488027017a17f44fa4029806e0302002c0c1014a124c0608691014a0b6c014802b09a60a2c01085b90122184408486510a920f6c05b8a910352010c6a68005145e32ea015cb470cc6032c01980c1014a00a456e842b004e2c54526858700d22a8c2dd8035091207245d2804d0366194481d402980520302013c0c1019600ac06182db0d220a2c15e802d085628f40258623004e154c45a857713f61f0405f4027818200ac06188b50aee0af434880a508fe0b6c145858d174a2b845ab85b30c46198c0138bc5005b009404c826a8057271c003c04b13f600b44c18007005500b6100802d00422772016c98307a627dc00d89dd13f616bc32f8623005a05a43d682e7011900b632f89e90b5e00b4392872100ce01ba046c0071351019e16e82e500ce02ea022c2e5008900ae2da802b1351001e0628983000e030404c802113f6031c04682e517720a442c689230b920b2a063c0030182001c24980c113f6197431b868f0c46194c2bb8504800f03144c189fb019600cc010865d0c46277400385b3018d02fe2eb8bc9017e429a065c00b018103164fd80030342159c03740c1818227ec00f8645258a031430f8a6104d9031606089fb004200640ce801f0096346c06089fb003e19143f286b10042032c0628ba6819703044fd801f0c8a1f9435887b316b1031e2c3850481832d6c5e68a6515ca2a940608ba913f6170c03540c180422adc5e68b5b01822b92062c5c30a4103062c58a64817f17245e740bd8aa6042a05dc2e5053500ae31182230055014e2ca8052809f008434980ad009e003c46e8074816b0b6c14540938c3e1b54333865f0126266a059c4850fa102be2da85ad151902a64818228814f067436a80a18eba1a74046409d8006225c82e408f8076120c0c1407380e6012a045c75d0fd628ca044c63f0ff5009e0138278807b00f41ce806c8093012402c407f80fe0bc2030c5b500c101ee8b392b901ce134c17682db0a4a2a1c0ba83e905be0a6a00bc0590fbe005c30f86d50abe2d7202cc07b00b2005c323847f07ea04340ce807b0012005c322808914fe023c0424089820224cc08085f50c3e0224198405980f6002400b864708fe191402c8abd021a16d40ce80850025016600b8647090e027403d8009002e191c23f81010bea191430f80dd021a022c5c4819d153e016456d409d802e0d14080407b820218a400b8645140e005c3238645094601ec16e809d002e191c23f85bb0a5e014440d80bf125a15ba03dc0170c8a243400b81010bea0274322861f00f6300a03fc11700fd027604e80170c8e191417c409d802e191408086290c8e281c251847f023a0f8202cc08900b1024e00b80848113453c96281190501021e0ce8085819a17d42ff925a805700ac050407f80564b0a03ec02b232501ee04e8a9504be) (q (ReplayFast.packedGroup 5 0x123c00d881b0012029413488710c7a10cc1bb83670a7215146a183c10dd200ac1678c770cee005200dc007091e029431e84331772194c339866b0cea19dc6b588bb1c1e00541054013802600b200cc38d0065005e2c38032800b131c002401388760012008c665000900361ab8850800f00bc003800d002614bc036819d0022361c004863b00b21f7487d87df22ce187c1d28073000a006469a85bf0ed245240194013801a00740028011001a00f40ce863f00261ce4029401380b21f7c8b392c50c3e028470e4011801a23fc009400d8096003400b801b004e16ec008819d003e16b404240278b7600440ce801f1336021463880211261004641e80108037003400b8007003600a42978026805300444cd819d003e0104042401b8cbe005c297800d000e007c2d680e30036009e02888b7031204a200dc63f057213e200bc00d000e007c6c380170036110c345401b8042064a00bc193001a000c0108af90036005c5628a8319522a3200dcd8715f2007c497401780361604534400d9b0e003400b4019921a1b5200bc0590fbe187c48186d4801b361c02c87df22ce187c01080a70031001e00b83f5001a009c48680170006187c00387df22ce1b542ff865f158a28ac27a4007803e01641a686430c8e1cf42fa8006804f008400bc01f0032067400b802700b21f7c8b380290be2361c05081b88053005c26086650062378c01380590fca1ac400c819d001a000c01485b3128a00cc04d8b8101562dfa018c00d14c6009c02c87df003206740494027802e130433285e11bc600648bf85e100aa009a00bc019033a00340018941002e00e42d9803111662b3a018c5b3006100e658c8039176900c600f80cc805301643ef916715bd005e02c87df001a187c00b88ed1769005e2d98016803717042c2400d800600a4024800d0066003c00c819d003e00c4026899b0086346c242801b16a9013600c819d0c8a1f9435880e50f662b4c68d8b32808700640ce801f1336346c6498b36806300640ce801f0c8a1f7c8b380a0801b012400785e10052006431f80310b760b74007892d0c7a2514248800d18c2151429d8355088215ba018c049001e178401480190c7e01342dd82dd001e24b40218491001a151429d80310ade0d5421e83fc809b163c45240498052000c46d85188053007c32287e50d62000c01482590b6a17b2014c04d004200a400f86450fbe000c31f80490d260b6c0ba814d151a266c68d807b0c350126002801f0c8a1f7487d85e1009e299c54980491a4602ba027c04f0bc20a24002801f0c8a1f7c26d84d900b6039417485ad112a29e413082510dea01fa02dc04f0d0e) (ReplayFast.packedGroup 4 0x6e003800f02d2012c31180a508fe1eda00ac007001e05a40258623014a11fc03889030f6d004e0038001001e05a416d804b0c46029423f869100de198c13c89e700e2282c4c581ed006e0a2a000c001001e05d44dc8a03000e22d42bb800f02ea004c2e488cb13f9004e00781750cc6012c31180130222277a009c007001e05d433182db0096188c3488071007627fc4c287ef019207b438085f70e75000600380011196175a000c007001e05d40b4804b0c46029423f800100de26c4501866304f2279c038890d1316011c0014001800e0054009800f05b61a442c988cb0006072c084800105160274041831b0a8a00945c9401599d6001a009c00711ea001c007817522361a44215842909a6103c00982db013e0a2a007c00705b61a4419c801b002a003c46e801f0856007200fc2db0012195a00ec0070d22003c00a8d0f0a8a015a007c007002a006c004801d001e10ac00f8b9701d2071c00080830005007e00e800f002a006c003842b0d22343c00180e90b760d644a6401d800e0b6c34889468037001c34882db02120a2a00cc0070d2200fa00ac8f5000d004600388f50022165c01180d10ba200642e587b9110a027c2ea4009800e18d424780090102123c0528009057e025a004c0070332123c4388009069210ac01a4009800e))) (q (ReplayFast.packedGroup 3 0x4c4ed82bd134e000c05286510022012c348800f033a06844c089ef10aa03a4002817313d9003e0258009001a004c4ed85b3002900366c3801d0b76004c00c800d001e0d5c507801a801f001c00082bd134a16ec00789e10c62012c139842f014a11fc303852913c50036003801d0b760064052847f0b66003400dc0070b76029400086510096006c2a8401d8026000c025801d003f0184037401d92fe01bc001804b00d633d44c3401b833a00562b8806e8027001c05280010ca2004434880b4801f001c00082bd091100060008013000e197400781690096188c052847f04f2005400d85ab0032232c26b87a513c1) (q (ReplayFast.packedGroup 2 0x141448180010096002c0108a0e80170b742dd865d008a01ba000c00b001a012c0378003001e0084000400f8cba01ac2e1800e8017002400585b5001a1974704804b0cd21c8400181a100bd000600089c2801f00044e4400d80022732005c00112f5001e0058006800b005c2d985048003001c004800d0002) (ReplayFast.packedGroup 1 0x24000800b001a38240018b690042279c0038004801b012c4c5801f0005002e004865d000238240018007002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35544 : (runProg 6 (evenMask 217) (s35544,get4 s35544 0) p35544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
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
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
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
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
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
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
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
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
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
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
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
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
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
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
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
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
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
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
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
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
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
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h40 h46 h56 h64 h68 h72 h76 h78 h84 h87 h90 h93 h99 h107 h114 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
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
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s35544 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,Z7561,(R u1 Z4 1)⟩,⟨Z1076,(R (R Z4887 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1977,(R Z5988 u68 68),Z1977,Z1977⟩,⟨(R u57 Z2945 57),(R (R Z6846 u28 28) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4182 u84 84),(R (R Z7736 u28 28) u40 40),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5210,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2253,Z6296,Z2253,Z2253⟩,⟨Z3228,(R Z6977 u40 40),Z3228,Z3228⟩⟩,⟨⟨(R u107 Z538 107),Z4452,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5429 u93 93),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2482,Z6572,Z2482,Z2482⟩,⟨Z3488,Z7167,Z3488,Z3488⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4774 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1788,(R (R Z5649 u117 117) u127 127),Z1788,Z1788⟩,⟨Z2675,(R Z6755 u68 68),Z2675,Z2675⟩,⟨Z3707,(R Z7404 u99 99),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z3986 u12 12) u76 76) u90 90),(R Z7594 u28 28),(R u65 Z23 65)⟩,⟨Z1114,(R (R Z5083 u84 84) u90 90),Z1114,Z1114⟩,⟨Z2067,Z6044,Z2067,Z2067⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6869 u40 40) u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z310 7),Z4247,(R (R Z7759 u28 28) u40 40),(R u7 Z310 7)⟩,⟨Z1373,Z5258,Z1373,Z1373⟩,⟨Z2295,Z6368,Z2295,Z2295⟩,⟨Z3322,Z7023,Z3322,Z3322⟩⟩,⟨⟨(R u78 Z684 78),(R Z4540 u117 117),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1643,(R Z5472 u127 127),Z1643,Z1643⟩,⟨Z2504,(R Z6656 u40 40),Z2504,Z2504⟩,⟨Z3545,Z7204,Z3545,Z3545⟩⟩,⟨⟨Z875,(R (R (R Z4799 u12 12) u76 76) u93 93),Z875,Z875⟩,⟨Z1855,(R Z5713 u117 117),Z1855,Z1855⟩,⟨Z2740,(R (R Z6783 u28 28) u68 68),Z2740,Z2740⟩,⟨Z3756,(R Z7450 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4019 u12 12) u76 76),Z7632,(R u1 Z40 1)⟩,⟨(R u7 Z1141 7),(R (R Z5123 u84 84) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z6120,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3092 u64 64),(R Z6891 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4307 u90 90),(R Z7800 u99 99),(R u7 Z340 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5306 u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2377 126),Z6444,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3357,(R Z7077 u40 40),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z710 7),Z4666,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R Z5525 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u114 Z2598 114),(R Z6719 u68 68),(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3594,(R Z7249 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z943,(R (R Z4826 u12 12) u76 76),Z943,Z943⟩,⟨Z1895,(R (R Z5785 u117 117) u127 127),Z1895,Z1895⟩,⟨(R u56 Z2826 56),(R Z6804 u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3806,Z7486,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4124 u84 84),(R Z7696 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u56 Z1201 56),(R Z5167 u84 84),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R Z2183 u122 122),Z6232,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6912 u40 40),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4367 u127 127),(R Z7828 u99 99),(R u65 Z430 65)⟩,⟨Z1554,(R Z5392 u90 90),Z1554,Z1554⟩,⟨(R Z2427 u43 43),Z6500,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3418,(R (R Z7132 u28 28) u40 40),Z3418,Z3418⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1736 u50 50),(R (R Z5568 u93 93) u117 117),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2635,(R Z6739 u68 68),Z2635,Z2635⟩,⟨Z3642,(R Z7275 u99 99),Z3642,Z3642⟩⟩,⟨⟨Z989,(R (R Z4854 u12 12) u76 76),Z989,Z989⟩,⟨Z1952,Z5886,Z1952,Z1952⟩,⟨(R u56 Z2882 56),(R Z6828 u68 68),(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3860,Z7513,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3895 u12 12) u76 76),(R Z7568 u28 28),(R u1 Z11 1)⟩,⟨Z1082,(R (R (R Z4899 u12 12) u76 76) u117 117),Z1082,Z1082⟩,⟨(R u7 Z1995 7),(R (R Z6004 u68 68) u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2954 121),(R Z6852 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4187 u84 84) u127 127),(R (R Z7741 u28 28) u99 99),(R Z269 u14 14)⟩,⟨Z1341,(R Z5224 u93 93),Z1341,Z1341⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z6312 u28 28),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨(R Z3232 u64 64),Z6988,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z618,Z4464,Z618,Z618⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5436,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2489,Z6588,Z2489,Z2489⟩,⟨Z3500,(R Z7183 u40 40),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4782 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,(R Z5662 u127 127),Z1818,Z1818⟩,⟨Z2686,(R (R Z6759 u40 40) u68 68),Z2686,Z2686⟩,⟨Z3715,(R Z7416 u99 99),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z3994 u12 12) u76 76) u93 93),(R Z7605 u99 99),(R u65 Z27 65)⟩,⟨Z1119,(R Z5097 u84 84),Z1119,Z1119⟩,⟨(R (R Z2081 u72 72) u120 120),Z6060,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u57 Z3020 57),(R (R Z6876 u40 40) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4256 u90 90),(R Z7764 u28 28),(R u7 Z316 7)⟩,⟨Z1379,Z5270,Z1379,Z1379⟩,⟨Z2313,Z6392,Z2313,Z2313⟩,⟨Z3326,Z7038,Z3326,Z3326⟩⟩,⟨⟨(R u78 Z692 78),Z4570,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1650,(R Z5499 u117 117),Z1650,Z1650⟩,⟨(R u57 Z2518 57),(R Z6673 u40 40),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,Z7212,Z3563,Z3563⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4805 u12 12) u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1866 u68 68) u99 99),Z5730,(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨Z2745,(R Z6789 u68 68),Z2745,Z2745⟩,⟨Z3760,(R Z7463 u40 40),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4024 u12 12) u76 76),Z7641,(R u1 Z45 1)⟩,⟨(R u7 Z1148 7),(R (R Z5134 u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,Z6180,Z2151,Z2151⟩,⟨Z3102,Z6895,Z3102,Z3102⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4312 u90 90) u127 127),(R Z7808 u40 40),(R u1 Z392 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5319 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2386 126),(R Z6455 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3375,(R Z7090 u40 40),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z719 7),Z4702,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1678 1),(R Z5535 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z6723 u68 68),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3609,(R Z7254 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R Z967 u84 84),(R (R (R Z4834 u12 12) u76 76) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1919,(R Z5828 u117 117),Z1919,Z1919⟩,⟨(R u56 Z2830 56),(R (R Z6808 u28 28) u68 68),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3826,Z7492,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4132 u84 84),Z7708,(R Z162 u12 12)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5173 u84 84),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u107 Z2219 107),Z6248,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6939 u99 99),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R Z4390 u93 93),Z7838,(R (R Z461 u12 12) u14 14)⟩,⟨Z1564,(R (R Z5399 u90 90) u117 117),Z1564,Z1564⟩,⟨(R u107 Z2434 107),Z6520,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3427,Z7148,Z3427,Z3427⟩⟩,⟨⟨Z758,(R (R (R Z4758 u12 12) u76 76) u84 84),Z758,Z758⟩,⟨Z1749,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1749,Z1749⟩,⟨Z2652,(R (R Z6743 u40 40) u68 68),Z2652,Z2652⟩,⟨Z3649,(R Z7284 u40 40),Z3649,Z3649⟩⟩,⟨⟨Z1025,(R (R Z4860 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1957,Z5930,Z1957,Z1957⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R Z6832 u68 68) u99 99),(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,⟨Z3864,(R Z7517 u40 40),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3923,Z7584,(R u1 Z15 1)⟩,⟨(R Z1100 u30 30),(R Z5065 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2012 71),(R (R Z6012 u40 40) u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2958 121),(R (R Z6858 u40 40) u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4198 u93 93),(R (R (R Z7749 u28 28) u40 40) u99 99),(R u78 Z291 78)⟩,⟨Z1359,Z5239,Z1359,Z1359⟩,⟨(R u107 Z2273 107),Z6328,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3303 126),(R Z6999 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z625,Z4494,Z625,Z625⟩,⟨Z1634,Z5443,Z1634,Z1634⟩,⟨Z2495,(R Z6612 u40 40),Z2495,Z2495⟩,⟨Z3512,(R Z7192 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4787 u12 12) u76 76) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1826,(R Z5689 u117 117),Z1826,Z1826⟩,⟨Z2700,(R Z6768 u68 68),Z2700,Z2700⟩,⟨Z3733,Z7436,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4002 u12 12) u76 76),(R (R Z7613 u40 40) u99 99),(R u65 Z31 65)⟩,⟨Z1125,(R (R Z5104 u84 84) u93 93),Z1125,Z1125⟩,⟨(R u57 Z2093 57),(R Z6076 u99 99),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3033 57),(R Z6883 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4272 u90 90),Z7773,(R u71 Z327 71)⟩,⟨Z1388,Z5285,Z1388,Z1388⟩,⟨(R Z2320 u46 46),(R Z6412 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3335,(R Z7046 u99 99),Z3335,Z3335⟩⟩,⟨⟨(R u78 Z699 78),Z4632,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1654,(R Z5509 u93 93),Z1654,Z1654⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6696,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3570,(R Z7222 u40 40),Z3570,Z3570⟩⟩,⟨⟨Z922,(R (R (R Z4812 u12 12) u76 76) u127 127),Z922,Z922⟩,⟨Z1871,(R Z5743 u117 117),Z1871,Z1871⟩,⟨(R u62 Z2781 62),(R Z6795 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3784,(R Z7470 u99 99),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4035 u12 12) u76 76) u117 117),Z7659,(R u65 Z69 65)⟩,⟨(R u56 Z1189 56),(R (R Z5144 u84 84) u117 117),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R Z2161 u46 46),(R Z6195 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3117,Z6899,Z3117,Z3117⟩⟩,⟨⟨(R u1 Z404 1),Z4322,(R (R Z7818 u40 40) u99 99),(R u1 Z404 1)⟩,⟨(R Z1469 u30 30),(R (R (R Z5336 u90 90) u93 93) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6468 u99 99),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3382,(R Z7100 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z725 7),(R Z4716 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R Z5544 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u114 Z2612 114) u122 122),(R Z6727 u68 68),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3614,(R Z7265 u99 99),Z3614,Z3614⟩⟩,⟨⟨Z973,(R (R Z4842 u12 12) u76 76),Z973,Z973⟩,⟨(R Z1923 u117 117),(R Z5843 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2839,(R (R Z6813 u40 40) u68 68),Z2839,Z2839⟩,⟨Z3833,Z7499,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4140 u84 84),(R Z7715 u99 99),(R Z166 u12 12)⟩,⟨Z1235,(R (R Z5186 u84 84) u127 127),Z1235,Z1235⟩,⟨(R u107 Z2228 107),Z6260,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3199 126),(R Z6954 u40 40),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4406 u93 93) u117 117),Z7851,(R (R Z490 u76 76) u90 90)⟩,⟨Z1574,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1574,Z1574⟩,⟨Z2454,Z6532,Z2454,Z2454⟩,⟨Z3443,(R Z7155 u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z787 78),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u114 Z1755 114),Z5596,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R Z2663 u99 99),(R Z6747 u68 68),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3661,Z7290,Z3661,Z3661⟩⟩,⟨⟨Z1044,(R (R Z4866 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1965,(R Z5956 u68 68),Z1965,Z1965⟩,⟨(R u57 Z2936 57),(R Z6837 u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3874,(R Z7522 u28 28),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z3980 u12 12) u76 76) u84 84),(R (R Z7590 u28 28) u99 99),(R u65 Z19 65)⟩,⟨Z1108,(R Z5071 u84 84),Z1108,Z1108⟩,⟨(R u71 Z2023 71),(R Z6028 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),(R (R (R Z6864 u40 40) u68 68) u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4203,(R (R Z7753 u28 28) u99 99),(R u7 Z304 7)⟩,⟨Z1368,Z5251,Z1368,Z1368⟩,⟨Z2280,Z6352,Z2280,Z2280⟩,⟨Z3318,(R (R Z7017 u40 40) u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z679 78),Z4528,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1639,(R Z5463 u127 127),Z1639,Z1639⟩,⟨Z2500,(R Z6632 u99 99),Z2500,Z2500⟩,⟨Z3522,Z7199,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4794 u12 12) u76 76) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1834,(R (R Z5704 u117 117) u127 127),Z1834,Z1834⟩,⟨Z2729,(R (R Z6774 u40 40) u68 68),Z2729,Z2729⟩,⟨Z3741,(R Z7445 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4010 u12 12) u76 76),(R Z7623 u40 40),(R u1 Z36 1)⟩,⟨(R u7 Z1132 7),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),Z6100,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6887,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4296 u90 90),(R Z7787 u40 40),(R u7 Z335 7)⟩,⟨Z1392,(R Z5294 u117 117),Z1392,Z1392⟩,⟨Z2342,Z6428,Z2342,Z2342⟩,⟨Z3351,(R Z7058 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z703 78),(R Z4646 u127 127),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1658,(R Z5519 u93 93),Z1658,Z1658⟩,⟨(R u114 Z2589 114),(R Z6714 u68 68),(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3579,Z7240,Z3579,Z3579⟩⟩,⟨⟨Z938,(R (R (R Z4819 u12 12) u76 76) u93 93),Z938,Z938⟩,⟨Z1885,(R Z5770 u117 117),Z1885,Z1885⟩,⟨(R u126 (R u114 Z2815 114) 126),(R (R Z6799 u68 68) u99 99),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,⟨Z3795,(R Z7479 u40 40),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4046 u12 12) u76 76) u127 127),(R Z7688 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u56 Z1195 56),(R (R Z5153 u84 84) u117 117),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2171,(R Z6208 u99 99),Z2171,Z2171⟩,⟨(R Z3121 u122 122),Z6906,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4356 u117 117),(R (R Z7824 u40 40) u99 99),(R u65 Z421 65)⟩,⟨(R u126 Z1541 126),(R Z5356 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2415,Z6484,Z2415,Z2415⟩,⟨Z3388,Z7122,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z740 71),(R Z4732 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1713,(R (R Z5562 u93 93) u117 117),Z1713,Z1713⟩,⟨Z2623,(R Z6734 u68 68),Z2623,Z2623⟩,⟨Z3620,Z7269,Z3620,Z3620⟩⟩,⟨⟨Z980,(R (R (R Z4848 u12 12) u76 76) u127 127),Z980,Z980⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5864 u117 117),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z6818 u68 68),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨Z3841,(R Z7505 u99 99),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4170 u84 84),Z7728,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1253 57),(R Z5195 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 (R Z2239 u99 99) 107),(R Z6276 u40 40),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨(R u126 Z3207 126),(R Z6961 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R Z4419 u93 93) u127 127),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1585,(R Z5420 u93 93),Z1585,Z1585⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R Z6551 u28 28) u40 40),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3469,Z7161,Z3469,Z3469⟩⟩,⟨⟨Z811,(R (R (R Z4770 u12 12) u76 76) u93 93),Z811,Z811⟩,⟨Z1760,(R Z5628 u117 117),Z1760,Z1760⟩,⟨(R u56 Z2671 56),(R Z6751 u68 68),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3671,Z7328,Z3671,Z3671⟩⟩,⟨⟨(R (R Z1070 u87 87) u93 93),(R (R Z4881 u12 12) u76 76),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z1971,(R Z5972 u68 68),Z1971,Z1971⟩,⟨(R u57 Z2940 57),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3878,(R Z7529 u28 28),Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,Z7562,(R u1 Z5 1)⟩,⟨Z1077,(R (R (R Z4888 u12 12) u76 76) u127 127),Z1077,Z1077⟩,⟨(R u7 Z1990 7),(R (R Z5992 u28 28) u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),(R (R Z6847 u28 28) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4183 u84 84),(R Z7737 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5218 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2254,Z6300,Z2254,Z2254⟩,⟨Z3229,Z6978,Z3229,Z3229⟩⟩,⟨⟨(R Z540 u76 76),(R Z4454 u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5430 u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2485,(R Z6576 u99 99),Z2485,Z2485⟩,⟨Z3489,Z7168,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4776 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1789 u43 43),(R Z5652 u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u56 Z2683 56),(R Z6756 u68 68),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3708,(R Z7406 u40 40),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z3988 u12 12) u76 76) u90 90),(R Z7595 u28 28),(R u65 Z24 65)⟩,⟨Z1115,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1115,Z1115⟩,⟨(R Z2078 u72 72),Z6048,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6870 u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z311 7),Z4248,(R (R Z7760 u28 28) u40 40),(R u7 Z311 7)⟩,⟨Z1374,Z5260,Z1374,Z1374⟩,⟨Z2306,Z6372,Z2306,Z2306⟩,⟨Z3323,(R Z7029 u40 40),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z686 78),Z4548,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1644,(R Z5487 u127 127),Z1644,Z1644⟩,⟨Z2505,Z6660,Z2505,Z2505⟩,⟨Z3546,(R Z7208 u99 99),Z3546,Z3546⟩⟩,⟨⟨(R Z887 u50 50),(R (R Z4801 u12 12) u76 76),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1856,(R Z5716 u127 127),Z1856,Z1856⟩,⟨Z2741,(R Z6785 u68 68),Z2741,Z2741⟩,⟨Z3757,(R Z7451 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4020 u12 12) u76 76),Z7637,(R u1 Z41 1)⟩,⟨(R u7 Z1143 7),(R (R Z5126 u84 84) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),Z6136,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6892,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4308 u90 90),(R Z7801 u99 99),(R u7 Z342 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5308 u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2380 126),Z6445,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3359,Z7079,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z713 7),(R Z4672 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1674 1),(R Z5527 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u114 Z2599 114),(R Z6720 u68 68),(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3596,(R (R Z7250 u28 28) u99 99),Z3596,Z3596⟩⟩,⟨⟨Z958,(R (R Z4827 u12 12) u76 76),Z958,Z958⟩,⟨Z1897,(R Z5788 u127 127),Z1897,Z1897⟩,⟨(R u56 Z2827 56),(R Z6805 u68 68),(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3808,Z7489,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4127 u84 84) u90 90),Z7702,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u56 Z1202 56),(R (R Z5168 u84 84) u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2185 u122 122),Z6236,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6913,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4370 u93 93),(R Z7830 u99 99),(R u65 Z431 65)⟩,⟨Z1555,(R (R Z5393 u90 90) u117 117),Z1555,Z1555⟩,⟨(R u107 Z2428 107),(R Z6508 u99 99),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3422,(R Z7135 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u114 Z1741 114),(R (R Z5577 u93 93) u117 117),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2643,(R Z6740 u68 68),Z2643,Z2643⟩,⟨Z3644,(R Z7276 u99 99),Z3644,Z3644⟩⟩,⟨⟨(R Z992 u28 28),(R (R (R Z4855 u12 12) u76 76) u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1953,Z5890,Z1953,Z1953⟩,⟨(R u56 Z2885 56),(R (R Z6829 u28 28) u68 68),(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3861,Z7514,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3903 u84 84),(R Z7578 u28 28),(R u1 Z12 1)⟩,⟨Z1083,(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),Z1083,Z1083⟩,⟨(R u7 Z1996 7),(R Z6008 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),(R Z6855 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z270,(R (R Z4188 u84 84) u127 127),(R (R Z7743 u28 28) u40 40),Z270⟩,⟨Z1352,(R Z5227 u93 93),Z1352,Z1352⟩,⟨(R u107 Z2269 107),Z6316,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3233 u64 64),Z6990,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4466 u127 127),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5439 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2490,Z6592,Z2490,Z2490⟩,⟨Z3501,Z7188,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4783 u12 12) u76 76) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1820,(R Z5668 u117 117),Z1820,Z1820⟩,⟨(R Z2690 u50 50),(R Z6760 u68 68),(R Z2690 u50 50),(R Z2690 u50 50)⟩,⟨Z3725,(R Z7418 u40 40),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z3995 u12 12) u76 76) u93 93),(R Z7607 u40 40),(R u65 Z28 65)⟩,⟨Z1121,(R (R Z5098 u84 84) u117 117),Z1121,Z1121⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6064 u28 28),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u57 Z3022 57),(R (R Z6877 u40 40) u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4260 u90 90) u93 93),(R Z7768 u28 28),(R u7 Z317 7)⟩,⟨Z1381,(R Z5273 u117 117),Z1381,Z1381⟩,⟨(R Z2316 u46 46),Z6400,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3328,Z7039,Z3328,Z3328⟩⟩,⟨⟨(R u78 Z693 78),Z4582,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1651,(R Z5502 u127 127),Z1651,Z1651⟩,⟨(R u57 Z2522 57),(R Z6680 u40 40),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3564,(R Z7217 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z917,(R (R Z4806 u12 12) u76 76),Z917,Z917⟩,⟨(R (R Z1867 u68 68) u99 99),(R Z5731 u127 127),(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨Z2772,(R Z6791 u68 68),Z2772,Z2772⟩,⟨Z3762,Z7464,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4030 u12 12) u76 76),(R Z7646 u28 28),(R u65 Z66 65)⟩,⟨(R u7 Z1149 7),(R Z5138 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2157 u46 46),Z6184,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3107,(R Z6896 u40 40),Z3107,Z3107⟩⟩,⟨⟨(R u1 Z398 1),(R Z4316 u93 93),(R Z7809 u40 40),(R u1 Z398 1)⟩,⟨Z1458,(R Z5320 u90 90),Z1458,Z1458⟩,⟨(R u126 Z2388 126),(R Z6456 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3376,Z7092,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z720 7),Z4704,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),(R Z5537 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u114 Z2608 114) u122 122),(R (R Z6724 u68 68) u99 99),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3610,(R Z7255 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R Z4836 u12 12) u76 76),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R Z1920 u117 117),(R Z5831 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u56 Z2833 56),(R Z6810 u68 68),(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3827,(R Z7494 u99 99),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4136 u84 84) u93 93),Z7709,(R Z163 u12 12)⟩,⟨(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R Z5174 u84 84) u117 117),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120)⟩,⟨(R u107 Z2221 107),Z6252,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3195 126),(R Z6941 u40 40),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z4392 u93 93),(R Z7843 u40 40),(R (R Z462 u12 12) u14 14)⟩,⟨Z1566,(R Z5401 u90 90),Z1566,Z1566⟩,⟨(R u107 Z2438 107),Z6524,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3428,Z7149,Z3428,Z3428⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R (R (R Z4760 u12 12) u76 76) u84 84),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R u114 Z1750 114),(R (R Z5586 u93 93) u127 127),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R Z2660 u99 99),(R Z6744 u68 68),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3651,(R Z7285 u40 40),Z3651,Z3651⟩⟩,⟨⟨Z1027,(R (R Z4861 u12 12) u76 76),Z1027,Z1027⟩,⟨Z1961,(R Z5934 u40 40),Z1961,Z1961⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),(R Z6833 u68 68),(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,⟨Z3866,Z7518,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3966,Z7586,(R u1 Z16 1)⟩,⟨(R Z1101 u30 30),(R Z5066 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2013 71),(R Z6016 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2959 121),(R Z6859 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z292,(R Z4200 u93 93),(R (R Z7750 u28 28) u99 99),Z292⟩,⟨Z1361,(R Z5243 u117 117),Z1361,Z1361⟩,⟨(R u107 Z2274 107),(R Z6332 u40 40),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3306 126),(R Z7009 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u78 Z629 78),Z4496,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1635,(R Z5450 u117 117),Z1635,Z1635⟩,⟨Z2497,Z6616,Z2497,Z2497⟩,⟨Z3517,Z7194,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4788 u12 12) u76 76) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1827,(R Z5692 u127 127),Z1827,Z1827⟩,⟨(R u114 Z2706 114),(R Z6770 u68 68),(R u114 Z2706 114),(R u114 Z2706 114)⟩,⟨Z3735,(R Z7437 u99 99),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4004 u12 12) u76 76),(R Z7614 u99 99),(R u65 Z32 65)⟩,⟨Z1126,(R (R Z5107 u84 84) u93 93),Z1126,Z1126⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6080,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3046 121),Z6884,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4284 u90 90),(R (R Z7777 u40 40) u99 99),(R u71 Z329 71)⟩,⟨Z1389,Z5287,Z1389,Z1389⟩,⟨Z2332,Z6416,Z2332,Z2332⟩,⟨Z3337,(R Z7048 u40 40),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z700 78),(R Z4636 u117 117),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1655,(R Z5510 u93 93),Z1655,Z1655⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6700,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3572,Z7223,Z3572,Z3572⟩⟩,⟨⟨Z926,(R (R (R Z4814 u12 12) u76 76) u93 93),Z926,Z926⟩,⟨Z1874,(R Z5748 u117 117),Z1874,Z1874⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z6796 u28 28) u68 68),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3786,(R Z7472 u99 99),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4036 u12 12) u76 76) u117 117),Z7663,(R u65 Z70 65)⟩,⟨(R u56 Z1191 56),(R Z5146 u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2164,(R Z6196 u28 28),Z2164,Z2164⟩,⟨(R Z3118 u122 122),Z6900,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u1 Z405 1),Z4344,(R Z7819 u99 99),(R u1 Z405 1)⟩,⟨(R Z1470 u30 30),(R Z5341 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6472,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3384,(R Z7102 u40 40),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4719 u117 117) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),(R Z5546 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,(R Z6731 u68 68),Z2613,Z2613⟩,⟨Z3615,Z7266,Z3615,Z3615⟩⟩,⟨⟨Z974,(R (R Z4844 u12 12) u76 76),Z974,Z974⟩,⟨Z1924,(R Z5846 u127 127),Z1924,Z1924⟩,⟨Z2842,(R Z6814 u68 68),Z2842,Z2842⟩,⟨Z3835,Z7500,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z194,(R Z4142 u84 84),(R Z7716 u99 99),Z194⟩,⟨(R u57 Z1239 57),(R (R Z5188 u84 84) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 (R Z2236 u99 99) 107),Z6264,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨(R u126 Z3201 126),Z6955,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z493,(R (R Z4407 u93 93) u117 117),Z493,Z493⟩,⟨Z1577,(R (R Z5417 u90 90) u127 127),Z1577,Z1577⟩,⟨Z2461,(R Z6536 u28 28),Z2461,Z2461⟩,⟨Z3445,(R Z7156 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z788 78),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1756,Z5610,Z1756,Z1756⟩,⟨(R Z2664 u99 99),(R Z6748 u68 68),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3663,Z7308,Z3663,Z3663⟩⟩,⟨⟨Z1046,(R (R (R Z4867 u12 12) u76 76) u127 127),Z1046,Z1046⟩,⟨Z1966,(R Z5960 u68 68),Z1966,Z1966⟩,⟨(R u57 Z2937 57),(R Z6838 u68 68),(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨Z3875,(R Z7523 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3982 u12 12) u76 76),(R Z7591 u28 28),(R u65 Z20 65)⟩,⟨Z1109,(R (R Z5072 u84 84) u127 127),Z1109,Z1109⟩,⟨(R Z2024 u99 99),Z6032,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2963 121),(R (R Z6865 u68 68) u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4221,(R (R Z7754 u28 28) u40 40),(R u7 Z305 7)⟩,⟨Z1369,(R Z5254 u117 117),Z1369,Z1369⟩,⟨Z2282,Z6356,Z2282,Z2282⟩,⟨Z3319,(R Z7018 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z680 78),Z4534,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1640,Z5465,Z1640,Z1640⟩,⟨Z2501,(R (R Z6636 u40 40) u99 99),Z2501,Z2501⟩,⟨Z3524,Z7200,Z3524,Z3524⟩⟩,⟨⟨Z859,(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),Z859,Z859⟩,⟨Z1838,(R Z5707 u127 127),Z1838,Z1838⟩,⟨Z2732,(R Z6779 u68 68),Z2732,Z2732⟩,⟨Z3750,(R (R Z7446 u28 28) u99 99),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4011 u12 12) u76 76),(R Z7625 u40 40),(R u1 Z37 1)⟩,⟨(R u7 Z1135 7),(R (R Z5113 u84 84) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6104,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3059 121),Z6888,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4299 u90 90) u117 117),Z7792,(R u7 Z336 7)⟩,⟨Z1393,Z5296,Z1393,Z1393⟩,⟨Z2344,(R Z6432 u40 40),Z2344,Z2344⟩,⟨Z3352,(R Z7063 u40 40),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z704 78),(R Z4648 u127 127),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1659,(R (R Z5520 u93 93) u127 127),Z1659,Z1659⟩,⟨(R u114 Z2590 114),(R Z6716 u68 68),(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3589,(R Z7243 u40 40),Z3589,Z3589⟩⟩,⟨⟨Z940,(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),Z940,Z940⟩,⟨Z1888,(R Z5773 u127 127),Z1888,Z1888⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z6800 u68 68),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,⟨Z3801,(R Z7481 u40 40),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4047 u12 12) u76 76) u127 127),(R Z7689 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u56 Z1197 56),(R Z5155 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2173,Z6212,Z2173,Z2173⟩,⟨Z3124,Z6909,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z422 65),Z4362,(R (R Z7825 u40 40) u99 99),(R u65 Z422 65)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5362 u90 90) u127 127),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2417,Z6488,Z2417,Z2417⟩,⟨Z3390,(R Z7123 u40 40),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1723,(R Z5564 u93 93),Z1723,Z1723⟩,⟨Z2629,(R Z6735 u68 68),Z2629,Z2629⟩,⟨Z3632,Z7270,Z3632,Z3632⟩⟩,⟨⟨Z982,(R (R Z4849 u12 12) u76 76),Z982,Z982⟩,⟨(R Z1949 u46 46),(R Z5868 u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z6820 u68 68),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3854,Z7508,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4171 u84 84),Z7732,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1276 121),(R Z5196 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 (R Z2240 u99 99) 107),Z6284,(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨(R u126 Z3208 126),(R Z6964 u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4422,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5421 u93 93),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R (R Z2479 u40 40) u64 64),(R (R Z6552 u28 28) u40 40),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3470,(R Z7163 u40 40),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4771 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1768,(R Z5631 u127 127),Z1768,Z1768⟩,⟨(R u56 Z2672 56),(R Z6752 u68 68),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3672,(R Z7360 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z4882 u12 12) u76 76) u127 127),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z1974,(R Z5976 u68 68),Z1974,Z1974⟩,⟨(R u57 Z2941 57),(R (R (R Z6843 u28 28) u40 40) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3879,(R (R Z7547 u40 40) u99 99),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3885,Z7563,(R u1 Z6 1)⟩,⟨Z1079,(R (R Z4896 u12 12) u76 76),Z1079,Z1079⟩,⟨(R u7 Z1992 7),(R Z5996 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),(R (R Z6849 u68 68) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z247,(R Z4184 u84 84),(R Z7739 u28 28),Z247⟩,⟨(R Z1312 u28 28),(R Z5221 u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2256,Z6304,Z2256,Z2256⟩,⟨Z3230,Z6980,Z3230,Z3230⟩⟩,⟨⟨Z599,(R Z4455 u117 117),Z599,Z599⟩,⟨Z1606,Z5432,Z1606,Z1606⟩,⟨Z2487,Z6580,Z2487,Z2487⟩,⟨Z3495,Z7170,Z3495,Z3495⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4777 u12 12) u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1790 u43 43),Z5656,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u56 Z2684 56),(R (R Z6757 u68 68) u99 99),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3710,(R Z7413 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3990 u12 12) u76 76),(R Z7596 u28 28),(R u65 Z25 65)⟩,⟨Z1116,(R (R Z5088 u84 84) u93 93),Z1116,Z1116⟩,⟨(R (R Z2079 u72 72) u120 120),Z6052,(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨Z3018,(R (R Z6874 u40 40) u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z314 7),(R Z4250 u127 127),(R (R Z7761 u28 28) u40 40),(R u7 Z314 7)⟩,⟨Z1375,(R Z5264 u117 117),Z1375,Z1375⟩,⟨Z2308,(R Z6376 u99 99),Z2308,Z2308⟩,⟨Z3324,Z7031,Z3324,Z3324⟩⟩,⟨⟨(R u78 Z689 78),(R Z4551 u127 127),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1646,Z5489,Z1646,Z1646⟩,⟨Z2506,Z6664,Z2506,Z2506⟩,⟨Z3548,(R Z7210 u40 40),Z3548,Z3548⟩⟩,⟨⟨(R u114 Z897 114),(R (R Z4802 u12 12) u76 76),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1858,Z5727,Z1858,Z1858⟩,⟨Z2743,(R (R Z6786 u68 68) u99 99),Z2743,Z2743⟩,⟨Z3758,(R Z7454 u99 99),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4022 u12 12) u76 76),(R Z7638 u40 40),(R u1 Z42 1)⟩,⟨(R u7 Z1145 7),(R Z5128 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,Z6172,Z2136,Z2136⟩,⟨(R (R Z3094 u28 28) u64 64),Z6893,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4310 u90 90) u127 127),(R Z7803 u40 40),Z387⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5309 u117 117) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2382 126),Z6448,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3372,Z7082,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z714 7),(R Z4694 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1675 1),(R Z5530 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u114 Z2602 114),(R (R Z6721 u28 28) u68 68),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3606,(R (R Z7252 u28 28) u40 40),Z3606,Z3606⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z4828 u12 12) u76 76),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1902,Z5818,Z1902,Z1902⟩,⟨(R u56 Z2828 56),(R Z6806 u68 68),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3809,Z7490,Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4128 u84 84) u90 90),(R Z7705 u99 99),Z157⟩,⟨Z1203,(R Z5170 u84 84),Z1203,Z1203⟩,⟨(R Z2187 u122 122),Z6240,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6914,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z436,(R Z4371 u93 93),(R Z7834 u40 40),Z436⟩,⟨Z1557,(R Z5395 u90 90),Z1557,Z1557⟩,⟨Z2429,Z6512,Z2429,Z2429⟩,⟨Z3424,(R Z7145 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u114 Z1744 114),(R (R Z5580 u93 93) u127 127),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2646,(R (R Z6741 u68 68) u99 99),Z2646,Z2646⟩,⟨Z3645,(R Z7278 u40 40),Z3645,Z3645⟩⟩,⟨⟨(R Z994 u28 28),(R (R Z4857 u12 12) u76 76),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1954,Z5902,Z1954,Z1954⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z6830 u68 68),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,⟨Z3862,(R Z7515 u99 99),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3907,(R Z7581 u99 99),(R u1 Z13 1)⟩,⟨Z1088,(R (R (R Z4903 u12 12) u76 76) u127 127),Z1088,Z1088⟩,⟨(R u7 Z1997 7),(R (R Z6009 u40 40) u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),(R (R Z6856 u68 68) u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4191 u90 90),(R Z7744 u28 28),(R Z271 u14 14)⟩,⟨Z1355,(R (R Z5231 u93 93) u117 117),Z1355,Z1355⟩,⟨(R u107 Z2270 107),Z6320,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3234 u64 64),(R (R Z6994 u28 28) u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4467 u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5441,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2491,Z6596,Z2491,Z2491⟩,⟨Z3503,Z7189,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1821,(R Z5671 u127 127),Z1821,Z1821⟩,⟨(R u114 Z2694 114),(R Z6761 u68 68),(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3727,Z7419,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z3996 u12 12) u76 76) u93 93),Z7608,(R u65 Z29 65)⟩,⟨Z1123,(R Z5100 u84 84),Z1123,Z1123⟩,⟨Z2083,Z6068,Z2083,Z2083⟩,⟨(R u57 Z3029 57),(R Z6879 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4262 u90 90),(R Z7769 u99 99),(R u71 Z324 71)⟩,⟨Z1384,Z5275,Z1384,Z1384⟩,⟨(R Z2318 u46 46),Z6404,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3331,Z7040,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z695 78),Z4584,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1652,(R (R Z5505 u117 117) u127 127),Z1652,Z1652⟩,⟨(R Z2530 u50 50),(R Z6683 u40 40),(R Z2530 u50 50),(R Z2530 u50 50)⟩,⟨Z3566,Z7219,Z3566,Z3566⟩⟩,⟨⟨Z918,(R (R (R Z4809 u12 12) u76 76) u117 117),Z918,Z918⟩,⟨(R (R Z1868 u68 68) u99 99),(R Z5734 u117 117),(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6793 u68 68),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3763,Z7465,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4031 u12 12) u76 76),(R Z7650 u28 28),(R u65 Z67 65)⟩,⟨Z1182,(R Z5140 u84 84),Z1182,Z1182⟩,⟨(R Z2159 u46 46),Z6188,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3115,Z6897,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z401 1),Z4318,(R Z7810 u40 40),(R u1 Z401 1)⟩,⟨Z1461,(R (R Z5323 u90 90) u117 117),Z1461,Z1461⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6460,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3378,Z7096,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z722 7),(R Z4708 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),(R (R Z5538 u93 93) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z6725 u68 68),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3611,(R Z7258 u99 99),Z3611,Z3611⟩⟩,⟨⟨(R Z969 u87 87),(R (R (R Z4837 u12 12) u76 76) u127 127),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1921 u117 117),(R Z5833 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2836,(R (R Z6811 u68 68) u99 99),Z2836,Z2836⟩,⟨Z3829,(R Z7496 u40 40),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z164,(R Z4138 u84 84),(R (R Z7713 u40 40) u99 99),Z164⟩,⟨(R (R (R Z1232 u72 72) u87 87) u120 120),(R Z5176 u84 84),(R (R (R Z1232 u72 72) u87 87) u120 120),(R (R (R Z1232 u72 72) u87 87) u120 120)⟩,⟨(R u107 Z2222 107),(R Z6255 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3197 126),Z6942,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4402 u93 93),(R Z7844 u40 40),(R u78 Z473 78)⟩,⟨Z1568,(R (R Z5402 u90 90) u127 127),Z1568,Z1568⟩,⟨(R u107 Z2440 107),Z6525,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3430,(R (R Z7153 u40 40) u99 99),Z3430,Z3430⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R (R (R Z4761 u12 12) u76 76) u84 84),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R u114 Z1752 114),Z5588,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2661,(R Z6745 u68 68),Z2661,Z2661⟩,⟨Z3656,Z7287,Z3656,Z3656⟩⟩,⟨⟨Z1032,(R (R Z4863 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1962,Z5942,Z1962,Z1962⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R Z6834 u40 40) u68 68),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,⟨Z3868,Z7520,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3978 u12 12) u76 76) u84 84),(R Z7588 u28 28),(R u1 Z17 1)⟩,⟨Z1103,(R Z5068 u84 84),Z1103,Z1103⟩,⟨(R u71 Z2018 71),(R Z6020 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2960 121),(R Z6862 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u78 Z293 78),Z4201,(R (R Z7751 u28 28) u99 99),(R u78 Z293 78)⟩,⟨(R Z1363 u28 28),(R Z5246 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2276 107),Z6340,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7012,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4500 u117 117),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1637,Z5456,Z1637,Z1637⟩,⟨Z2498,Z6620,Z2498,Z2498⟩,⟨Z3519,(R Z7195 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4789 u12 12) u76 76) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1828,(R Z5698 u117 117),Z1828,Z1828⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6772 u68 68) u99 99),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3738,(R Z7439 u40 40),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4006 u12 12) u76 76),(R Z7615 u99 99),(R u65 Z33 65)⟩,⟨Z1127,(R (R Z5108 u84 84) u93 93),Z1127,Z1127⟩,⟨(R u121 Z2115 121),(R Z6084 u40 40),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6885,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4288 u90 90),(R Z7778 u99 99),(R u71 Z331 71)⟩,⟨Z1390,(R Z5288 u117 117),Z1390,Z1390⟩,⟨Z2336,Z6420,Z2336,Z2336⟩,⟨Z3339,Z7050,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z701 78),Z4643,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1656,(R Z5513 u93 93),Z1656,Z1656⟩,⟨(R u121 Z2547 121),Z6708,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3574,Z7224,Z3574,Z3574⟩⟩,⟨⟨Z928,(R (R (R Z4815 u12 12) u76 76) u93 93),Z928,Z928⟩,⟨Z1876,(R (R Z5749 u117 117) u127 127),Z1876,Z1876⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6797 u68 68),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3787,(R Z7474 u40 40),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4042 u12 12) u76 76),(R (R Z7668 u40 40) u99 99),(R u65 Z71 65)⟩,⟨Z1193,(R Z5149 u84 84),Z1193,Z1193⟩,⟨Z2166,Z6200,Z2166,Z2166⟩,⟨(R Z3119 u122 122),Z6902,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u65 Z415 65),Z4350,(R Z7821 u99 99),(R u65 Z415 65)⟩,⟨(R Z1471 u30 30),(R Z5345 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2401,(R Z6476 u40 40),Z2401,Z2401⟩,⟨Z3385,Z7104,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z736 71),(R Z4730 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1706 u99 99),(R (R Z5547 u93 93) u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2619,(R Z6732 u68 68),Z2619,Z2619⟩,⟨Z3616,(R Z7267 u40 40),Z3616,Z3616⟩⟩,⟨⟨Z976,(R (R (R Z4845 u12 12) u76 76) u117 117),Z976,Z976⟩,⟨Z1931,(R Z5848 u117 117),Z1931,Z1931⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6816 u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3839,Z7501,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4144 u84 84),(R Z7723 u40 40),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 (R Z2237 u99 99) 107),(R Z6268 u99 99),(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨(R u126 Z3202 126),Z6957,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4408 u93 93) u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1578,(R Z5418 u93 93),Z1578,Z1578⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z6544 u28 28) u99 99),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3446,(R Z7158 u40 40),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z800 78),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u114 Z1757 114),Z5615,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R Z2665 u99 99),(R Z6749 u68 68),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3665,Z7309,Z3665,Z3665⟩⟩,⟨⟨Z1047,(R (R Z4878 u12 12) u76 76),Z1047,Z1047⟩,⟨Z1968,(R Z5964 u68 68),Z1968,Z1968⟩,⟨(R u57 Z2938 57),(R (R Z6839 u28 28) u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3876,(R (R Z7524 u28 28) u99 99),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3983 u12 12) u76 76),(R (R Z7592 u28 28) u40 40),(R u65 Z21 65)⟩,⟨Z1110,(R (R Z5076 u84 84) u90 90),Z1110,Z1110⟩,⟨Z2058,Z6036,Z2058,Z2058⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z6866 u68 68) u99 99),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4238 u117 117),(R Z7755 u28 28),(R u7 Z306 7)⟩,⟨Z1370,Z5256,Z1370,Z1370⟩,⟨Z2285,Z6360,Z2285,Z2285⟩,⟨Z3320,(R Z7019 u99 99),Z3320,Z3320⟩⟩,⟨⟨(R u78 Z681 78),Z4536,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1641,Z5468,Z1641,Z1641⟩,⟨Z2502,(R Z6644 u99 99),Z2502,Z2502⟩,⟨Z3527,Z7202,Z3527,Z3527⟩⟩,⟨⟨Z864,(R (R (R Z4797 u12 12) u76 76) u90 90),Z864,Z864⟩,⟨(R Z1839 u40 40),Z5709,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2735,(R Z6780 u68 68),Z2735,Z2735⟩,⟨Z3752,(R (R Z7448 u28 28) u40 40),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4012 u12 12) u76 76),Z7627,(R u1 Z38 1)⟩,⟨(R u7 Z1137 7),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6108,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6889,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4300 u90 90) u117 117),(R (R Z7798 u40 40) u99 99),(R u7 Z337 7)⟩,⟨Z1427,(R Z5297 u127 127),Z1427,Z1427⟩,⟨Z2345,Z6436,Z2345,Z2345⟩,⟨Z3353,Z7065,Z3353,Z3353⟩⟩,⟨⟨Z705,Z4656,Z705,Z705⟩,⟨(R u1 Z1663 1),(R Z5521 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u114 Z2592 114),(R Z6717 u68 68),(R u114 Z2592 114),(R u114 Z2592 114)⟩,⟨Z3591,Z7244,Z3591,Z3591⟩⟩,⟨⟨Z941,(R (R (R Z4824 u12 12) u76 76) u93 93),Z941,Z941⟩,⟨Z1893,(R Z5779 u117 117),Z1893,Z1893⟩,⟨(R u126 Z2818 126),(R (R Z6801 u40 40) u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3803,Z7483,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4122 u84 84),(R (R Z7692 u28 28) u40 40),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1199,(R (R Z5156 u84 84) u127 127),Z1199,Z1199⟩,⟨Z2177,(R Z6216 u40 40),Z2177,Z2177⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6910 u99 99),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4364,(R (R Z7826 u40 40) u99 99),(R u65 Z424 65)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5365 u90 90),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2423 u43 43),Z6492,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3412,Z7126,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1734,(R (R Z5565 u93 93) u127 127),Z1734,Z1734⟩,⟨Z2632,(R Z6737 u68 68),Z2632,Z2632⟩,⟨Z3633,(R (R Z7273 u40 40) u99 99),Z3633,Z3633⟩⟩,⟨⟨Z983,(R (R Z4851 u12 12) u76 76),Z983,Z983⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R Z5871 u117 117) u127 127),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R Z6822 u68 68) u99 99),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨Z3858,Z7510,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4172 u84 84),(R Z7733 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5201 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6288,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R u126 Z3209 126),(R Z6966 u40 40),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z531,Z4427,Z531,Z531⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5423 u93 93),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6560 u28 28),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3471,(R Z7164 u40 40),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4772 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1771,Z5636,Z1771,Z1771⟩,⟨(R u56 Z2673 56),(R Z6753 u68 68),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3675,Z7393,Z3675,Z3675⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z4884 u12 12) u76 76),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1975,(R Z5980 u68 68),Z1975,Z1975⟩,⟨(R u57 Z2943 57),(R (R Z6844 u28 28) u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3880,(R Z7548 u99 99),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3886,Z7566,(R u1 Z7 1)⟩,⟨Z1080,(R (R (R Z4897 u12 12) u76 76) u127 127),Z1080,Z1080⟩,⟨(R u7 Z1993 7),(R Z6000 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2948 57),(R Z6850 u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4186 u84 84) u127 127),(R Z7740 u28 28),(R Z268 u14 14)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5222 u93 93),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2259,Z6308,Z2259,Z2259⟩,⟨Z3231,(R Z6985 u99 99),Z3231,Z3231⟩⟩,⟨⟨Z615,Z4462,Z615,Z615⟩,⟨Z1614,Z5435,Z1614,Z1614⟩,⟨Z2488,(R Z6584 u40 40),Z2488,Z2488⟩,⟨Z3498,Z7180,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z4780 u12 12) u76 76) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1791 u43 43),(R Z5659 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u56 Z2685 56),(R Z6758 u68 68),(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3713,Z7415,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3992 u12 12) u76 76),Z7601,(R u65 Z26 65)⟩,⟨Z1118,(R Z5090 u84 84),Z1118,Z1118⟩,⟨(R (R Z2080 u72 72) u120 120),Z6056,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u57 Z3019 57),(R (R Z6875 u40 40) u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4251 u127 127),(R (R Z7762 u28 28) u40 40),(R u7 Z315 7)⟩,⟨Z1376,(R Z5267 u127 127),Z1376,Z1376⟩,⟨Z2310,Z6380,Z2310,Z2310⟩,⟨Z3325,Z7032,Z3325,Z3325⟩⟩,⟨⟨(R u78 Z690 78),Z4562,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1649,(R Z5493 u127 127),Z1649,Z1649⟩,⟨Z2507,Z6672,Z2507,Z2507⟩,⟨Z3550,Z7211,Z3550,Z3550⟩⟩,⟨⟨(R u114 Z909 114),(R (R Z4803 u12 12) u76 76),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1861,(R Z5728 u117 117),Z1861,Z1861⟩,⟨Z2744,(R (R Z6788 u40 40) u68 68),Z2744,Z2744⟩,⟨Z3759,(R Z7461 u99 99),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4023 u12 12) u76 76),Z7639,(R u1 Z44 1)⟩,⟨(R u7 Z1146 7),(R Z5133 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2145,Z6176,Z2145,Z2145⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6894 u99 99),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4311 u90 90) u127 127),Z7804,(R u1 Z389 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5315 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6452,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3373,Z7084,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z716 7),(R Z4696 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1677 1),(R Z5534 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u114 Z2605 114),(R Z6722 u68 68),(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3608,(R Z7253 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z4830 u12 12) u76 76),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1908,(R Z5819 u117 117),Z1908,Z1908⟩,⟨(R u56 Z2829 56),(R Z6807 u68 68),(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3823,(R Z7491 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z160,(R Z4130 u84 84),(R Z7707 u40 40),Z160⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R Z5171 u84 84) u127 127),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨(R Z2188 u122 122),Z6244,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u62 Z3181 62),Z6918,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z440,(R Z4379 u93 93),Z7837,Z440⟩,⟨Z1560,(R Z5398 u90 90),Z1560,Z1560⟩,⟨(R u107 Z2432 107),(R Z6516 u40 40),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3425,(R Z7147 u40 40),Z3425,Z3425⟩⟩,⟨⟨Z754,(R (R (R Z4757 u12 12) u76 76) u84 84),Z754,Z754⟩,⟨(R u114 Z1746 114),(R (R Z5582 u93 93) u117 117),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2648,(R Z6742 u68 68),Z2648,Z2648⟩,⟨Z3647,(R Z7283 u40 40),Z3647,Z3647⟩⟩,⟨⟨Z1023,(R (R (R Z4858 u12 12) u76 76) u127 127),Z1023,Z1023⟩,⟨Z1955,Z5918,Z1955,Z1955⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6831 u68 68),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨Z3863,Z7516,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3915,(R Z7583 u40 40),(R u1 Z14 1)⟩,⟨(R Z1098 u30 30),(R Z5062 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2007 71),(R (R Z6011 u40 40) u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2957 121),(R Z6857 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4192 u90 90),(R Z7746 u28 28),(R u78 Z290 78)⟩,⟨Z1358,(R (R Z5234 u93 93) u127 127),Z1358,Z1358⟩,⟨(R u107 Z2271 107),(R Z6324 u99 99),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3302 126),(R (R Z6996 u28 28) u40 40),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z623 u14 14),Z4472,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1633,(R Z5442 u127 127),Z1633,Z1633⟩,⟨Z2493,Z6600,Z2493,Z2493⟩,⟨Z3505,Z7191,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4786 u12 12) u76 76) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,Z5680,Z1822,Z1822⟩,⟨(R u114 Z2695 114),(R Z6762 u68 68),(R u114 Z2695 114),(R u114 Z2695 114)⟩,⟨Z3729,Z7421,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3998 u12 12) u76 76),Z7609,(R u65 Z30 65)⟩,⟨Z1124,(R (R Z5102 u84 84) u93 93),Z1124,Z1124⟩,⟨(R u57 Z2089 57),Z6072,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3031 57),(R Z6880 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4263 u90 90),Z7772,(R u71 Z326 71)⟩,⟨Z1386,(R Z5276 u127 127),Z1386,Z1386⟩,⟨(R Z2319 u46 46),Z6408,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3333,Z7042,Z3333,Z3333⟩⟩,⟨⟨(R u78 Z696 78),Z4624,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1653,(R Z5508 u127 127),Z1653,Z1653⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z6688 u40 40),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3568,(R Z7220 u99 99),Z3568,Z3568⟩⟩,⟨⟨Z919,(R (R Z4811 u12 12) u76 76),Z919,Z919⟩,⟨(R (R Z1869 u68 68) u99 99),(R Z5737 u127 127),(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨(R u62 Z2780 62),(R Z6794 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3769,(R (R Z7469 u40 40) u99 99),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4034 u12 12) u76 76) u117 117),(R Z7651 u28 28),(R u65 Z68 65)⟩,⟨Z1187,(R Z5141 u84 84),Z1187,Z1187⟩,⟨Z2160,Z6192,Z2160,Z2160⟩,⟨Z3116,Z6898,Z3116,Z3116⟩⟩,⟨⟨(R u1 Z402 1),Z4319,Z7812,(R u1 Z402 1)⟩,⟨Z1464,(R (R Z5326 u90 90) u127 127),Z1464,Z1464⟩,⟨(R u126 Z2391 126),Z6464,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3380,(R Z7097 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z723 7),(R Z4715 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),(R (R Z5541 u93 93) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u114 Z2611 114) u122 122),(R (R Z6726 u40 40) u68 68),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3613,Z7262,Z3613,Z3613⟩⟩,⟨⟨Z971,(R (R Z4839 u12 12) u76 76),Z971,Z971⟩,⟨(R Z1922 u117 117),(R (R Z5834 u117 117) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2838,(R Z6812 u68 68),Z2838,Z2838⟩,⟨Z3830,Z7497,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4139 u84 84),(R Z7714 u99 99),(R Z165 u12 12)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R (R Z5183 u84 84) u117 117),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120)⟩,⟨(R u107 Z2225 107),(R Z6256 u28 28),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u126 Z3198 126),Z6948,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4405 u93 93) u117 117),Z7849,(R u78 Z484 78)⟩,⟨Z1569,(R (R Z5413 u90 90) u117 117),Z1569,Z1569⟩,⟨(R Z2451 u127 127),Z6528,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3441,(R Z7154 u99 99),Z3441,Z3441⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4763 u12 12) u76 76) u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u114 Z1754 114),Z5591,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R Z2662 u99 99),(R Z6746 u68 68),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3658,Z7288,Z3658,Z3658⟩⟩,⟨⟨Z1038,(R (R (R Z4864 u12 12) u76 76) u117 117),Z1038,Z1038⟩,⟨Z1963,Z5950,Z1963,Z1963⟩,⟨(R u57 Z2935 57),(R Z6835 u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3873,Z7521,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z3979 u12 12) u76 76) u84 84),(R Z7589 u28 28),(R u1 Z18 1)⟩,⟨Z1105,(R (R Z5069 u84 84) u117 117),Z1105,Z1105⟩,⟨(R u71 Z2019 71),(R Z6024 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),(R (R Z6863 u68 68) u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z296 u72 72),Z4202,(R (R Z7752 u28 28) u99 99),(R Z296 u72 72)⟩,⟨(R Z1364 u28 28),Z5248,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2279,Z6348,Z2279,Z2279⟩,⟨Z3317,(R Z7016 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R Z651 u93 93),(R Z4510 u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1638,(R Z5460 u117 117),Z1638,Z1638⟩,⟨Z2499,Z6628,Z2499,Z2499⟩,⟨Z3521,(R Z7197 u40 40),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1833,(R Z5701 u127 127),Z1833,Z1833⟩,⟨Z2723,(R Z6773 u68 68),Z2723,Z2723⟩,⟨Z3739,Z7440,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4008 u12 12) u76 76),(R Z7616 u99 99),(R u65 Z34 65)⟩,⟨Z1128,(R (R Z5110 u84 84) u93 93),Z1128,Z1128⟩,⟨(R u121 Z2117 121),Z6092,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),Z6886,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u87 87),(R Z4294 u90 90),(R Z7780 u99 99),(R (R (R u71 Z333 71) u72 72) u87 87)⟩,⟨Z1391,Z5290,Z1391,Z1391⟩,⟨Z2339,(R Z6424 u99 99),Z2339,Z2339⟩,⟨Z3341,Z7051,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z702 78),Z4644,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1657,(R (R Z5517 u93 93) u117 117),Z1657,Z1657⟩,⟨(R u121 Z2548 121),(R Z6713 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3575,(R Z7238 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z930,(R (R (R Z4818 u12 12) u76 76) u93 93),Z930,Z930⟩,⟨Z1879,(R Z5764 u117 117),Z1879,Z1879⟩,⟨(R u62 Z2792 62),(R Z6798 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3789,Z7477,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4044 u12 12) u76 76),Z7683,Z88⟩,⟨Z1194,(R Z5152 u84 84),Z1194,Z1194⟩,⟨Z2167,Z6204,Z2167,Z2167⟩,⟨(R Z3120 u122 122),Z6904,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u65 Z418 65),Z4352,(R (R Z7823 u40 40) u99 99),(R u65 Z418 65)⟩,⟨(R Z1472 u30 30),(R (R Z5348 u90 90) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2404,Z6480,Z2404,Z2404⟩,⟨Z3386,Z7105,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z739 71),(R Z4731 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,(R Z5561 u93 93),Z1712,Z1712⟩,⟨Z2620,(R Z6733 u68 68),Z2620,Z2620⟩,⟨Z3619,Z7268,Z3619,Z3619⟩⟩,⟨⟨Z977,(R (R Z4847 u12 12) u76 76),Z977,Z977⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5852 u127 127),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6817 u68 68),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3840,Z7503,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4162 u84 84),Z7727,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z5192 u84 84) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2238 107),Z6272,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3203 126),Z6959,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4416 u93 93),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1579,(R Z5419 u93 93),Z1579,Z1579⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6548 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3447,Z7160,Z3447,Z3447⟩⟩,⟨⟨(R (R Z809 u72 72) u76 76),(R (R (R Z4768 u12 12) u76 76) u90 90),(R (R Z809 u72 72) u76 76),(R (R Z809 u72 72) u76 76)⟩,⟨(R u114 Z1758 114),(R Z5616 u127 127),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2666,(R Z6750 u68 68),Z2666,Z2666⟩,⟨Z3666,(R Z7322 u28 28),Z3666,Z3666⟩⟩,⟨⟨Z1049,(R (R (R Z4879 u12 12) u76 76) u117 117),Z1049,Z1049⟩,⟨Z1969,(R Z5968 u68 68),Z1969,Z1969⟩,⟨(R u57 Z2939 57),(R (R Z6840 u28 28) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3877,(R (R Z7526 u28 28) u40 40),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3984 u12 12) u76 76),(R Z7593 u28 28),(R u65 Z22 65)⟩,⟨Z1113,(R (R Z5081 u84 84) u90 90),Z1113,Z1113⟩,⟨Z2061,Z6040,Z2061,Z2061⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6868 u68 68) u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4240 u117 117),(R Z7757 u28 28),(R u7 Z308 7)⟩,⟨Z1372,(R Z5257 u127 127),Z1372,Z1372⟩,⟨(R Z2294 u76 76),(R Z6364 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3321,(R Z7020 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z683 78),(R Z4539 u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1642,(R Z5469 u117 117),Z1642,Z1642⟩,⟨Z2503,(R Z6652 u99 99),Z2503,Z2503⟩,⟨Z3531,Z7203,Z3531,Z3531⟩⟩,⟨⟨Z866,(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),Z866,Z866⟩,⟨(R Z1844 u40 40),Z5710,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2738,(R Z6782 u68 68),Z2738,Z2738⟩,⟨Z3754,(R Z7449 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4018 u12 12) u76 76),Z7628,(R u1 Z39 1)⟩,⟨(R u7 Z1139 7),(R Z5119 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6112,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3071,Z6890,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z339 7),(R Z4306 u90 90),(R Z7799 u99 99),(R u7 Z339 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5303 u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2346,Z6440,Z2346,Z2346⟩,⟨Z3355,(R Z7075 u99 99),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z707 7),(R Z4660 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),(R Z5522 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u114 Z2596 114),(R Z6718 u68 68),(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3593,Z7245,Z3593,Z3593⟩⟩,⟨⟨Z942,(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127),Z942,Z942⟩,⟨Z1894,(R Z5782 u127 127),Z1894,Z1894⟩,⟨Z2825,(R Z6802 u68 68),Z2825,Z2825⟩,⟨Z3805,Z7484,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4123 u84 84),(R Z7695 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u56 Z1200 56),(R Z5165 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2180,Z6224,Z2180,Z2180⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6911,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4366 u127 127),(R Z7827 u99 99),(R u65 Z427 65)⟩,⟨Z1553,(R (R Z5372 u90 90) u127 127),Z1553,Z1553⟩,⟨(R Z2426 u43 43),(R Z6496 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3413,(R Z7131 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1735 u50 50),(R Z5567 u93 93),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2633,(R (R Z6738 u28 28) u68 68),Z2633,Z2633⟩,⟨Z3641,(R Z7274 u99 99),Z3641,Z3641⟩⟩,⟨⟨Z986,(R (R Z4852 u12 12) u76 76),Z986,Z986⟩,⟨Z1951,(R Z5874 u68 68),Z1951,Z1951⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6825 u68 68),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z3859,(R Z7512 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4176 u84 84) u117 117),(R (R Z7734 u28 28) u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5207 u90 90) u127 127),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2242,Z6292,Z2242,Z2242⟩,⟨(R u126 (R Z3210 u122 122) 126),Z6976,(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4450,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5427 u93 93) u117 117),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2481,(R Z6568 u28 28),Z2481,Z2481⟩,⟨Z3472,(R Z7165 u40 40),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4773 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1787 u43 43),(R Z5646 u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2674,(R (R Z6754 u28 28) u68 68),Z2674,Z2674⟩,⟨Z3677,Z7398,Z3677,Z3677⟩⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z4885 u12 12) u76 76) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z1976,(R Z5984 u68 68),Z1976,Z1976⟩,⟨(R u57 Z2944 57),(R (R Z6845 u28 28) u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3881,(R Z7557 u40 40),Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35544 ok35544)
