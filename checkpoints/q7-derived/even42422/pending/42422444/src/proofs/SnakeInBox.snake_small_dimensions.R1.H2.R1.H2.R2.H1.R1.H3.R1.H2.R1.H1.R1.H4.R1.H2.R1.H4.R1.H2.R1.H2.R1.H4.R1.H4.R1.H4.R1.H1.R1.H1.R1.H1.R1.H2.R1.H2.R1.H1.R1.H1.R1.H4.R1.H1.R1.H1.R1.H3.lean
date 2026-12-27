import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s34005 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457393) (lf 101166881636400) (lf 57349)) (node (lf 12550791331) (lf 8043618171436002656284) (lf 12550791331) (lf 12550791331)) (node (lf 121509793849541) (lf 8043681241621995257920) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449944145) (lf 138001863344196) (lf 7449944145) (lf 7449944145))) (node (node (lf 106507) (lf 425995) (lf 106507) (lf 106507)) (node (lf 12550824083) (lf 116560715481146) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 1117012562409193562) (lf 1728707) (lf 1728707)) (node (lf 141303956185273) (lf 7674638242969750470664) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161207443) (lf 1008918473160097803) (lf 14161207443) (lf 14161207443)) (node (lf 105015911309487) (lf 8043618180232095678508) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832853197) (lf 1130525561656688652) (lf 14832853197) (lf 14832853197)) (node (lf 3195157) (lf 855760900920426508) (lf 3195157) (lf 3195157))) (node (node (lf 10537312397) (lf 100062269456408) (lf 10537312397) (lf 10537312397)) (node (lf 57729259987013) (lf 119853479051316) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108016365787996326) (lf 1130525563267301412) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3547567) (lf 936831191771381782) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204359) (lf 3187075) (lf 1044939579503476798) (lf 1204359)) (node (lf 12685025453) (lf 9150539909450900865052) (lf 12685025453) (lf 12685025453)) (node (lf 8707854109071898083468) (lf 1008911876358930496) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974931) (lf 1103496271471706186) (lf 974931) (lf 974931))) (node (node (lf 918820095555379332) (lf 15436144742) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101717107859607) (lf 112163608428616) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364932) (lf 1130484879457419272) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2105565) (lf 8560172030501967134728) (lf 2105565) (lf 2105565))) (node (node (lf 85771907383428) (lf 128649974808587) (lf 85771907383428) (lf 85771907383428)) (node (lf 17248559295) (lf 8265096202707324796972) (lf 17248559295) (lf 17248559295)) (node (lf 15101321423) (lf 137998641971220) (lf 15101321423) (lf 15101321423)) (node (lf 3326235) (lf 675621313871790100) (lf 3326235) (lf 3326235))) (node (node (lf 15101075601) (lf 981901273039798296) (lf 15101075601) (lf 15101075601)) (node (lf 57729796874249) (lf 837769592960401462) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355080093896) (lf 1103496269055787046) (lf 136355080093896) (lf 136355080093896)) (node (lf 3457357) (lf 7674755346455666966554) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630683653) (lf 1105931) (lf 936856480001867844) (lf 4630683653)) (node (lf 7449600047) (lf 116559775957036) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 1117002666804543560) (lf 16040714443) (lf 16040714443)) (node (lf 2056403) (lf 1103509466953613406) (lf 2056403) (lf 2056403))) (node (node (lf 1433745) (lf 100064618266676) (lf 1433745) (lf 1433745)) (node (lf 136352328261814) (lf 123159530176596) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426865737) (lf 1130511267736879112) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249018049) (lf 7231790286609372577804) (lf 17249018049) (lf 17249018049))) (node (node (lf 48929945329673) (lf 12214255640) (lf 48929945329673) (lf 48929945329673)) (node (lf 15235375299) (lf 900819985864507444) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214564942032) (lf 137998776188950) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375405) (lf 936849887495585812) (lf 3375405) (lf 3375405))) (node (node (lf 1859747) (lf 10469408796) (lf 1859747) (lf 1859747)) (node (lf 99740291179273090748661770) (lf 981884781036519478) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 893035) (lf 1103496269726875696) (lf 893035) (lf 893035)) (node (lf 3391835) (lf 101166076330020) (lf 3391835) (lf 3391835)))) (node (node (node (lf 319495) (lf 10469212167) (lf 8560226109981379395658) (lf 319495)) (node (lf 106114751783085) (lf 15435874356) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229322191048) (lf 9150639015030982262860) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147447) (lf 666607517547266056) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187977) (lf 954865381221548043) (lf 1187977) (lf 1187977)) (node (lf 12953559213) (lf 16643981412) (lf 12953559213) (lf 12953559213)) (node (lf 1558295504352788506) (lf 1130484879725854732) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211529) (lf 8191048000041778364428) (lf 3211529) (lf 3211529))) (node (node (lf 119859250954395) (lf 981879282806915096) (lf 119859250954395) (lf 119859250954395)) (node (lf 117111478853765) (lf 1053947873035026484) (lf 117111478853765) (lf 117111478853765)) (node (lf 107598678076771388835266596) (lf 1130517866014703642) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408183) (lf 693636811892932630) (lf 3408183) (lf 3408183))) (node (node (lf 10847144907794593103878) (lf 9150359765465805717532) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679437) (lf 864793389747929146) (lf 1679437) (lf 1679437)) (node (lf 909419) (lf 134705074077790) (lf 909419) (lf 909419)) (node (lf 3391845) (lf 101166210547750) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548869) (lf 3359091) (lf 936845484885590064) (lf 548869)) (node (lf 128654538801314) (lf 7527136358968959959068) (lf 128654538801314) (lf 128654538801314)) (node (lf 130305886871693) (lf 8043699256020504772672) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315726385) (lf 1130534361507938372) (lf 7315726385) (lf 7315726385))) (node (node (lf 42334217805837) (lf 12885426187) (lf 42334217805837) (lf 42334217805837)) (node (lf 11363716796102272647188) (lf 126456320278586) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1744981) (lf 1035951066443448416) (lf 1744981) (lf 1744981)) (node (lf 1121531563521933496) (lf 855785093397463048) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1220629) (lf 1008922873824018516) (lf 1220629) (lf 1220629)) (node (lf 105565935550638) (lf 7822284272944942678060) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101304989) (lf 1103464382010146836) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 936825693676290060) (lf 3227927) (lf 3227927))) (node (node (lf 14832345229) (lf 102261292744728) (lf 14832345229) (lf 14832345229)) (node (lf 44535120453641) (lf 123152013983796) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755045) (lf 1103478676869480486) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342661) (lf 828753601236353050) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597587) (lf 3416479) (lf 114361557975110) (lf 1597587)) (node (lf 15906218125) (lf 1008892085149630492) (lf 15906218125) (lf 15906218125)) (node (lf 6376005711) (lf 1116998268758032448) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 1130525565817438282) (lf 679987) (lf 679987))) (node (node (lf 253969) (lf 16644104312) (lf 253969) (lf 253969)) (node (lf 105015642742935) (lf 13422592072) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653250196) (lf 1130488177992351752) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007229) (lf 936823495189987336) (lf 2007229) (lf 2007229))) (node (node (lf 954848892909928580) (lf 774704900767711256) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 17248559289) (lf 8265123224305089069100) (lf 17248559289) (lf 17248559289)) (node (lf 53332690018385) (lf 1130517865612050452) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473693) (lf 7674584206371291693076) (lf 3473693) (lf 3473693))) (node (node (lf 123158188490896) (lf 1117009263874179096) (lf 123158188490896) (lf 123158188490896)) (node (lf 128106595131529) (lf 9150449851752004452406) (lf 128106595131529) (lf 128106595131529)) (node (lf 13355938164705535475786) (lf 1130525563401519142) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3342673) (lf 8781587012478017601562) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074084997) (lf 196619) (lf 936856480538820676) (lf 11074084997)) (node (lf 16040468655) (lf 126455380754476) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395977) (lf 8265096220299510841420) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 5460866824533992112136) (lf 1728691) (lf 1728691))) (node (node (lf 1695919) (lf 116557292929076) (lf 1695919) (lf 1695919)) (node (lf 1531963) (lf 136353669906516) (lf 1531963) (lf 1531963)) (node (lf 53332287234073) (lf 1130514566271811592) (lf 53332287234073) (lf 53332287234073)) (node (lf 3187075) (lf 666609716570521612) (lf 3187075) (lf 3187075))) (node (node (lf 50031738724379) (lf 13690830872) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412161093) (lf 1035927976698888244) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778806339) (lf 1130525562327777302) (lf 6778806339) (lf 6778806339)) (node (lf 3506477) (lf 7674728321559367811092) (lf 3506477) (lf 3506477))) (node (node (lf 55528894275589) (lf 109961632350236) (lf 55528894275589) (lf 55528894275589)) (node (lf 129206509478091) (lf 1008906378800791606) (lf 129206509478091) (lf 129206509478091)) (node (lf 893029) (lf 1103509463866605616) (lf 893029) (lf 893029)) (node (lf 3539291) (lf 936838887815823396) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1368199) (lf 85765396856843) (lf 1044949469739286608) (lf 1368199)) (node (lf 105564995960976) (lf 109963377180726) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229322158224) (lf 9150566961834990714964) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130791) (lf 7674521149379438624776) (lf 16712130791) (lf 16712130791))) (node (node (lf 1712273) (lf 918839882200645643) (lf 1712273) (lf 1712273)) (node (lf 1564735) (lf 864785690750517292) (lf 1564735) (lf 1564735)) (node (lf 121510733373595) (lf 1130493675819008012) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326217) (lf 7453232280287582666764) (lf 3326217) (lf 3326217))) (node (node (lf 15944730714125) (lf 1116987273641295896) (lf 15944730714125) (lf 15944730714125)) (node (lf 918844288368394372) (lf 1008916274136809524) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 61029942616103) (lf 1130494776941264932) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440955) (lf 7674593214670058078230) (lf 3440955) (lf 3440955))) (node (node (lf 127005875298467) (lf 918820090991247388) (lf 127005875298467) (lf 127005875298467)) (node (lf 59928820162629) (lf 918836585276473402) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960551) (lf 1130511271360757822) (lf 7449960551) (lf 7449960551)) (node (lf 3424615) (lf 7674728331454972461094) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 936845485422542896) (lf 286739)) (node (lf 1417261) (lf 9150449837458353291292) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 8043735284817523802176) (lf 121510062301325) (lf 121510062301325)) (node (lf 1657385143260479536) (lf 138002668585030) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 95118293082253) (lf 13690830859) (lf 95118293082253) (lf 95118293082253)) (node (lf 11437512784544503578662) (lf 112163071557696) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48933972254741) (lf 9150639026026098540640) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056379) (lf 101164197281800) (lf 2056379) (lf 2056379))) (node (node (lf 46731190542357) (lf 1117009264881107028) (lf 46731190542357) (lf 46731190542357)) (node (lf 21475369022) (lf 9150449846254446313516) (lf 21475369022) (lf 21475369022)) (node (lf 1826911) (lf 1130500273425743892) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 909804096448970764) (lf 3408153) (lf 3408153))) (node (node (lf 4228112411) (lf 1053947873035026456) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852101) (lf 126450683117620) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121032805) (lf 138001058676774) (lf 8121032805) (lf 8121032805)) (node (lf 3260743) (lf 792718202718519322) (lf 3260743) (lf 3260743)))) (node (node (node (lf 872488965) (lf 3539325) (lf 111063023157322) (lf 872488965)) (node (lf 130304007577741) (lf 8634112140179386712092) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731147) (lf 8265096218100487585864) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 134704133767248) (lf 2007267) (lf 2007267))) (node (node (lf 385035) (lf 837764092583575563) (lf 385035) (lf 385035)) (node (lf 9076653869361651925158) (lf 116561923440716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14899888278) (lf 1130494775062216712) (lf 14899888278) (lf 14899888278)) (node (lf 9445858999802391134396) (lf 1044909887320686600) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 10256524826167014998022) (lf 954848888546885656) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4765294659) (lf 1008900881242652716) (lf 4765294659) (lf 4765294659)) (node (lf 193520556769360) (lf 1103512760522489876) (lf 193520556769360) (lf 193520556769360)) (node (lf 3195173) (lf 828759098391920660) (lf 3195173) (lf 3195173))) (node (node (lf 11208532131) (lf 1117012562409111576) (lf 11208532131) (lf 11208532131)) (node (lf 1044949476249731208) (lf 918834386253217846) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040960235) (lf 134702523875376) (lf 16040960235) (lf 16040960235)) (node (lf 3473749) (lf 828759099465662500) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221601413) (lf 102258473893899) (lf 1044946171204288582) (lf 13221601413)) (node (lf 12819226791) (lf 12482723892) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 981896875664425036) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958565) (lf 7674476113383164837896) (lf 958565) (lf 958565))) (node (node (lf 3288473613) (lf 1008906381149601846) (lf 3288473613) (lf 3288473613)) (node (lf 172627285393434) (lf 128657491050586) (lf 172627285393434) (lf 172627285393434)) (node (lf 12691900403601361141784) (lf 137997836812296) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3260675) (lf 675616914617319436) (lf 3260675) (lf 3260675))) (node (node (lf 85232590831888008332066826) (lf 819224) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926090784102505085681668) (lf 981886979388424244) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007331) (lf 1130494776270176282) (lf 15504007331) (lf 15504007331)) (node (lf 3309873) (lf 999880487445512212) (lf 3309873) (lf 3309873))) (node (node (lf 11544076450) (lf 123155772080156) (lf 11544076450) (lf 11544076450)) (node (lf 129207314800843) (lf 1053942375477182518) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315693613) (lf 134703329247300) (lf 7315693613) (lf 7315693613)) (node (lf 3318163) (lf 828759099599880230) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205138888510980100) (lf 954848891969896476) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3959857203) (lf 123157516910646) (lf 3959857203) (lf 3959857203)) (node (lf 5704933395) (lf 1053958868151599188) (lf 5704933395) (lf 5704933395)) (node (lf 16577781943) (lf 7453178234893030866952) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 105562176782400) (lf 1812111379) (lf 1812111379)) (node (lf 4362592303) (lf 94564711301164) (lf 4362592303) (lf 4362592303)) (node (lf 120410684874907) (lf 134702523580428) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 7453277316283856453644) (lf 3326221) (lf 3326221))) (node (node (lf 1279038238836817932) (lf 109955995041816) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12027628456416746422278) (lf 1053954470104891444) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 128108608643239) (lf 1130507971080994852) (lf 128108608643239) (lf 128108608643239)) (node (lf 3244351) (lf 855785094336987158) (lf 3244351) (lf 3244351))) (node (node (lf 1035927981061849222) (lf 1035913683047710748) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124497688531386436) (lf 8043735281518988918842) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 131407344877742) (lf 1103496270666399806) (lf 131407344877742) (lf 131407344877742)) (node (lf 3441003) (lf 999890383050162214) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1071953475720118320) (lf 1106053)) (node (lf 1351139265060642852) (lf 9150503880653881835548) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 8117504253868195217548) (lf 981890278594658368) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974965) (lf 138003608223814) (lf 974965) (lf 974965))) (node (node (lf 112710479093893) (lf 15033491552) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107957927) (lf 12885721152) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308434414017740820) (lf 9150639029324633423974) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056413) (lf 8781505937789120135176) (lf 2056413) (lf 2056413))) (node (node (lf 83418980732527781374738436) (lf 123154362826848) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115691389105) (lf 918828888695078956) (lf 106115691389105) (lf 106115691389105)) (node (lf 6376087631) (lf 1130507970007253012) (lf 6376087631) (lf 6376087631)) (node (lf 3162395) (lf 8560226075896518934540) (lf 3162395) (lf 3162395))) (node (node (lf 6375858207) (lf 109957874253848) (lf 6375858207) (lf 6375858207)) (node (lf 48933166948361) (lf 1117021358502264884) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835915977) (lf 134701315047462) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195211) (lf 101165405241370) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409392645) (lf 3441023) (lf 130854232637528) (lf 1409392645)) (node (lf 4228259887) (lf 102266124582956) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 981894676641169480) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 1130534362313244752) (lf 2023651) (lf 2023651))) (node (node (lf 647199) (lf 981879282806915083) (lf 647199) (lf 647199)) (node (lf 9076653868811560468630) (lf 126457528238156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135254830104726) (lf 138001058430984) (lf 135254830104726) (lf 135254830104726)) (node (lf 210014640652350) (lf 6124985642184786214924) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 100065692762246) (lf 1035913683047514136) (lf 100065692762246) (lf 100065692762246)) (node (lf 13624713411) (lf 1053936877919043628) (lf 13624713411) (lf 13624713411)) (node (lf 15101321425) (lf 1130494776001740822) (lf 15101321425) (lf 15101321425)) (node (lf 3227943) (lf 8781442893991406600212) (lf 3227943) (lf 3227943))) (node (node (lf 1368227) (lf 128649974808600) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 954863183272247350) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 138000521019440) (lf 16040943819) (lf 16040943819)) (node (lf 3227993) (lf 8560081973902582349860) (lf 3227993) (lf 3227993)))) (node (node (node (lf 7231862348606289805445) (lf 123154362794008) (lf 1044949469739221062) (lf 7231862348606289805445)) (node (lf 4362477615) (lf 14227767348) (lf 4362477615) (lf 4362477615)) (node (lf 123709085556937) (lf 1035940071327170636) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007253) (lf 7010429355525432049672) (lf 2007253) (lf 2007253))) (node (node (lf 5436219409) (lf 864793387331960843) (lf 5436219409) (lf 5436219409)) (node (lf 9224227824150620029082) (lf 128657893703776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909840411) (lf 1130531058946473992) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 693631313126834188) (lf 3482023) (lf 3482023))) (node (node (lf 120409073885339) (lf 94561490010136) (lf 120409073885339) (lf 120409073885339)) (node (lf 117111478853827) (lf 954868679756480564) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731139018789) (lf 1130511268944838682) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473717) (lf 8191291198819703324692) (lf 3473717) (lf 3473717))) (node (node (lf 11544076420) (lf 136349911810076) (lf 11544076420) (lf 11544076420)) (node (lf 1053955576194228418) (lf 7379562422871689527354) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 15906480301) (lf 114361558278224) (lf 15906480301) (lf 15906480301)) (node (lf 3490145) (lf 882806693175001126) (lf 3490145) (lf 3490145)))) (node (node (node (lf 900799099506311300) (lf 1053928081825431563) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12550856883) (lf 136351656640566) (lf 12550856883) (lf 12550856883)) (node (lf 14698586323) (lf 1008926170010091610) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264583272) (lf 747672309632122888) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12013707411) (lf 1053952271081603083) (lf 12013707411) (lf 12013707411)) (node (lf 96111964126363120197550110) (lf 8043600165833586163756) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9224362949183415074970) (lf 1103492968776024076) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260687) (lf 936849886958714892) (lf 3260687) (lf 3260687))) (node (node (lf 12684861595) (lf 6711312408) (lf 12684861595) (lf 12684861595)) (node (lf 12027736546106338197510) (lf 116554944118836) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1108016365787996386) (lf 1103492970386636836) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3440961) (lf 882787995034877974) (lf 3440961) (lf 3440961))) (node (node (lf 15772016813) (lf 819740900799725596) (lf 15772016813) (lf 15772016813)) (node (lf 114912724082885) (lf 8486484160886587736122) (lf 114912724082885) (lf 114912724082885)) (node (lf 1076488969238724782) (lf 1130534361105285182) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3285391) (lf 8560226090190170095654) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 855780690921766960) (lf 90117)) (node (lf 15772115119) (lf 837755299309240348) (lf 15772115119) (lf 15772115119)) (node (lf 130305886871749) (lf 900825485301841984) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449944113) (lf 1130525565414785092) (lf 7449944113) (lf 7449944113))) (node (node (lf 221195) (lf 12214919222) (lf 221195) (lf 221195)) (node (lf 837769598262853778) (lf 119859250413626) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728659) (lf 8634112174264247173210) (lf 1728659) (lf 1728659)) (node (lf 1153058410315284712) (lf 792708307113869320) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12013756563) (lf 112156897542155) (lf 12013756563) (lf 12013756563)) (node (lf 864796144299327662) (lf 837764095402262572) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14832853149) (lf 1103509461450686476) (lf 14832853149) (lf 14832853149)) (node (lf 3326229) (lf 7453367388276404027404) (lf 3326229) (lf 3326229))) (node (node (lf 12684861589) (lf 1053942375476805656) (lf 12684861589) (lf 12684861589)) (node (lf 40136939708425) (lf 1035947767908483124) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108016365720846502) (lf 1103509463061299236) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3178821) (lf 8191291199919214952470) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335431) (lf 3219847) (lf 1071961177267748926) (lf 1335431)) (node (lf 11879686285) (lf 981870487385358364) (lf 11879686285) (lf 11879686285)) (node (lf 1695823) (lf 8634085138372831739968) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 1130517869235929162) (lf 974899) (lf 974899))) (node (node (lf 918828891648401540) (lf 15435874315) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 135802102669479) (lf 116561655005256) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364884) (lf 1103464381204840456) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2105533) (lf 936823494653034504) (lf 2105533) (lf 2105533))) (node (node (lf 954848892909928580) (lf 136348502524004) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559225) (lf 954857685714108460) (lf 12953559225) (lf 12953559225)) (node (lf 14967070927) (lf 1130514567077117972) (lf 14967070927) (lf 14967070927)) (node (lf 3375389) (lf 828747003763834900) (lf 3375389) (lf 3375389))) (node (node (lf 12886179984) (lf 1008922871206674456) (lf 12886179984) (lf 12886179984)) (node (lf 57730333745161) (lf 9150422830154240180278) (lf 57730333745161) (lf 57730333745161)) (node (lf 16644907208) (lf 1130517866820010022) (lf 16644907208) (lf 16644907208)) (node (lf 3490125) (lf 909811793030365210) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630814725) (lf 85770966892568) (lf 107758045675588) (lf 4630814725)) (node (lf 1450159) (lf 119858310889516) (lf 1450159) (lf 1450159)) (node (lf 16040845519) (lf 8634112164368642523208) (lf 16040845519) (lf 16040845519)) (node (lf 2056371) (lf 1130534363252768862) (lf 2056371) (lf 2056371))) (node (node (lf 1695889) (lf 100059182432267) (lf 1695889) (lf 1695889)) (node (lf 16644513974) (lf 14227898452) (lf 16644513974) (lf 16644513974)) (node (lf 48933972287513) (lf 134699301781512) (lf 48933972287513) (lf 48933972287513)) (node (lf 17248821441) (lf 666609715362562060) (lf 17248821441) (lf 17248821441))) (node (node (lf 1261056275853262868) (lf 12482723864) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1017928978064244931) (lf 954863182198259764) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1859683) (lf 1130514567211335702) (lf 1859683) (lf 1859683)) (node (lf 3391789) (lf 101165002588180) (lf 3391789) (lf 3391789))) (node (node (lf 1351717) (lf 100066027552796) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 8486484158687564480566) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742821) (lf 1130517867491098672) (lf 7315742821) (lf 7315742821)) (node (lf 3440987) (lf 1044936279626416164) (lf 3440987) (lf 3440987)))) (node (node (node (lf 581639) (lf 10469212171) (lf 1071967769371279434) (lf 581639)) (node (lf 106114751766673) (lf 15704342580) (lf 106114751766673) (lf 106114751766673)) (node (lf 8265082710607389065360) (lf 8265123246295321624660) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974951) (lf 828744803935240200) (lf 974951) (lf 974951))) (node (node (lf 11879456905) (lf 981886979388424203) (lf 11879456905) (lf 11879456905)) (node (lf 12953559197) (lf 128658296356966) (lf 12953559197) (lf 12953559197)) (node (lf 122610379350219) (lf 1130485979237498892) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227913) (lf 8781343810401557757964) (lf 3227913) (lf 3227913))) (node (node (lf 981886983818403986) (lf 1008900880973791256) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 117111747289221) (lf 1116998268757737524) (lf 117111747289221) (lf 117111747289221)) (node (lf 107598678076773038304034852) (lf 1130525562596212762) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3424567) (lf 738672806958759958) (lf 3424567) (lf 3424567))) (node (node (lf 10847144912192639614982) (lf 819740897712701468) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535388921925) (lf 9150449853951027707962) (lf 44535388921925) (lf 44535388921925)) (node (lf 909415) (lf 134705745166440) (lf 909415) (lf 909415)) (node (lf 3424613) (lf 999900283486847014) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 155659) (lf 3391859) (lf 96762929397808) (lf 155659)) (node (lf 128655344124076) (lf 7822284264148849655836) (lf 128655344124076) (lf 128655344124076)) (node (lf 121510062301381) (lf 918839883811356736) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315529777) (lf 134703730999366) (lf 7315529777) (lf 7315529777))) (node (node (lf 80999653353768227677749252) (lf 13422362631) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1387172460461588500) (lf 128655343566906) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 48933972369477) (lf 1053965465221365856) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153058410180968632) (lf 882806691161735176) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 29139004465171) (lf 1008922871206674443) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015844192430) (lf 8043645201829859950636) (lf 105015844192430) (lf 105015844192430)) (node (lf 14832804045) (lf 1103472078591655956) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 76971720097804) (lf 3277079) (lf 3277079))) (node (node (lf 121506572181645) (lf 954868679756480536) (lf 121506572181645) (lf 121506572181645)) (node (lf 57730333745223) (lf 1035951066443415604) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731273498697) (lf 1130500274633703462) (lf 57731273498697) (lf 57731273498697)) (node (lf 3162439) (lf 7453232287984164061210) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 3441021) (lf 12348751942) (lf 1597603)) (node (lf 103915728511141) (lf 9150593952646429409308) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449747535) (lf 8634112159970596012096) (lf 7449747535) (lf 7449747535)) (node (lf 13651122103079349665842) (lf 1103509465611436106) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 385041) (lf 16643981323) (lf 385041) (lf 385041)) (node (lf 135802505322663) (lf 126457259802696) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967005335) (lf 1103472077786349576) (lf 14967005335) (lf 14967005335)) (node (lf 1941725) (lf 8191291192222633558024) (lf 1941725) (lf 1941725))) (node (node (lf 116558702747780) (lf 85765396856856) (lf 116558702747780) (lf 116558702747780)) (node (lf 17248559281) (lf 981879283478380588) (lf 17248559281) (lf 17248559281)) (node (lf 1585320401457315920) (lf 1103503964429336596) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490077) (lf 738671708655091732) (lf 3490077) (lf 3490077))) (node (node (lf 15033958544) (lf 1008926169741606936) (lf 15033958544) (lf 15033958544)) (node (lf 128107132035209) (lf 900819987743703094) (lf 128107132035209) (lf 128107132035209)) (node (lf 1630363545496281186) (lf 1103509463195516966) (lf 1630363545496281186) (lf 1630363545496281186)) (node (lf 3375445) (lf 828753601907441700) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221568645) (lf 94560952975371) (lf 8560226106682844512324) (lf 13221568645)) (node (lf 1433767) (lf 128654404042796) (lf 1433767) (lf 1433767)) (node (lf 5436448841) (lf 954875277900152908) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056518695862450) (lf 828739306377019400) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 113261375783046) (lf 136348502523956) (lf 113261375783046) (lf 113261375783046)) (node (lf 172627486793778) (lf 123159932829786) (lf 172627486793778) (lf 172627486793778)) (node (lf 66526963769369) (lf 1103496267042521096) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195139) (lf 8191020978444014092300) (lf 3195139) (lf 3195139))) (node (node (lf 50029859659795) (lf 14227767320) (lf 50029859659795) (lf 50029859659795)) (node (lf 55530505183301) (lf 1116992771199516724) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181492323) (lf 1103509462121775126) (lf 7181492323) (lf 7181492323)) (node (lf 3522861) (lf 882786896731209748) (lf 3522861) (lf 3522861))) (node (node (lf 10773132750418740527108) (lf 112160655638556) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 120410282221763) (lf 8634085132875273601078) (lf 120410282221763) (lf 120410282221763)) (node (lf 893005) (lf 1103512762401538096) (lf 893005) (lf 893005)) (node (lf 3162463) (lf 90165859631140) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1122313) (lf 837755296490422283) (lf 1071971067906162768) (lf 1122313)) (node (lf 105564995944592) (lf 112162400469046) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229187940496) (lf 1008922871475208276) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2040055) (lf 675614716802023432) (lf 2040055) (lf 2040055))) (node (node (lf 14027202705) (lf 954868679756480523) (lf 14027202705) (lf 14027202705)) (node (lf 35738356244535) (lf 918828887084269612) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066955) (lf 1130494775330652172) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178765) (lf 7674593209172499939340) (lf 3178765) (lf 3178765))) (node (node (lf 1279038238836817932) (lf 100059182432280) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 954873085387358340) (lf 109957874253876) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 57731273252903) (lf 1103478676735262756) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473723) (lf 792716002487304214) (lf 3473723) (lf 3473723))) (node (node (lf 127005875364007) (lf 954848888547082268) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 8486421110491804434490) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411994831) (lf 134702925660222) (lf 131407411994831) (lf 131407411994831)) (node (lf 3457383) (lf 909818389160575014) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548883) (lf 3375481) (lf 8560226095687728234544) (lf 548883)) (node (lf 26941055082509) (lf 900805694092541980) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 954868680830386240) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657385143260282928) (lf 16442392646) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 112710479126669) (lf 14227767303) (lf 112710479126669) (lf 112710479126669)) (node (lf 11437512784544503578646) (lf 116561118134336) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12544308436063486623812) (lf 1053968763756265572) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 25502318700) (lf 1044936277747367944) (lf 25502318700) (lf 25502318700))) (node (node (lf 46732801155093) (lf 1008926169741606923) (lf 46732801155093) (lf 46732801155093)) (node (lf 21475369008) (lf 7822320301741961707564) (lf 21475369008) (lf 21475369008)) (node (lf 6510338139) (lf 134702523645972) (lf 6510338139) (lf 6510338139)) (node (lf 3424537) (lf 8191264172823892541452) (lf 3424537) (lf 3424537))) (node (node (lf 6375596059) (lf 1116998268757737496) (lf 6375596059) (lf 6375596059)) (node (lf 57729796874309) (lf 128649974808628) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258185) (lf 1130507971215212582) (lf 7047258185) (lf 7047258185)) (node (lf 3293511) (lf 101165405093914) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 3359103) (lf 114361558040656) (lf 1409359877)) (node (lf 8707709976289488437388) (lf 9150638988642703196188) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989319) (lf 954873078876897352) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 1130525566220091472) (lf 2007251) (lf 2007251))) (node (node (lf 647179) (lf 864785690750451723) (lf 647179) (lf 647179)) (node (lf 9076653869361651925142) (lf 119860458373196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135254830104726) (lf 1103478674856214536) (lf 135254830104726) (lf 135254830104726)) (node (lf 7986733119) (lf 5534689831825006821388) (lf 7986733119) (lf 7986733119))) (node (node (lf 10256632912558071889926) (lf 981870486713761816) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 5033730115) (lf 8486511174787770613804) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212113) (lf 1130534358286712852) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227941) (lf 7010555462912068419604) (lf 3227941) (lf 3227941))) (node (node (lf 1351843) (lf 123152013983768) (lf 1351843) (lf 1351843)) (node (lf 127556839309448) (lf 8633995060882726027318) (lf 127556839309448) (lf 127556839309448)) (node (lf 15906726115) (lf 1130507971886301232) (lf 15906726115) (lf 15906726115)) (node (lf 3490133) (lf 792723699068698660) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074183301) (lf 105557411430411) (lf 1071967769371164742) (lf 11074183301)) (node (lf 16040452263) (lf 12885426228) (lf 16040452263) (lf 16040452263)) (node (lf 114912858317001) (lf 9150566957436944203852) (lf 114912858317001) (lf 114912858317001)) (node (lf 958549) (lf 8781280757807751200776) (lf 958549) (lf 958549))) (node (node (lf 5435957261) (lf 1008906378532012043) (lf 5435957261) (lf 5435957261)) (node (lf 12819341499) (lf 136354072559706) (lf 12819341499) (lf 12819341499)) (node (lf 12691900407449987383320) (lf 1103503963624030216) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3318163) (lf 6051225687487578062860) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957989897410068490) (lf 15435874328) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926681079912863791333380) (lf 102261292744756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772442819) (lf 1130500273828397082) (lf 15772442819) (lf 15772442819)) (node (lf 3375413) (lf 7674755343157132083220) (lf 3375413) (lf 3375413))) (node (node (lf 94569074278532) (lf 10469802012) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314768067) (lf 1116992771199893558) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315497005) (lf 16443179078) (lf 7315497005) (lf 7315497005)) (node (lf 3375457) (lf 792724798580326438) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9740205143286557491204) (lf 954848888546885643) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3557187619) (lf 12214632502) (lf 3557187619) (lf 3557187619)) (node (lf 6107586627) (lf 1117009263874310228) (lf 6107586627) (lf 6107586627)) (node (lf 2023607) (lf 693629115311538184) (lf 2023607) (lf 2023607))) (node (node (lf 1812127763) (lf 105559827677195) (lf 1812127763) (lf 1812127763)) (node (lf 4362592287) (lf 1035922479140732972) (lf 4362592287) (lf 4362592287)) (node (lf 9224371956933029675210) (lf 1130507969470382092) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162383) (lf 7674638245168773726220) (lf 3162383) (lf 3162383))) (node (node (lf 156132597465100) (lf 116553870114840) (lf 156132597465100) (lf 156132597465100)) (node (lf 98531217785703672605851654) (lf 1117004865827602484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777063) (lf 1103489671851704356) (lf 131407277777063) (lf 131407277777063)) (node (lf 3350935) (lf 936849887629803542) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981531652230) (lf 1116978477548339228) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12249124497688531386380) (lf 954865382295502906) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1076488969238724782) (lf 1130517868430622782) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3457387) (lf 8560199068592405823526) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 104465953243198) (lf 1204357)) (node (lf 1351139265060642828) (lf 8043735265026314502172) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 8707800064226900869260) (lf 8486484164185122619456) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958563) (lf 134705744511046) (lf 958563) (lf 958563))) (node (node (lf 112711552835717) (lf 15033171979) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107957911) (lf 126456722931776) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308436063486509076) (lf 1103458883646619656) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056381) (lf 882780298453483528) (lf 2056381) (lf 2056381))) (node (node (lf 83418980840614172431630340) (lf 123152013983755) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953575609) (lf 8633995055385167888428) (lf 12953575609) (lf 12953575609)) (node (lf 12913153249393756454942) (lf 1103489670777962516) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195163) (lf 1044912086343942156) (lf 3195163) (lf 3195163))) (node (node (lf 12953297041) (lf 1117002666804314136) (lf 12953297041) (lf 12953297041)) (node (lf 57729259970569) (lf 7084387493895012302902) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355080093896) (lf 137999849930790) (lf 136355080093896) (lf 136355080093896)) (node (lf 3244363) (lf 7674701303260138422298) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483134469) (lf 3473791) (lf 1071984267011932264) (lf 2483134469)) (node (lf 7449485359) (lf 105564659515436) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 9150566955237920948296) (lf 14966989007) (lf 14966989007)) (node (lf 2023635) (lf 134705744511064) (lf 2023635) (lf 2023635))) (node (node (lf 647215) (lf 1008900883591462956) (lf 647215) (lf 647215)) (node (lf 136902151184567) (lf 128656551526476) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287332425) (lf 1103486371437723656) (lf 53332287332425) (lf 53332287332425)) (node (lf 210014640521278) (lf 6493920523659648335884) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 13745439023113) (lf 1116978477548142616) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161584323) (lf 1116987273641754668) (lf 14161584323) (lf 14161584323)) (node (lf 17248821471) (lf 1130500273559961622) (lf 17248821471) (lf 17248821471)) (node (lf 3260711) (lf 855785094202769428) (lf 3260711) (lf 3260711))) (node (node (lf 12013854883) (lf 136347495727128) (lf 12013854883) (lf 12013854883)) (node (lf 50032947060803) (lf 8634031089679745056822) (lf 50032947060803) (lf 50032947060803)) (node (lf 15772442827) (lf 1103492971191943216) (lf 15772442827) (lf 15772442827)) (node (lf 3277145) (lf 8781442902787499622436) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1105927) (lf 126452897726488) (lf 122052099637318) (lf 1105927)) (node (lf 4362477613) (lf 14630469684) (lf 4362477613) (lf 4362477613)) (node (lf 114912724066449) (lf 1053954470105088076) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023543) (lf 7231790284410349322248) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 900822184887795723) (lf 9731940489) (lf 9731940489)) (node (lf 12953559227) (lf 136354475212896) (lf 12953559227) (lf 12953559227)) (node (lf 1558297154224275530) (lf 1103512759717183496) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3514795) (lf 7453178237092054122508) (lf 3514795) (lf 3514795))) (node (node (lf 120409073868947) (lf 864785690750451736) (lf 120409073868947) (lf 120409073868947)) (node (lf 117111747289283) (lf 981890277923356724) (lf 117111747289283) (lf 117111747289283)) (node (lf 59930162274341) (lf 137999044624410) (lf 59930162274341) (lf 59930162274341)) (node (lf 3506485) (lf 8781587009179482718228) (lf 3506485) (lf 3506485))) (node (node (lf 1368103) (lf 774704901304713244) (lf 1368103) (lf 1368103)) (node (lf 1053962173398221003) (lf 7527136375461634375738) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 130307833036972) (lf 134704134553680) (lf 130307833036972) (lf 130307833036972)) (node (lf 3514795) (lf 101166210400294) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900799099506311300) (lf 11543830572) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12282388643) (lf 105565599039546) (lf 12282388643) (lf 12282388643)) (node (lf 14295916739) (lf 8486511200076538052698) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583256) (lf 7674593206973476683784) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14161191059) (lf 1117002667811340360) (lf 14161191059) (lf 14161191059)) (node (lf 106115691405495) (lf 819749696892747820) (lf 106115691405495) (lf 106115691405495)) (node (lf 9224371956382669815962) (lf 1130514566540247052) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293455) (lf 101164465717260) (lf 3293455) (lf 3293455))) (node (node (lf 14832345243) (lf 126450682724376) (lf 14832345243) (lf 14832345243)) (node (lf 1646665) (lf 1035944469373550644) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 1130514568150859812) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473729) (lf 936831191234428950) (lf 3473729) (lf 3473729))) (node (node (lf 12550774947) (lf 9150404801462079504412) (lf 12550774947) (lf 12550774947)) (node (lf 121510062301387) (lf 9150566947541339553850) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449976937) (lf 134703328313412) (lf 7449976937) (lf 7449976937)) (node (lf 3375473) (lf 855785096081817648) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 155653) (lf 3506545) (lf 855780692129726512) (lf 155653)) (node (lf 15772115107) (lf 9150422815860589019164) (lf 15772115107) (lf 15772115107)) (node (lf 112713566560397) (lf 8486403099391829803072) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449747505) (lf 1103509465208782916) (lf 7449747505) (lf 7449747505))) (node (node (lf 614411) (lf 12214255627) (lf 614411) (lf 614411)) (node (lf 1387172460461703204) (lf 123157785346106) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14698569923) (lf 9150621008329054142554) (lf 14698569923) (lf 14698569923)) (node (lf 9445854497302812360888) (lf 8560081958509419560968) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161240211) (lf 1053954470104891403) (lf 14161240211) (lf 14161240211)) (node (lf 105565935583414) (lf 9150422824656682041388) (lf 105565935583414) (lf 105565935583414)) (node (lf 15101305045) (lf 1103512759985618956) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 7674728317161321299980) (lf 3162391) (lf 3162391))) (node (node (lf 14832345237) (lf 1116992771199516696) (lf 14832345237) (lf 14832345237)) (node (lf 48933703852103) (lf 1053962166686400564) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908841) (lf 1103512761596231716) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 738675005982015514) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597575) (lf 3375485) (lf 107764488126532) (lf 1597575)) (node (lf 11611185293) (lf 8486484144393913319452) (lf 11611185293) (lf 11611185293)) (node (lf 5436465227) (lf 1035933474257403968) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 134703731114058) (lf 811091) (lf 811091))) (node (node (lf 918828892453732493) (lf 15704580202) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 105015642841239) (lf 119860189937736) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098995421161226388) (lf 1130485978969063432) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007277) (lf 74772696842248) (lf 2007277) (lf 2007277))) (node (node (lf 116558702747794) (lf 1117019160485757030) (lf 116558702747794) (lf 116558702747794)) (node (lf 12953559217) (lf 8634031084182186917932) (lf 12953559217) (lf 12953559217)) (node (lf 123160269373646) (lf 936830094205911060) (lf 123160269373646) (lf 123160269373646)) (node (lf 3391773) (lf 7453178241490100633620) (lf 3391773) (lf 3391773))) (node (node (lf 15033663632) (lf 116554944118808) (lf 15033663632) (lf 15033663632)) (node (lf 128107132035269) (lf 8043645207327418089526) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 134701315194918) (lf 1925227) (lf 1925227)) (node (lf 3178833) (lf 936833390794637338) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9463472261) (lf 196615) (lf 999906875724578884) (lf 9463472261)) (node (lf 11879702695) (lf 123156845821996) (lf 11879702695) (lf 11879702695)) (node (lf 1071978771065200842) (lf 9150620998433449492552) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1859795) (lf 1103512766159634536) (lf 1859795) (lf 1859795))) (node (node (lf 1433735) (lf 105557411659787) (lf 1433735) (lf 1433735)) (node (lf 136352328261814) (lf 126458065109076) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426865689) (lf 137997836664840) (lf 66526426865689) (lf 66526426865689)) (node (lf 141303889002688) (lf 7453151215494289850380) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1269787) (lf 12885426200) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 981884780365135924) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 1103496267982045206) (lf 6913040483) (lf 6913040483)) (node (lf 3440941) (lf 1071957876316946452) (lf 3440941) (lf 3440941))) (node (node (lf 55528894275619) (lf 102265050841116) (lf 55528894275619) (lf 55528894275619)) (node (lf 113813212455107) (lf 8634058111277509328950) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315742797) (lf 134701986283568) (lf 7315742797) (lf 7315742797)) (node (lf 3473755) (lf 855774093852000292) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122439) (lf 774704900767711243) (lf 8781695125257353756746) (lf 1122439)) (node (lf 105564995961004) (lf 16643981364) (lf 105564995961004) (lf 105564995961004)) (node (lf 941365585509941392) (lf 981901273710936148) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974903) (lf 7231799291609604079624) (lf 974903) (lf 974903))) (node (node (lf 14026940553) (lf 102261292744715) (lf 14026940553) (lf 14026940553)) (node (lf 12684992669) (lf 136354877866086) (lf 12684992669) (lf 12684992669)) (node (lf 122610379350171) (lf 1130488178260787212) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260681) (lf 828753600296828940) (lf 3260681) (lf 3260681))) (node (node (lf 119859250946194) (lf 94564711235608) (lf 119859250946194) (lf 119859250946194)) (node (lf 954875284611965122) (lf 918844280247222324) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1892455) (lf 1130534358689366042) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 7674584207470803320854) (lf 3359035) (lf 3359035))) (node (node (lf 10847144912193109417990) (lf 837755296490618908) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388921869) (lf 900822186766958650) (lf 44535388921869) (lf 44535388921869)) (node (lf 909391) (lf 134706147819630) (lf 909391) (lf 909391)) (node (lf 3457381) (lf 1044936279760633894) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 286731) (lf 3424627) (lf 999895880608301104) (lf 286731)) (node (lf 128655344107682) (lf 8043645193033766928412) (lf 128655344107682) (lf 128655344107682)) (node (lf 130306155323589) (lf 8633995066380284166208) (lf 130306155323589) (lf 130306155323589)) (node (lf 7047094321) (lf 138002265882694) (lf 7047094321) (lf 7047094321))) (node (node (lf 81000833945388945089052676) (lf 13422878792) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1499191) (lf 136351925076026) (lf 1499191) (lf 1499191)) (node (lf 48933972369429) (lf 1117015860944076896) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056427) (lf 101164197134344) (lf 2056427) (lf 2056427))) (node (node (lf 46732801122323) (lf 116554944118795) (lf 46732801122323) (lf 46732801122323)) (node (lf 1581121) (lf 864785693166534700) (lf 1581121) (lf 1581121)) (node (lf 14832803997) (lf 1130494775867523092) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 999876089399001100) (lf 3293463) (lf 3293463))) (node (node (lf 8117414155484147122316) (lf 981890277923356696) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 48933166964745) (lf 1053965465221333044) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121032807) (lf 101166210785318) (lf 8121032807) (lf 8121032807)) (node (lf 3211591) (lf 792718201510559770) (lf 3211591) (lf 3211591)))) (node (node (node (lf 873787397950718084) (lf 3473789) (lf 127555697705030) (lf 873787397950718084)) (node (lf 130304007577765) (lf 1035913683048103964) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302214727) (lf 9150639008433912496192) (lf 5302214727) (lf 5302214727)) (node (lf 2023669) (lf 1103512764146368586) (lf 2023669) (lf 2023669))) (node (node (lf 647185) (lf 94561490010123) (lf 647185) (lf 647185)) (node (lf 135802505322647) (lf 128656283091016) (lf 135802505322647) (lf 135802505322647)) (node (lf 16577716375) (lf 1130493675550572552) (lf 16577716375) (lf 16577716375)) (node (lf 1941693) (lf 8560226073697495678984) (lf 1941693) (lf 1941693))) (node (node (lf 1237015) (lf 837755296490422296) (lf 1237015) (lf 1237015)) (node (lf 9445602264933595545776) (lf 8634058105779951190060) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 193520556818520) (lf 1103509461987557396) (lf 193520556818520) (lf 193520556818520)) (node (lf 3522845) (lf 828753600833699860) (lf 3522845) (lf 3522845))) (node (node (lf 1335331) (lf 119853479051288) (lf 1335331) (lf 1335331)) (node (lf 127557309112516) (lf 8633977046484216512566) (lf 127557309112516) (lf 127557309112516)) (node (lf 1630363545496281162) (lf 1103512761730449446) (lf 1630363545496281162) (lf 1630363545496281162)) (node (lf 3391829) (lf 747687702794911780) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000375941) (lf 9060122648) (lf 999906875724726340) (lf 10000375941)) (node (lf 1564847) (lf 136350985551916) (lf 1564847) (lf 1564847)) (node (lf 6510223437) (lf 9150539935839179931724) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 630578719320277000) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 837769595309211702) (lf 1187857) (lf 1187857)) (node (lf 1414164371814629402) (lf 14630551642) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526426767385) (lf 1130517864806744072) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227907) (lf 8559955859918876213260) (lf 3227907) (lf 3227907))) (node (node (lf 50031738740763) (lf 14630469656) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042054213) (lf 900822184887795764) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772475619) (lf 1130534358420930582) (lf 15772475619) (lf 15772475619)) (node (lf 3178801) (lf 936830091722801172) (lf 3178801) (lf 3178801))) (node (node (lf 10773348923200854310916) (lf 116558702215196) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129206375243971) (lf 9150593966940080570422) (lf 129206375243971) (lf 129206375243971)) (node (lf 892973) (lf 1130534360165761072) (lf 892973) (lf 892973)) (node (lf 3211615) (lf 936838888352776228) (lf 3211615) (lf 3211615)))) (node (node (node (lf 9739988966106397196292) (lf 864776894657298443) (lf 8781695128555888640080) (lf 9739988966106397196292)) (node (lf 1466419) (lf 116560447045686) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 9150593983432754987092) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 828747002958528520) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 981890277923356683) (lf 1204243) (lf 1204243)) (node (lf 4362592315) (lf 954857684640104492) (lf 4362592315) (lf 4362592315)) (node (lf 122610245066907) (lf 1103478675124649996) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195149) (lf 828759097855049740) (lf 3195149) (lf 3195149))) (node (node (lf 156132597514260) (lf 102258474123288) (lf 156132597514260) (lf 156132597514260)) (node (lf 954875284410613892) (lf 1117002666804314164) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029808136231) (lf 1130500274499485732) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506491) (lf 7674638250666331865110) (lf 3506491) (lf 3506491))) (node (node (lf 819750800901554310) (lf 981870486713958428) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928820162573) (lf 8633995063081749282874) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407411994799) (lf 138001460543550) (lf 131407411994799) (lf 131407411994799)) (node (lf 3359083) (lf 936839987327451174) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548899) (lf 3408249) (lf 999895880608448560) (lf 548899)) (node (lf 59926672416781) (lf 9150485866255372320796) (lf 59926672416781) (lf 59926672416781)) (node (lf 121509793800333) (lf 8634031095177303195712) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657385142991847472) (lf 16845045830) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 112711552868493) (lf 14227767307) (lf 112711552868493) (lf 112711552868493)) (node (lf 11437512780695877238806) (lf 119859653066816) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12544308436063486623764) (lf 1117019159478976612) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2105595) (lf 855758700689211400) (lf 2105595) (lf 2105595))) (node (node (lf 29139004465157) (lf 119853479051275) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115691421881) (lf 900814490185564204) (lf 106115691421881) (lf 106115691421881)) (node (lf 6510338127) (lf 138001058529300) (lf 6510338127) (lf 6510338127)) (node (lf 3490073) (lf 8781559983183671934988) (lf 3490073) (lf 3490073))) (node (node (lf 4228112407) (lf 954873077803057176) (lf 4228112407) (lf 4228112407)) (node (lf 44535120437257) (lf 136347495727156) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738633) (lf 1103489671985922086) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342663) (lf 909828290133966874) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 1044949475108126800) (lf 2483101701)) (node (lf 1433647) (lf 11543150636) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 9150539933640156676168) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 1103509466014089296) (lf 2007219) (lf 2007219))) (node (node (lf 385031) (lf 918828887084204043) (lf 385031) (lf 385031)) (node (lf 9076626847213796245654) (lf 123158993305676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16510501014) (lf 1130500272620437512) (lf 16510501014) (lf 16510501014)) (node (lf 7449862207) (lf 5682263784414951669772) (lf 7449862207) (lf 7449862207))) (node (node (lf 10256632915856606773254) (lf 1008892084880637976) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5033746499) (lf 8634085127377715462188) (lf 5033746499) (lf 5033746499)) (node (lf 15101321437) (lf 1130488178931875862) (lf 15101321437) (lf 15101321437)) (node (lf 3162407) (lf 7674638249566820237332) (lf 3162407) (lf 3162407))) (node (node (lf 12013838499) (lf 1117015860944044056) (lf 12013838499) (lf 12013838499)) (node (lf 127557309112456) (lf 9150503894947532996662) (lf 127557309112456) (lf 127557309112456)) (node (lf 15906726091) (lf 1103489672657010736) (lf 15906726091) (lf 15906726091)) (node (lf 3539285) (lf 7674638258362913259556) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221666949) (lf 116557292929048) (lf 114355115524166) (lf 13221666949)) (node (lf 16040583343) (lf 13422362676) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573325) (lf 1008918473428697164) (lf 123709085573325) (lf 123709085573325)) (node (lf 958517) (lf 6051198663690790535176) (lf 958517) (lf 958517))) (node (node (lf 3288473609) (lf 1053942375476805643) (lf 3288473609) (lf 3288473609)) (node (lf 105016045559963) (lf 15033204832) (lf 105016045559963) (lf 105016045559963)) (node (lf 103972048137830297449857048) (lf 1130525561388253192) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3350935) (lf 6125012663782550487052) (lf 3350935) (lf 3350935))) (node (node (lf 102814874558611) (lf 15704342552) (lf 102814874558611) (lf 102814874558611)) (node (lf 97926681115941660810297348) (lf 1116994970222805044) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772442787) (lf 138001058578458) (lf 15772442787) (lf 15772442787)) (node (lf 3391797) (lf 909808494495481876) (lf 3391797) (lf 3391797))) (node (node (lf 11074289796) (lf 126454307012636) (lf 11074289796) (lf 11074289796)) (node (lf 8634058124478226456770) (lf 8634112154473037873206) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15906726093) (lf 16845832262) (lf 15906726093) (lf 15906726093)) (node (lf 3408225) (lf 7674638259462424887334) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9740205143287027277830) (lf 981870486713761803) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3557187603) (lf 126456051843126) (lf 3557187603) (lf 3557187603)) (node (lf 6107586579) (lf 9150621005030519259220) (lf 6107586579) (lf 6107586579)) (node (lf 2039929) (lf 6493992579054663139336) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 1053947873035026443) (lf 10134659219) (lf 10134659219)) (node (lf 4228341815) (lf 1116987273641361452) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675162) (lf 134699570216972) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211535) (lf 792710506137124876) (lf 3211535) (lf 3211535))) (node (node (lf 10537361557) (lf 119852807651352) (lf 10537361557) (lf 10537361557)) (node (lf 12027736542807803314182) (lf 981901273039798324) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407143526567) (lf 134701180829732) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375425) (lf 101165136805910) (lf 3375425) (lf 3375425))) (node (node (lf 8486322024707295297670) (lf 6863008536317934354460) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124496039062568972) (lf 9150539925943575281722) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 131407344681134) (lf 1130525565012131902) (lf 131407344681134) (lf 131407344681134)) (node (lf 3506539) (lf 8781559997477323096102) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 936853188446388286) (lf 1335429)) (node (lf 1351139264859242508) (lf 954848889621086236) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 8707854109071898132620) (lf 8634058116775067467840) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958547) (lf 134706147213382) (lf 958547) (lf 958547))) (node (node (lf 112711552966797) (lf 1106020) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015777091751) (lf 128655746220096) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112149942421) (lf 1130480481410842632) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105589) (lf 7674728314962298044424) (lf 2105589) (lf 2105589))) (node (node (lf 117108525670547) (lf 1053965465221333003) (lf 117108525670547) (lf 117108525670547)) (node (lf 141300197744825) (lf 9150503889449974857772) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321435) (lf 1130511268542185492) (lf 15101321435) (lf 15101321435)) (node (lf 3244315) (lf 6051207677487115059220) (lf 3244315) (lf 3244315))) (node (node (lf 15100780689) (lf 112156897542168) (lf 15100780689) (lf 15100780689)) (node (lf 57730333810761) (lf 7379535399074901999670) (lf 57730333810761) (lf 57730333810761)) (node (lf 16644907238) (lf 1103492970520854566) (lf 16644907238) (lf 16644907238)) (node (lf 3342667) (lf 855768597501820954) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630618117) (lf 3506559) (lf 936853182003937342) (lf 4630618117)) (node (lf 4228243495) (lf 109962706092076) (lf 4228243495) (lf 4228243495)) (node (lf 16040730831) (lf 1008916274405441608) (lf 16040730831) (lf 16040730831)) (node (lf 2023603) (lf 134706147213400) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723245044590002182) (lf 1008900880973791243) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12886417590) (lf 136353133035596) (lf 12886417590) (lf 12886417590)) (node (lf 66526963769429) (lf 1130507969201946632) (lf 66526963769429) (lf 66526963769429)) (node (lf 210014103650366) (lf 828743704692031500) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 48929945346069) (lf 11543085080) (lf 48929945346069) (lf 48929945346069)) (node (lf 15235326147) (lf 9150620983040286703660) (lf 15235326147) (lf 15235326147)) (node (lf 15101305041) (lf 138001058545686) (lf 15101305041) (lf 15101305041)) (node (lf 3309863) (lf 101165002440724) (lf 3309863) (lf 3309863))) (node (node (lf 15235080355) (lf 1053968763756265496) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 9150539923744552026166) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224444023324234498250) (lf 1130514568956166192) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3342681) (lf 909828290805055524) (lf 3342681) (lf 3342681)))) (node (node (node (lf 73735) (lf 128649974185995) (lf 127550328864838) (lf 73735)) (node (lf 4362477585) (lf 15033172020) (lf 4362477585) (lf 4362477585)) (node (lf 123709085556881) (lf 1117004865827799116) (lf 123709085556881) (lf 123709085556881)) (node (lf 991351) (lf 666607516339306504) (lf 991351) (lf 991351))) (node (node (lf 1187981) (lf 918836583665713163) (lf 1187981) (lf 1187981)) (node (lf 12685107373) (lf 15435874404) (lf 12685107373) (lf 12685107373)) (node (lf 1558297154224275482) (lf 1130534357481406472) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3383707) (lf 7674539165976971395084) (lf 3383707) (lf 3383707))) (node (node (lf 102265051635858) (lf 900814488306286616) (lf 102265051635858) (lf 102265051635858)) (node (lf 117111747322053) (lf 105559827677236) (lf 117111747322053) (lf 117111747322053)) (node (lf 107598678076773038304280644) (lf 909811794976522266) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522869) (lf 1044916484390453268) (lf 3522869) (lf 3522869))) (node (node (lf 56628540137507) (lf 7822194192156302082076) (lf 56628540137507) (lf 56628540137507)) (node (lf 1053962173263995074) (lf 7822284280641524072506) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1957999) (lf 138002669437008) (lf 1957999) (lf 1957999)) (node (lf 3539297) (lf 909828290939273254) (lf 3539297) (lf 3539297)))) (node (node (node (lf 109960827576454) (lf 11543085067) (lf 109960827576454) (lf 109960827576454)) (node (lf 12282388627) (lf 109963645616186) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 1035947767908565082) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988130267224) (lf 747672310840082440) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10403111059) (lf 954875276826345483) (lf 10403111059) (lf 10403111059)) (node (lf 106115691405487) (lf 8633895976193365557292) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305051) (lf 1103496267310956556) (lf 15101305051) (lf 15101305051)) (node (lf 3326223) (lf 1071957875780075532) (lf 3326223) (lf 3326223))) (node (node (lf 86322065875085) (lf 128649974415384) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535120453701) (lf 1117009263874179124) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071984270166999206) (lf 1103496268921569316) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3506497) (lf 82469278236694) (lf 3506497) (lf 3506497))) (node (node (lf 15772000419) (lf 7084387479601361141788) (lf 15772000419) (lf 15772000419)) (node (lf 130306155323595) (lf 1116994970223149114) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449976913) (lf 1103496271069052996) (lf 7449976913) (lf 7449976913)) (node (lf 3408241) (lf 101166881488944) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 286725) (lf 3539313) (lf 7674728336952530599984) (lf 286725)) (node (lf 102266259734690) (lf 7379562406379015110684) (lf 102266259734690) (lf 102266259734690)) (node (lf 121509793849485) (lf 8633977051981774651456) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315726417) (lf 1103512763743715396) (lf 7315726417) (lf 7315726417))) (node (node (lf 1155085) (lf 12886007872) (lf 1155085) (lf 1155085)) (node (lf 1387172460461703188) (lf 12483067962) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14698569875) (lf 9150639022727563657306) (lf 14698569875) (lf 14698569875)) (node (lf 1153058410315284664) (lf 8781442887394336833544) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7748434236364146507923) (lf 981901276059746388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565935583406) (lf 7379562415175108132908) (lf 105565935583406) (lf 105565935583406)) (node (lf 15101305037) (lf 1130534357749841932) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 909804095509413900) (lf 3211543) (lf 3211543))) (node (node (lf 12684861581) (lf 954865381221548056) (lf 12684861581) (lf 12684861581)) (node (lf 57729796874311) (lf 1117012562409111604) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274597) (lf 1130534359360454692) (lf 7047274597) (lf 7047274597)) (node (lf 3227973) (lf 7453223280784909303834) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 3391869) (lf 107764488273988) (lf 1335443)) (node (lf 12684992653) (lf 9150566931048665137180) (lf 12684992653) (lf 12684992653)) (node (lf 5436465223) (lf 1053947873035321408) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 138002265997386) (lf 811059) (lf 811059))) (node (node (lf 139275) (lf 16643981319) (lf 139275) (lf 139275)) (node (lf 100617327796375) (lf 123158724870216) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002017000365523092) (lf 1103466580228128776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007261) (lf 1044909887320539144) (lf 2007261) (lf 2007261))) (node (node (lf 116558232961156) (lf 10469212184) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953526449) (lf 9150539918246993887276) (lf 12953526449) (lf 12953526449)) (node (lf 1843297) (lf 1103496267847827476) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 693635712381304852) (lf 3440925) (lf 3440925))) (node (node (lf 15033958556) (lf 1035944469373550616) (lf 15033958556) (lf 15033958556)) (node (lf 114912455598217) (lf 864791190724673590) (lf 114912455598217) (lf 114912455598217)) (node (lf 61030076801099) (lf 137999850078246) (lf 61030076801099) (lf 61030076801099)) (node (lf 3244369) (lf 8560226083593100328986) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000343173) (lf 1105944) (lf 1044942872669372484) (lf 10000343173)) (node (lf 12819243183) (lf 11543543852) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 9150639012831959007304) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 1130534363923857512) (lf 1859763) (lf 1859763))) (node (node (lf 1695879) (lf 112155286732811) (lf 1695879) (lf 1695879)) (node (lf 16644571321) (lf 128657088397396) (lf 16644571321) (lf 16644571321)) (node (lf 66526963769417) (lf 1103492968507588616) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162371) (lf 7674512144379207122956) (lf 3162371) (lf 3162371))) (node (node (lf 50029725442067) (lf 13422362648) (lf 50029725442067) (lf 50029725442067)) (node (lf 55530505150531) (lf 100062269456436) (lf 55530505150531) (lf 55530505150531)) (node (lf 7181475939) (lf 1130517865746268182) (lf 7181475939) (lf 7181475939)) (node (lf 3457325) (lf 855765298966937620) (lf 3457325) (lf 3457325))) (node (node (lf 55528894341157) (lf 105563585773596) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416455883) (lf 9150566945342316298294) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742765) (lf 1130525564072607792) (lf 7315742765) (lf 7315742765)) (node (lf 3490139) (lf 7674728330355460833316) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1237127) (lf 85770967089180) (lf 999913472794493008) (lf 1237127)) (node (lf 97318457409680) (lf 102266795671606) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008921229322190992) (lf 8634058127770183745620) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7986798647) (lf 675614715594063880) (lf 7986798647) (lf 7986798647))) (node (node (lf 1450129) (lf 1053944574500093963) (lf 1450129) (lf 1450129)) (node (lf 864795044787617948) (lf 136355146301546) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 121510733439131) (lf 1103472078054785036) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293449) (lf 747674508655378444) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 1053936877918584856) (lf 1286173) (lf 1286173)) (node (lf 7822338331541218279556) (lf 954873077803057204) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029942616135) (lf 1103473179177041956) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391803) (lf 828753600967917590) (lf 3391803) (lf 3391803))) (node (node (lf 88859811120685952352403462) (lf 864776894657495068) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 9150485882748046737466) (lf 42336231399437) (lf 42336231399437)) (node (lf 909359) (lf 138004682702958) (lf 909359) (lf 909359)) (node (lf 3506533) (lf 1071957877524906022) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548875) (lf 3506547) (lf 909823887658270768) (lf 548875)) (node (lf 128655344124066) (lf 864776897073512476) (lf 128655344124066) (lf 128655344124066)) (node (lf 114912724033677) (lf 9150503900445091135552) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657385143260479568) (lf 134704133701702) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 81000834017446539126980612) (lf 13422362635) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638307581975) (lf 109964048269376) (lf 34638307581975) (lf 34638307581975)) (node (lf 46734814781461) (lf 9150621011627589025888) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056411) (lf 936849886690279432) (lf 2056411) (lf 2056411))) (node (node (lf 29139004497941) (lf 1053958868151468043) (lf 29139004497941) (lf 29139004497941)) (node (lf 175926223028272) (lf 8633941012189639344172) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832738461) (lf 1103478675661520916) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 7674755338759085572108) (lf 3326231) (lf 3326231))) (node (node (lf 2080595991) (lf 105559827677208) (lf 2080595991) (lf 2080595991)) (node (lf 57729259986953) (lf 1117015860944044084) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274569) (lf 134702523793446) (lf 7047274569) (lf 7047274569)) (node (lf 3227975) (lf 7674638252865355120666) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 3506557) (lf 130854232637510) (lf 1089541)) (node (lf 103915728511117) (lf 1116978477548732444) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989323) (lf 9150503904843137646664) (lf 6375989323) (lf 6375989323)) (node (lf 2056437) (lf 1130534361910591562) (lf 2056437) (lf 2056437))) (node (node (lf 253963) (lf 819749693805658123) (lf 253963) (lf 253963)) (node (lf 7010591510958326464662) (lf 136352864600136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16510599378) (lf 1103473177297993736) (lf 16510599378) (lf 16510599378)) (node (lf 1810621) (lf 8781587002582412951560) (lf 1810621) (lf 1810621))) (node (node (lf 84022336846697872777953286) (lf 864776894657298456) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1597507) (lf 9150566939844758159404) (lf 1597507) (lf 1597507)) (node (lf 193520556818512) (lf 1130531059751780372) (lf 193520556818512) (lf 193520556818512)) (node (lf 3178789) (lf 747678907909849108) (lf 3178789) (lf 3178789))) (node (node (lf 2617548835) (lf 1053962166686400536) (lf 2617548835) (lf 2617548835)) (node (lf 114362699776136) (lf 9150485880549023481910) (lf 114362699776136) (lf 114362699776136)) (node (lf 1630362445917470794) (lf 1130534359494672422) (lf 1630362445917470794) (lf 1630362445917470794)) (node (lf 3424597) (lf 7674593222366639472676) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074117765) (lf 100064618266648) (lf 1044942872669519940) (lf 11074117765)) (node (lf 1958063) (lf 12214255668) (lf 1958063) (lf 1958063)) (node (lf 6510223433) (lf 8265123241897275113548) (lf 6510223433) (lf 6510223433)) (node (lf 991349) (lf 7453115184498247565320) (lf 991349) (lf 991349))) (node (node (lf 1140957193) (lf 918834384642424843) (lf 1140957193) (lf 1140957193)) (node (lf 172627486793754) (lf 126458467762266) (lf 172627486793754) (lf 172627486793754)) (node (lf 12691792317210304249880) (lf 134699301928968) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3252619) (lf 8781316788803793485836) (lf 3252619) (lf 3252619))) (node (node (lf 85231410240267290920763402) (lf 15033171992) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042086981) (lf 954865381221548084) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007363) (lf 1130493676758532122) (lf 15504007363) (lf 15504007363)) (node (lf 3211569) (lf 81369766608916) (lf 3211569) (lf 3211569))) (node (node (lf 94569074278532) (lf 119857237147676) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314784459) (lf 1035927976699265078) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315693645) (lf 134702926594110) (lf 7315693645) (lf 7315693645)) (node (lf 3293535) (lf 8560226089090658467876) (lf 3293535) (lf 3293535)))) (node (node (node (lf 79791760533807327459983364) (lf 918820090991050763) (lf 1071984262045827160) (lf 79791760533807327459983364)) (node (lf 3691421747) (lf 119858981978166) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 1035944469373681748) (lf 6107603027) (lf 6107603027)) (node (lf 2023655) (lf 693629114103578632) (lf 2023655) (lf 2023655))) (node (node (lf 1543675923) (lf 1008911876090232843) (lf 1543675923) (lf 1543675923)) (node (lf 4362592311) (lf 981879282806980652) (lf 4362592311) (lf 4362592311)) (node (lf 122610245001371) (lf 1130500272888872972) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 792710504929165324) (lf 3244301) (lf 3244301))) (node (node (lf 156132597514252) (lf 105557411659800) (lf 156132597514252) (lf 156132597514252)) (node (lf 954875284611965060) (lf 112156897542196) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 108203214782563847118798886) (lf 134702523777060) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522875) (lf 792716003695263766) (lf 3522875) (lf 3522875))) (node (node (lf 1035923583015338118) (lf 85768618278940) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551661581) (lf 9150503897146556252218) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407344877774) (lf 1130514569895690302) (lf 131407344877774) (lf 131407344877774)) (node (lf 3391851) (lf 91265371258918) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 1044931877553242160) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 918820092602056732) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132676) (lf 9150539929242110165056) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657384043480219696) (lf 134705073340486) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 95118293049477) (lf 14630469643) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015777091763) (lf 123158187999296) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762974708232082422267924) (lf 1117021358502264932) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056429) (lf 855758701897170952) (lf 2056429) (lf 2056429))) (node (node (lf 46732801187861) (lf 1053962166686400523) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953575613) (lf 8265060173910305767468) (lf 12953575613) (lf 12953575613)) (node (lf 6510338079) (lf 1103486372243030036) (lf 6510338079) (lf 6510338079)) (node (lf 3522841) (lf 936825694213242892) (lf 3522841) (lf 3522841))) (node (node (lf 6375596055) (lf 1008916274136809496) (lf 6375596055) (lf 6375596055)) (node (lf 57730333745221) (lf 1117019159478976564) (lf 57730333745221) (lf 57730333745221)) (node (lf 8121032777) (lf 1130511269750145062) (lf 8121032777) (lf 8121032777)) (node (lf 3162443) (lf 936849887898239002) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630585349) (lf 3408255) (lf 127555697705048) (lf 4630585349)) (node (lf 3288719399) (lf 100067101294636) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 8265123239698251857992) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 1103512764549021776) (lf 2056439) (lf 2056439))) (node (node (lf 385055) (lf 954857684640038923) (lf 385055) (lf 385055)) (node (lf 9076653869361651826838) (lf 13691027532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16510599318) (lf 134702523547656) (lf 16510599318) (lf 16510599318)) (node (lf 210014640652382) (lf 6051198665889813790732) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12282159251) (lf 85768618082328) (lf 12282159251) (lf 12282159251)) (node (lf 6644359235) (lf 9150593961442522431532) (lf 6644359235) (lf 6644359235)) (node (lf 141302345490641) (lf 1130493676490096662) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211559) (lf 792714904183635988) (lf 3211559) (lf 3211559))) (node (node (lf 15235063971) (lf 126450683117592) (lf 15235063971) (lf 15235063971)) (node (lf 1044949476249731208) (lf 8043735279319965663286) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943843) (lf 134701986136112) (lf 16040943843) (lf 16040943843)) (node (lf 3178841) (lf 792723700276658212) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221798021) (lf 116553869885451) (lf 999913472794427462) (lf 13221798021)) (node (lf 1450033) (lf 13690830900) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 9150593979034708475980) (lf 123709085573321) (lf 123709085573321)) (node (lf 2040053) (lf 828743704423596040) (lf 2040053) (lf 2040053))) (node (node (lf 5435957257) (lf 1116992772206690358) (lf 5435957257) (lf 5435957257)) (node (lf 12819325083) (lf 126458870415456) (lf 12819325083) (lf 12819325083)) (node (lf 1794139) (lf 1103509461182251016) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 7010456379322219577356) (lf 3449251) (lf 3449251))) (node (node (lf 120407060603027) (lf 16643981336) (lf 120407060603027) (lf 120407060603027)) (node (lf 97926681115943860034904068) (lf 900825483422728244) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1053968771877191842) (lf 1130507970409906202) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3424565) (lf 936830092259754004) (lf 3424565) (lf 3424565))) (node (node (lf 94569074278532) (lf 128653330300956) (lf 94569074278532) (lf 94569074278532)) (node (lf 981897982156300482) (lf 9150639002936354357302) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15906726061) (lf 138002266783818) (lf 15906726061) (lf 15906726061)) (node (lf 3440993) (lf 855785095410728998) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79174032212100) (lf 1008892084880637963) (lf 79174032212100) (lf 79174032212100)) (node (lf 3959873587) (lf 128655075131446) (lf 3959873587) (lf 3959873587)) (node (lf 1745107) (lf 9150639019429028773972) (lf 1745107) (lf 1745107)) (node (lf 13872496543863466164312) (lf 828753600028393480) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10403094675) (lf 918844280247222283) (lf 10403094675) (lf 10403094675)) (node (lf 4228309039) (lf 7084369473998944649260) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956933029609626) (lf 137998105100300) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244303) (lf 101164465569804) (lf 3244303) (lf 3244303))) (node (node (lf 10537361549) (lf 123151745187864) (lf 10537361549) (lf 10537361549)) (node (lf 12027736546106405347334) (lf 1008922871206674484) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 135805726941351) (lf 137999715713060) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408193) (lf 855766398478565398) (lf 3408193) (lf 3408193))) (node (node (lf 12550791341) (lf 8043600157037493141532) (lf 12550791341) (lf 12550791341)) (node (lf 12249124497688531337228) (lf 981886980059775034) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 131407076245678) (lf 1103509464806129726) (lf 131407076245678) (lf 131407076245678)) (node (lf 3539307) (lf 936839987864404006) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 104465953390654) (lf 1597573)) (node (lf 11879686309) (lf 8486457122796149047324) (lf 11879686309) (lf 11879686309)) (node (lf 8707854107422429315212) (lf 9150566950839874437184) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 138004682096710) (lf 974947) (lf 974947))) (node (node (lf 774704907479523460) (lf 819211) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 105015777091735) (lf 136352327729216) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510330671253) (lf 1103463281693196296) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105581) (lf 882780299661443080) (lf 2105581) (lf 2105581))) (node (node (lf 117108525670533) (lf 1117015861950873696) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953575601) (lf 8043735273822407524396) (lf 12953575601) (lf 12953575601)) (node (lf 123710025195727) (lf 134700107087892) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277083) (lf 828744804740546580) (lf 3277083) (lf 3277083))) (node (node (lf 15101075613) (lf 1117004865827602456) (lf 15101075613) (lf 15101075613)) (node (lf 48933703852041) (lf 8043618185729653817398) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638249672) (lf 1130514568285077542) (lf 15638249672) (lf 15638249672)) (node (lf 3375437) (lf 84668301492250) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2483200005) (lf 3539327) (lf 1044939574134636606) (lf 2483200005)) (node (lf 7449468967) (lf 112161729380396) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 9150593976835685220424) (lf 14966972619) (lf 14966972619)) (node (lf 2056419) (lf 138004682096728) (lf 2056419) (lf 2056419))) (node (node (lf 1187975) (lf 94564711235595) (lf 1187975) (lf 1187975)) (node (lf 136352328261814) (lf 119860995244116) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287332377) (lf 1103489669972656136) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249018081) (lf 7010429357724455305228) (lf 17249018081) (lf 17249018081))) (node (node (lf 48929945346057) (lf 426008) (lf 48929945346057) (lf 48929945346057)) (node (lf 14161633475) (lf 9150638997438796218412) (lf 14161633475) (lf 14161633475)) (node (lf 17248821457) (lf 1130507970141470742) (lf 17248821457) (lf 17248821457)) (node (lf 3326247) (lf 909828289731313684) (lf 3326247) (lf 3326247))) (node (node (lf 1466531) (lf 94568469331996) (lf 1466531) (lf 1466531)) (node (lf 99739700883462732043010058) (lf 8265123229802647207990) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941613) (lf 936845487368699952) (lf 1941613) (lf 1941613)) (node (lf 3359067) (lf 936849888569327652) (lf 3359067) (lf 3359067)))) (node (node (node (lf 188423) (lf 136348502523928) (lf 936859779073704010) (lf 188423)) (node (lf 11215908654132681342992) (lf 819252) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085524113) (lf 9150621000632472748108) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121147495) (lf 7674512142180183867400) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940557) (lf 954865384644313146) (lf 14026940557) (lf 14026940557)) (node (lf 12685107357) (lf 15704342628) (lf 12685107357) (lf 12685107357)) (node (lf 1558297154224209946) (lf 1103463281961631756) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178761) (lf 693631314334793740) (lf 3178761) (lf 3178761))) (node (node (lf 119857237680274) (lf 954857684640038936) (lf 119857237680274) (lf 119857237680274)) (node (lf 112713432342661) (lf 1035933474257109044) (lf 112713432342661) (lf 112713432342661)) (node (lf 107598678076773038304280612) (lf 1130514567479771162) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359031) (lf 7453178242589612261398) (lf 3359031) (lf 3359031))) (node (node (lf 10846928735012479320070) (lf 8043555121041219354652) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1053962173398212802) (lf 8043645209526441345082) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449960551) (lf 16443179096) (lf 7449960551) (lf 7449960551)) (node (lf 3375461) (lf 936849888703545382) (lf 3375461) (lf 3375461)))) (node (node (node (lf 109960827576452) (lf 1105972) (lf 109960827576452) (lf 109960827576452)) (node (lf 12550824099) (lf 112162668904506) (lf 12550824099) (lf 12550824099)) (node (lf 1794259) (lf 1053962166686482522) (lf 1794259) (lf 1794259)) (node (lf 136905775456441) (lf 7010555456314998652936) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013723795) (lf 981896874993221643) (lf 12013723795) (lf 12013723795)) (node (lf 106115691372719) (lf 9150404810258172526636) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832853205) (lf 1130517865075179532) (lf 14832853205) (lf 14832853205)) (node (lf 3178773) (lf 7453340366678639755276) (lf 3178773) (lf 3178773))) (node (node (lf 121506572230797) (lf 136347495333912) (lf 121506572230797) (lf 121506572230797)) (node (lf 48933166964805) (lf 1008926169741606964) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108013067185963174) (lf 134701180977188) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3522881) (lf 999881586957139990) (lf 3522881) (lf 3522881))) (node (node (lf 15772115117) (lf 7822257242551085383708) (lf 15772115117) (lf 15772115117)) (node (lf 114912724082829) (lf 8634112156672061128762) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976881) (lf 134703328460868) (lf 7449976881) (lf 7449976881)) (node (lf 3441009) (lf 936849889374634032) (lf 3441009) (lf 3441009)))))))
set_option maxRecDepth 524288 in
private def p34005 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48263468255240f10f42fa47018e02208c37052058c9e09c41668765106a204c33c50a7a14e32a2901c43d01954806348829f0615476606d91d8a3ff09548fec68d0be945960339164a3f7006c8a851f98bc22b8a8cec24d0d221a34105820f042206b48ce51f790221ce28fac13b025d47ce06a80d119391b8e40886e2a3d301848f451f180be04c28d8c05f236147be06c80bca3db20d43b251eb808e01e28f4c03300d9479e34886430c6e45f415a830aa3cb367c2b68e0ca3c7208c37651e19aa215b46ad50938c561a4c8498808a3bf1b7435d51b3a3661ce28eec0bd011a476e37988210dd54766022809e97ff1a4434685e117fd475e022804703191b2601886d300e2078436f80150d921e2c1b951c78872471a8d5c431086a383236ac795017a1b5437e46d38e6a1cf436486d30dbe1e4c8d551d58dee02f2367c0bd0de61bdc36486cf0dbe1e3c8d5d1ab00e1474e05e83730dee4746408878ea39f1cf43e88792a39b01840318d9aa39706b410751c98ada47128e3c68f0d1a45b28e2c33506f1470e013820ea3830184348868d03be06b48dfc24d041d46f60cf8524a31f463c8af51bb80da0014097474f8116097c37688230e9d46e60238076a36f10e406551b590221c228d9c8110ded46c605e86f70d9e1c2409a51af8c0a33323a8c6d30ea1351e3028d46a35b18146b051ab80120dca8d4c0d901aa33328d1c251234545660c09158a34f2084382517b80be45ea8d2c25100d20a740f6471f8ff21c7a8d1c6910d1a06e410751a1853a0c128cfc28d061a43aa6f3c24d22fa379a8cec23700c21a4405e915b0dee0c3436783050e720a340ef5171a2e21cd28cdc17722fd4666027919783620752875c25f21d6077a8cac8210e69464e8c1918ea323208c38d518f8d361a5c348868d046609348c4518d846646260d9820ea1630f84347840507fe387c7048e3900c6109c198837d2312390c21f85250a4e42c28c5c8210f15462621380630326461e05e86f70d9e1e3c1b8518590461bd28c1c691048e460618f8306a2ff1a443478160a2ab190c31b806700d20ad48aa517d8d220c6c183517b81e645e605e86f70d9e1c24098517781b601da8bac0f502711c2e38587f90e7545ce097806d0e0a45c641086dea2df208c380515f8d221a348af516d87fe0f6a8b5c6d30e7945a641b916790521fba8b2c29f0271458e39e80bd0da61bea8b0c6910d1e45728afc24d041507668528e4283a3074400e81d8a2bb03f40b2515b84be02f43a688210de54566026809ea2af10cc70f51558d22031418548018c221b6636c8800a2a7420c33b50a180964282419c6b90dbb20cc36e8825904a1a4a8a8c0e100ed453e348868f02c9421e32e9086a29b19641ae850b0941448e8918764a297196434341bd837606f432551498cae166434146db892a1ecc33d86db1039451e0498420a28b0d142105143829205b28a0c8130dba20cc89fc65d0d7544f640a875590521d5289dc307227303040d547578d2614bc3ab8826a26f19b432b86c105761a1a89ac6210d7544ce3be8310a26306d4016512f8dba20cc896c6650d7544ae188829322531dd43afc8350ebd449e29591258f5a1d5e41487d48daf1d5c18886d70ef1448e41a8752a2430a1c86bc69321ae1d5a88fc64f0cf52036406862aa23b1c9c3d7c8190f5d1c5636d8714a237014c0e951198f8e1f6c3b647bf906a1efa88bc6d70ec60a4a88ac4dd0c561f0c40c880ca2271a4416c827f04114446393910f90321d5a886c0270052155a885c2e30d6144261268206a20f097418951058496082223ac46f08ea0d4400b878310421b1a881c5d50a020f3c20b51018d6e183c41988350ff543fe295846b902e20643eb446188c2030c23550fd803600a41b350fb85b206cc87cc24d041143de03280e300ed43d607c8120a1e703d40904c5998b243c62c3859118bd316662e858d18b143be8778ea9070e3a92877c39d1d5a0e2c75150ed8242009c0ea50eb8e6a20843a650e981861492344c66b0d11439e17086b0a1cb030c0d2439d873a0e14753407980ca038403c4001801200140008427070a0dc409890e38f2243863fc870aa1bf031c01650dd8b92436e328856321b31a4c3f190d7903220aa0dac1b5036e192a86ac43f07bd434e3358682a1a303840d150cf8886032a866c50708391a2e360868aa19719a434450c98a2614ba863c0e10349431607090c380ca01da3e5c8210f95048e07a8122a183141c21050bf817e06a285ecb1105ba2f8a85dc065075601ea85cc539216f10ec23450b580ca0ea403d50b381ce0c9c13450b186e242be228878b10421e92856c2490bed12de25b863b096142ae29f853d0d6142a629b85330d61429e66484d919a9427e19c909ea14b14e4851c43b0a49428603280e5074e01e284fc3f9213b10e41eb509b8d260c3c41388290eed426628782e50d61425e28786b0a12b1a4c3df9093906a2092848c1b9040d423e32786790abe20543f0c8290fc1423610c908b8d261d1c401882c88bf115c22f80caa113193c32e857f0b0616142ee90878cf2421635c90839026420641a8832a0ff04140af507d8c9e198433d447d88f611f4016507b8b9a096c30b507984ee0bac16550778372092c0fa50758b960fc2839c25b0b9a086233bc64f0ced41c6225844f18ad) (ReplayFast.packedGroup 6 0x36a411f856d1c521cd46fa81911c0538a65188d0101aa4a1c1218dc69c07380c3678e189c071a3c70c83830712380c84f8e329a0328c471480d5019e371c68091c984864922714c14b1462390c71491c91bea1cd602e868d0d2248ac126915f1b52083c1858307042208fc0d6828d061a077c39a88210e9a097c93a51c9a45628c46d4814b1c8601748e48e188b4f169c84951c98862020c0c88241017a1bdc408878f239149e62b6837887774a1404583bb028f051c00b51c7a30637ca858cded060e0c646ea4de98d22364c8e383069baf1a3c346843901d649e41ef4a31a456052c8588df91bae455c0c980830d1e1a3451880c9046a093412183df1bda364c6d983390ada035493e8de89463052c8588df91bae1a449438a3122c608ec11f83071b16471e18c8d9094631a3c3468691041e00ac1ee83e107be10e410582110c6e18fc2c191570326020c02e80bd0de6208437592852506027434685e10bc62ffc0a48a309bf3379c6fc50b19bae42c4064823504864a2c06a80d719de471c6e1528b82961a343478dd707be0ce48ab81930106017405e86f310421b7c35a928980ba387c7048037070601c2858cdd7250e48ac85852878d1a1a4406680d5019e035c1078023019610e46e1924919fd42c60a582e922c6375c8ab81930106017405e86f310421bac35a90b0a50b00c4047528399fe33ac67b838924ff15b436750b181061a3c34686910416083c108802b03660f746c383e1216200d40478d069baf375c0a584d91c5e093435a8deea4f7030c1344dd78296136471791570326020c6eb80d5019e36f49248cfaa4ef18146de4dd780ba1a34348922b041e367c0d6823f23ca2f7a0a5d26f049e49ec127814a8d8f109402e83350d8d360602e86c787120dca0a5cdd71c5238cc70c8335071249fc6fa86911c66035c041805d0d1a48ac1078da9035a06cc6c0803500e21b7c41086c7002e052c93b527f9bae38641c4842501ae020c0c8927ea50315942f8527f80ba1a34348922b041e36a40d9823d24c63602677c0d5019e33ba930d261017949f61c186ce9baf093c34685f524fa136431b86410882375c25c527d8d1a481c93e52718d1a1a4410780230d361a5c34686910416083c06581b324e149f626c8193010649bc711842924ca383293dc43d23f949e601280caa4ef38cc2128083233a49d68c18dc69baf37bc12a8dd6a40303740654dd7a402375a939d26f1c1949c606f8232a4df1a44346824f041e00ac347844107bd49b612780caa4cb017434686911c4648ac12780d724c949ae21e92698d1a499e12785f4a4cb083c1c48d9f036608f46bd9263817a00d4930c6f70dc601c292fcd07238e38e237ec6fd0179497635a8e28a4b7387c35a8e18a4b31b8c3d346cf80ba1b3a92bc6d506ed46ae8d58e1f085a38ba92ac6f30179458e8b1823f0482364a8b1cdaf047a37e25efd16303c1202e414880b0c552e7e1778b9e974b1a3c3488ba505ea2f7a929c0530241494602e803500d946ee91f8d86a2e718dc32084b882c700c40198ceb02c63432386c05d0e1a1f4439e81df0022001c8b9470d80ba1b9c38691baa2af10dc8ab51b3a36607925cfc68f0d220bb45cf524f8d22091c1855189a36a1c728c2c017017a46143654d6d8d1a1a448c48d6ca47f06cc91f478790221e1a926c0f522c9492e3b98794a4931a3434882230415491e12485f4a48b060487951dba3b602f2921c04f044a073e0d981cea3431a448d05241a4160c4a91fc68d0d22087c10651a58362469291ec05d019e022c037923b8dc61bba91cc691246f091c18347c18c9e1f0291ac2ed061d48ce34d86970d1a1a44918c233245f090c107522d8c461aea915c68d0d2245d23b3c8290ecd48a602981d4a32f014c8cb5227864e0ac2912c0e704d1488e3b986f0a443460c6a9521f80924312905c8170ef145d60dc824b041d44d633c8d558d26205441488269a7f019402391509a7b019c8ba46db8c9e11bc26286da8f83197433c4765804e006c0ea467b906e18be41487c088d71a443468a8b08d62a74176831124161dda235c46b0c5e355c18d8d548c5f11ac3b2868f0d1a2b44452869102ca058400d80f7033e066c4aa8ad900ee144c317852d027e04f4650462f8a261f543ec88290fb61f0441e913509b911ae3b2812d0d1a1a44545868f15a2190c31b82e905ea29dc15982bb12aa2b9c531864f0cba18bc0b0819f15b2144c265852d08d619ea40bc819102d18be3468691151609c432e864f0c5e19ec40a88290ece0b42317c68d12aa1d9445286990c5e190426284cd027e2b1c5568ca909420d848a846fb8df602f23b2c68d0eca298a69acd5722c234fa3b2c68d0d222a2c13886550eca0a1c08486990c5e19044aa811309462b1a3b2cd3d0d1a1a4454582710ea620d43b282cd05da2a749068a770eba1e0440f86550d3218bc347864105762b9c4aa865d0cf6131426584cd158e2b6455684a30942067c1b0816121e634d269ecd3d243b45846aa47ad90521eb2905c8290ece482a90dc65504e20a1a905c68d0d22482c54551ada14a46b290ccd650d6a358a90bc5650bdd48561388284a4271a34348820d2423009c8a741638d1e1a440b1520f8d1e1a44018803319e634640b1c0f702fa058a906c27705ea0b328acc0dd22b1482e166827114c5)) (q (ReplayFast.packedGroup 6 0x1e6437988210dbe110c21f8147238e38347148e27077d471e041819100ba02f493f91ba829b05346f691c7029a340492d522380ba02f437988210dbe01c40038bdea3fb039c0d251c7829a37b40a6805d028e471c92d51e59b521ad46d751c78322108c06480830d1a1a442208e0d1b3608f405e86f30dea208441186eb0f3233de71483bf001247241058cf70422023a714c3e5239233da713c05d001201c20a6c08300ba109c1c4814d1a02458c7148df50326389a714c14d1a02458c1c48427010601740c88e27817a1bdc408878f1b2d33ae8e48cea9b2f0dc41bb832f066a45548f28e2e829b0e24213808300ba05346fa8d930326365c6fc91630ada495a6cbc0c9084e051c041868d088237bc19a871b0f2b4a04363471b8f1a208c3cc83bf07ca11168e48cf2829b109c223808300ba06440a69163088a02f437b88110f1e1bd4411871b0de620843d2819101860e24213814701060174347868d06e20cbc00983dd02a20f840b384510a4e06920a6c441032203241c48427010601743468691029602f411e8e29066a4724105837119d608443ca83e524464a120a5c05d0dee20443c783710322020c19a8e28828f052c6cb814701aa035c6bb91832521051e0a3814d0d1e4a1c0a543d5a3fe37e20a3c14d1b2e051c6fc83d523064a721eac14d1b2e37b20a3cd97028e05348ff8dec829b052c6cb83d5029a468c6bb4de9817a1bcc37b882110221b7c3c7806f17ff00241b8414d87aa37a40a38d970296020c02e868f1c4e37e421a8da717d61e3c40886f7017a053485286370c7e160c6d1856d17fd35de3478d769c4f0f540a38d9702961a3c8fe82551aef42946f943d59bd2051c6cb83d524f24a6c6fc43d58712109c6f4868f0296051c29285271b2e020c02e92691bf22fac6bb814d017a49dc1ea4d778c6e18fc2c18d769bd3051c6f480e7252537a66cb814b1bd21a3c85291c69b4f10d402e8da7065e0cd48aa91e51c4e0dda8aac68f0d1a0f7a858d1550195369e21a805d06e20de41c6856d1b4d37a66cb81471a0237e46f4856d2306364a6f4c05d028e052c34785250a4e365c6808df9071242c41ea84350c6e18fc2c180831bd22ffa1eac4350d1e1a3437986f7104220443d2878f08a20dc41bb83e1065e0f548f250b18712365c0a38d011bf210d431b863f0b06020c02e833506e21e3c40886f7252e37a60a680bd046a08fc6f441479b2e052c2218df9028e4a54858929d8c0a36e2858c0c90d22365c85881479b2e052c2218df9087618fc31b868d028e37cc8d18da30b0615b48fc529ba3464a663028db2a52f178c5ff52778dee20443c78e0987120174704525f817a1bdc408878f0712382619a8370828f48ac0a58443028e365c6fc843f084618fc31b858317da05346bbcbff0ada18146c54bed97d635dc93b4beb847608fc6c54147a456365c0a584431bf210fc21d863f0c6e160c0a3925f17d647246cb918319e52fae34c8697010e0f9420e868d0d222fb42f48bea828f108c041814d02924a5c70491c91b2e052c2218df9087e108c0a38ceaa52f365c0a584431bf210fc2118d9f028f08fc0a34e0980620cd41f2808d0dde20443c78e08a52b10ec7084d978296365c06780d701aa4a3c948529380d2091406552918d1e42946e1528f8d1e429467fd1c919fd4a368e48d06a5170e542284e01871a0e0c700527d8d1e4a1a93cc68d24f928c60c880831461389e1c68e26a4bf47945ff47ef8fde20a441b86b6a42f10ec2218e389c1301749464d978322052c041868f0d1a1a4490b843f07b60f7c1f0802b0672365c937820f041a090c1088e092516387a704c435084e382492f9289006e48ec0474d978d1e10fc34683df06720cbc01582e900ba1a44915926f041e458c12180bd0de61bdc41088110dbe1e3c944928b00ba0dc41bc83830ada365a90bc14b0d1e485c93c842b086242947115279a45649e2946c38906e149e690b82410322051c93c814b251736e43478605250f429470852798482020c0c8805d017a1bdc40887390f1e35dc6cf91e503c200541bc4d778106017405e86f710221e3c19a83bb1aee0dc26bdc6f310421b7c02e868d0d22083c0d98d69006a01c46bbc38d1b4d0eee19a805d017a1bdc408878f24f1051e041805d017a1a343488243247e4724105820f042206b40a383bb1c1933a607380ca87771bd441186cb0de62084375808300ba35dc67b80350775051e041805d017a1bd441186cb0de620843758ce9006a1cd46cf8ceb066a051a39ac05d0e6933a637a88230d961bcc41086eb010601746bd8ce9066a00c40a3c1470115485e0a592170d1e38bc9438425214a38e2943d22b05d2458c0c8808300ba02f437b88110f1e387c941c335250638fe1c68e3ea50701741b851bb8dee204439c922b1b5e0ba48b1805d0d1a1a448dd8243035e083c0ef8023004e0a3414781391a99485e3468443242e49f612985f4a42f380c9239265242d49d6147870ca4cb4994706842524d63842932c42d084e49ac7115247847208f46c5521788860644041805d0d1a02f437b88110f1e1ce492392172493017434686911b36093c10781ad03c1491e221805d0d1a38a419a921706f138a693592649c07110c680c68d248d28c6079828f23611cd62b68bde8297052c5188e431a02386421a80832456) (q (ReplayFast.packedGroup 6 0x1b2691581471aca09041c480d7084635442b686c899d710fc67546c9828e01748e486c919c933ae0a39218888b051c347869104922ffc3ca84451aae37cc0b2802119d2051c69a8d570d1e1a440b280f71a3204ec907805d084611046f78ded066a33aa222c68d049217d45ff81470c6e19042218d49088a2e965d28d609a9309245f64ba5a2c212e2222d22b088209245d282490d1e1a343488807028e110c36a842317fe1e54124868d1aa208f42224cff82ca00846744ceb871238a40374c83a3161b7a5ffc43d1a012fe60a3868f0d1a1a444038d5697db051c347868d0d222fae4038d5a974b051c347868d0d22357c403d1c302c91b560ca81991a9245846b14445a502052e02e80850daa1b1a0a3c1470296033406a80d7088a201c6e18bff04aa10f48be90b0900f460c222474d900e1e043bf8312888b052c06a80d70e9a11149488bea888b052c06784452456052c0678ceb01ae4a3c3a6928d028e1d3431f86370b06383492d474d974a10f4680814b01aa035c3a64ba582961e5606b80cf01aa33fc6e1414d973e2e920a5c14d0d1e1e548ab814b03b210d48528e1883b31a3c0ec414b829a455c0a58e391c6610d493e4795829a1e3e21192688e9b370c1279270829b051c3a6814d1bce1a3c34685e115a105360a6814b0e9a0954904869106160a34183830d00ba1a34915915f041e368c10881ad046e43aa3a6d22b0f1e37b43c78d9b0f1e052c6b4808300ba2fb48b1814d028e1c6c2f18e1e8e3702f437988210e9a1a34348871b17be0a340d68b9f041a084412f478f8c6e2fb431f8583028e1a3c346878f1906364a3c7c14b17da35a4041805d22c602f437b88110f1e1e546d78da7019235ea3cac14b17da35a48b187950c6e18fc2c181470d1e1a345fc808300ba02f437b88110f1e365a3cac14b17da35a48b1814d0d1a1a44064820f0f2a082a6b4c1911aee38425f6d26b029a052c34686911b4637cc11e824f041e082c0c88795835a08446b4414d829a051c3ca8bed17ff36e48d18d8b238e37325f6c79505d2052c0a68dc30bba10f41ea4795829a36e40a68db30322020c02e87951b9a090405e86f710221e3c0a5922b1b9a370c5f5843b1b4d1e560a6814b24d6370a0a5c14b0856109c21292731c3d052e5f6879502962ffa6b4c08300ba02f437b88110e72051c8ad81df051a2e7a5ffc6051c3d2fb60a6814b1b711e560a586910f2a09541858bed053a37525f6c14d1b7247fc04184431b3638640c9919c8f2b48ac0a592690106017434680c9088638446cd8ded047a02f437b88110e724a04924414b829a051c347863f0c6e1a343ca814b2346379c2c1860517f2362a0a5d22b029a1e540a5808300ba458c5f680bd03224a646fc4bed8dee20443c78e0897d736cc6e686b51b8d1e560a592688f1702f437986f71042204436f878f17fe01c20a5d22b071205340a587950f1606446fc86051b6601746c58d710ada1b4a3c5c14d02961e2c3cad16317d6379a3c5c6970d36053434680c90d22052c105820f036608cc015808300ba02f437986f71042204436f878f0f161e545f692831c5d1e56347868d07ba101430292888f17362c6b68dcd035e1cd20a5c0c9029a01743488443029602dc0c98e111b52371c183830b061a0a34064868d0d22083c10581ad042243aa0a5c6910192052c2208389029a020c02e868d041e06cc7118dbd046e367c6b4803500e21b7c410878b0f2936f6064814d00ba36f46b68335006a38fe0388e298dbe20843c583709c471a340648691060e0c34105821100ba02f437b88110e72456c6b8c0c90d220c2c14691c11b15052e22080c907120534041805d0d1a1a4410781b30296364c6d98d71046e498a0a5c389029a020c02e9247029602f20a6d22b029938460c881931be93836347868d17f11c6e8d980bc829b460c38d8147029a34046f68df9238e364a0a6c14d0e3637cc6c981470d1e18fc31b868d087a37b42c18c8397f237e238dc14d0e36108c6418d0124fa10d48d58e390486375a641cc8322ae390c21a925a9907108c680471b8e3605346418191010601746809163017a1bdc408878f1b2e369c93e4d9780ba387c71f8d969907051c347863f0c6e1a3421d8443242e4a547148da28e371c6c68091e50322020c02e871b1a02458c64180bc99ef03ac70a4c83828e1a3c31f86370d1a160c92d91bb17f315b4641471b8e36458c92d863f0c6e160c8f281910106017405e86f710221ce406481470d1e1a343488cf70ada2fe417a91cb03cd33de0c8808300ba46ec05e471b819206440a6808300ba110421e8e231b46384419a823d017a1bdc408878f06f21a34940414d9c1a33dc6c9814d028e1c6c6808df91bda471e347863f0c6e1a34714c56d0b06320e2f08c828e37051c0418443087e37b46fc8def0ada0cd438d86c69c4f1e343ccc8230f3133de67b8e0d8846109c2158d011c3d33de0a68cf71a02458c7064e158486032a706c68f1a02020c0c8805d017a1bdc408878f1c121bcc41087a50a4a149c3468e15073e11441f08e2907b63832704c05d0712365a67bc191029a020c02e8443087e458c05e86f710221e3c67b8d9b1c12367a67bc0830322017405e86f510461e6437988210dd610fc06481470d1a1a44713838919ee3832713c0830322017405e86f51046) (ReplayFast.packedGroup 6 0x32f23a3c0b719b11cf612a92028e7306d40eb47358aa600b238dc6c50d611c6640187468e1303548f44705882642aa09cc067027104c603381308df3011403391768deb176420b46f38a4a11fc27c46ed8ee61e721ddc8210e3102f604080d1042600ec04540778de601dc05b868f0d220594010801b22a2332465e808522fe05d40b3919b22c202dc3478cb5194a47cc64e8ca10472017c0ca80390df2022c37688230dea0eec05e8ccd085e429466a46f98422484a37bc02906d91bce03b868f0d220594013868d0d2248ba235c0b719710f5603482a1027101de915807683b300ac1b6414d80d201248a840b9809243da03bc0b9016e01dc65440b9817202dc03b8cbc828f0194024807a8173051c235868f029a429405c80b700ee337205cc6f907aa019405c921f01c2019434d86970d1a1a440ec43d5816e46ba0a6c46b029a4974717414d87aa11ac0a380b7029a1ad466a807781c201943468691243e1c1403b414da48e064405b8cdd1b5e390c070806122ae13640a6921f051a361c0d781ab03be149c39e87d10f9e146a1eac14708d61bdc37981ad07a91bce34d86970d1a1a4437980c501820f5490f81d98466076410643d5816e0f5237bc6f9061a491c0c88083016e33747218065243e455c37b80b91a0d1bde6c380d104261bda37cc0b70d1a1a4465a80e1243e1be4382c01d008a48cc10646f9816e430c65a46f79b5e01848ad46f38d361a5c3468691231a082a235c6970d36051c346824f0d22082c10781b304660374011801d248e0644041878f019610f422191cd08d645dc127868d016e32c485391a925021c6a235c0b722ee32d2222c6f901790eee21291ee835b01140329176828f051c05b81ad1951051e0a380b7197a06b607186910d1a090c1dd820e828f020c0c8814723564734348868d0486083c011820b0422472491f84450daa11ac0d646d581d61b2621d80ca888b051c348868d0486083c222846b81c60eea222c0b719ba0f5635a8cd4828f1a443468243041e02dc68080c3028e0eec65441479a02030c348868d0486083c05b8147077632f20a3c083028e2ffc34682430d22082c108820f239248fc8e68d0124ca030c1dd81ad816e06b466443bb8046076600e8076835b02dc6588ccd195a327411e803b07ca034c0b1d1db011d051e0a38d571c061b520a3ce031c2104c68fd813880ff012c03f40b9808a45da05bd22b01721a3c3468691016e059401391be816f04c40b180a9016e02e40a3805d0d1a1a446a88d5322be09341078211060e0c2c0d6919e82c702e40ec91a302c507661dd80b882c7058c347868d0d220f540b2802907be03240ec43d582c604c405c81470c7e18dc6a88d5b1aa649bc6f38583086a15b4451919c87770eec8c1873482c748ac05c86430c6e058c1dd91610e6a48e4927831905690eee06a80b9028e48820b1c163017209340ecd16123ce02e20b1c13101720ba40a38d531abe35440b1842308620f520b1c1471abe02148ce80b8826302e40a386430c6e1a44123830706160c6490e82b48173051c347868d0d2202e46ab8165005204c46f783df01922fe2098c0b9026248ac6c94131810a051c05c8d351aae1a3c348816501ee346409d917f02ce111439a920f23d21b8441186ed0262065c6fa8d77233633cc1f2808c8263111405c81471a6a355c347869102ca03dc68c813b0e6a47a436f88210e0a03b402e8130817348ac0b1814700ba076405480b90daa10fc8aa8795065e0ce48b08d591ab6380401b8e3e83b31114923868f028e1a440ec8db91ab6366c06a916102ca03dc40341d9888a058c346868f0c6e1a4432081d922c2059401483df087e12e20ecd24724de051c02e8d651aa635448f0843501aa33ac8aa83391ab20e0c91186d3001a07820b1d22b07761b2422281470d1e35a48b08163032a1b5469d8d4d214a351a0b1c4450d920eec8b18d690d1e1a440b280f70e6a45845d286c922c611141dd8d6922c2190c31b82b902c610bc218842503b238e20b1d213010a1a3c348816501ee03b439a916100ba02f437986f71042204436f87091a662fac23581631a72343409d806c88d7021402e80bd0dee204439c86f310421bac108814708d6456c2ef8b9f17be07941de8007035e0a3c0478d37044a338a5f5c05d1a7634446b18d8a877748ac22286c922c62fac8d581470d1e35946a98d5f1aa20eec8d686d4877702140a38d5301aa0eea403cd41100e34825f5d1610f292e966cf8d431a46201e147813b0e191e5631b864109691cd68cd8cee8d9349a422284431a92051c22186d5087a1e54211805d1aa6357c6b08d5b0472021492f4445888a090c5fc4445a45611143648d6904861cd2222c6c90d1e1a34348844507be00ac9174445888a458c31b8641100e458425a4807a356051c02e8d651aa2357c2b68335247e0de46a78793035e1f4439e81e08e6b1a3c3488cfe8d9348ac0a386c9100e0324347868d0d221cd45f548078192051c347868d0d2210ec4038d608e6b18dc36480c9028e190439a8dd717491cd60a386d5088a458c064868f0d1a1a4440384230192051c34686911aca35446af80852392083c67281ad019e1cd2364c6c901922fb2699c05d1a9a34cc6b18dae9ad3051c6ad46c981921114347868d0d22201c3644d63851e47d26a4d16122e5)))) (q (q (ReplayFast.packedGroup 6 0x472e289852ca39313fc23c84a2a38f189c2ae51c58b92193c3ed45ad8b8216b28e1c479094d0b3e17682cea383020410d51bb8b9620228dcc5cb1d3146ce0ac818ca35f19cc25c51ad8ce60aca8d5c477094946a63618540a34709bc149c2ef0525467e40787ed0b5d467623b84a2a3370f3c6dc518d8ed2460e887921a8b5b17842d6517d85d20b628bbc501079e13ca8b1c50322c545ce3de879ea2c7056427a51618a26137a8abc083010a390c23787c322a31ebc24a514b8cba447a87dc24d060d43de22685cb07e543be8778286a1eb047c25350ef8c46447a876c4470a5543ae0ac90d388fe13d2867c2dd0d61432e9058310a1770674065421b84b6086a85cc11702e142d63f6880ea1631f1c27050a78e5a1a4a168c82504e247b4168507784e20b4283ac1b304113a6604280811d313bce6aa911e9d3311341f94e87810602040b74e7f8a8e16ba721c46f09c138fe12682d7061538e63d087289c6701843c991d122d6475400681e09c5f140427c4e2980a20282711c3db07be0ce48604d5981d2356270fd1e30f19386606b80cf01aa3bca708c335071e38361b98e09990601c26fccdf91cfe090474346c981d21b22416c05f105a438c09a4e03806e03541cd80709c0315342de4df9847608e474c4df5990601ba6f9cf150ada3c1a6f7c045014137b607e81389bcf148c23f84f29baf03f40ae4dd58bb2107a6e6c4ed20fd371e2a685f49b87038c6dec04b216904be0ca828f025d36e623f84fd0a3a13ca6d9c0f702ea05726d1c0d3007a0fac04742319b4645640c0804d046208bc0d3812b0cb242aa6d7c1411e2136a618f81aa9b4f00d403847358aaa1cd26d1c0e722b206040268231014204ac28586590649367e28686b09b37492c1b8432b8312366c192c32b064a1ac26cdc187215609a413580c9013a119a6cbc4770941104e11884129b27039c0d14d8b835e49448b881de9b0f03ac1344d818a7206aa6bdc027024135de018839507d635c60378d6da47602326b4c01b2185358e03380ca9ac30c7c12392249ab314e40d44d578a161ac26a9c4772299353e19883708e7b019c39e4d4d88863442156c2ad054a192a12ac255219d35261dd81509a8f09c41654d4387d602326a0c0e5217534ee1d480789a73142c2514d378056075269ac2850eaa1ddc1874017a3e2438400b4ca981ba32a20c5c0df03161044050431d863a1ac2699d1ed1049348e01583689a43078439f924b06e9346624881189a2309542fb4d0d99921bfa15bc18f01e60ada683c6e300e134060ef828d057933fe19883728827104c0514cf3831e03cc8f84cef8b921f6a675c5d50d61339686c856099c7009c0eb4cdd853e0af266cc69319ab1dfc1884cd1867a0cec3254ccd84aa0c22664d1a723e1331636e86b69983011c8614cbd905632e63ec852a996b08dc3a7c0d10076084c3a74cb18f4620aa39dc73b21c204d2656c0f524a532a6234870508c9329633982b0856f46d409a42af855e18f415b4bdfa39e0dca518c0f302691d3e040874e82c702040b1483580c22f7a23ac661240911ce2398474829710b40a546d380c61b4a418c0d7251520be11e8a30905b10bc8e24829810248f2344c6570d11209e2c290ee9047014c87648218d2243ea40cc4271b0120460409284873b0e7c1ce407180ba01c2036c05d00d901ce02e807280df0174037407580ba01d22b0c6510ac1053e041814e83bf01840ef408f8102023a0a8c08302a1054e041815286eb018c1ba437380c60dca045c08101150f0604283c086e3018c1b8437980c60de21bbc06306ed078e03081e283cf01840f341e180c207820f2c06103c904d602f81348267017c099412f80be04ba1dfc085077d0236040808c901b113483a42898caa0a22143c655050d0a2e32a828a892f194c24b449b8ca6126a24cc653093112563298494850b195414243c3810a0f0a33cc64f0cf119f6327867c8927194c24945638ca2158a2aec6510ab9157e328855e9007195c86947f980ce46e23f9c81910191fa640c87e88ec720643b1471390321c4a3f1c8190fc51f6e41488268e8720a43a1472590521c92366c8110d991ee640887b88e6720443994797904249523c0c8210f2d1dfe3c0877e8edf1e043b7475d8f021d723a5c7810e951cb63c0872c8e2f1e0438b47d98fb61f623e3c7db0f8d1ece3ed87b28f471f6c3d1472b8fb61caa3f6c8030fe51fae40187ea8f43200c3d047e590061f92368c8350da11ef641a87ec8ee71dcc3de47a98ee61ea23c4c7730f111eee3fc87ba8d97208c365478590461e12398c8230e611a4e4188692905720bc3494827904e1a4a407c82d0d25202641586928c57203c31546d1901218aa00bc6d1002d1b3636680168d971b2c00b4ca18caa485264ec66922912ffe335914a97f3195c8654bed80a643d2345c6570d152fae07490b883db01a40f641f580d207d20f8c06903e107be03481ee83e701a40f942d98d220b62341c6570d05128e32c84a289eb1a3c27a44f78d1e13da27cc68f09f113ce34784f280fb019403e44a98cb212a2252c6590949128632c84a0894f196425345bd8d1a16f203dc06500f51a1632b86848d0f195c34344fb8d1e13ea5d2c06920ed2e7e05b8cd0900f02dc66647d1816e33123e7c0b719811e7605b8cac8f2b02dc650478f816e) (ReplayFast.packedGroup 6 0x4e8e1c08e9c924b232c1bd80c7017e11a4492539f8c8a18e425a4925889e4ddc06380c500d2019473d8ea9098e4ea4492856d0bee3aba46bc4ef0a49232e9d18585089e232c1c6939f11ad4dbe2a2855c91af4ddc45448cba6ee4eac9d284c709762494488937b1196196c33988d725e24dbc3a953a5889e0dec9d253ab889e0dec9bb93a52753131c25d8911274f19bc9bd53a5818e02fc9d353a3889e0dec06380bf27464e941d193a788d241529d2c37b018e02fc2349058a7470e341c7844f06f6031c05f846920d116063aa828a8afb160431c857ca743142c8ce539fa1fe19f29cec38d20594e6e1bd935ca733197435b5397879e16f29cac5d9013a10829c9c335077d45ee0c7917aa7231d5414252fda5fa19f29c7c1c70ba2158a468c44f11a14e3636b921a9c1b00540038e0c86a70d4c3c286e09ef30e547bc538b8dbe462c1b84e1f9c3e02329c4c02500320daa342c66d05761a129c3c113093534d61378d34a70b01a40328385073e39e29c1c06709694e0694c937fa5ea0a129bec66b26f7019c9bcc477096940566c390149b8f15fc6e38580a6ef4a5406380670a4a19ac23f84b48e771cec0f35375804200640935373817e4dc60d582e3034948e633193708fa748e43e94cb999721aea9b8c52b0fa64dbe840936d8bc61ada65cccb910794dae18793698efe20fa9b3c755050d4d96358850d0a1e0d9a464c0c5017e09a2421c8c910854d8e28186b0a6c34b5c90d535f8032008c0ea535d818e02fc234535b8dca1e441c48371001201ba9acc23710691b4e36981e0a6af083c104935584f24d4e16e82d8a6a30cc41bf8370a69f06bc9a6c23f03c14d2e093812126931434250534786e602ec0f04d0788a2341c3d3532b808a4caa9a2c0c303554d0e202934186720f5a99fc0f102d2054299ec23b01a24752276c4ed02c94cee0de81eca12f0b7c84b533989b2054a518c18f14614cde24083410c954cd600e8120a66702fc19c805500594cc602a83b506d14cbe0ca8134a65b14041e38de6a657036c03d445f8a824a5422f4a1d901e1fb42d449ef8fda1f12426c84d13de24dc0898a1c93df043c08b89a4909b25e44f7811116f1210e4218855022e2132464c8c910ce044c43848c98222043c4645329902a1f842ae511584ee052488a53278d220b6c358532588ee47ce339864aa1cf1b0c87351e98cda47ca24bc34d23d2125c31286290ac24bd414351e98f621ed43f2875d23d14c8e3138288a643151c2ae52db8c42188c96d52498b82144c92486250c421fbc2d452498a26170492484da891f18942478560a63f0f3c20f43f7901e1e841fb531d8ce612ba8e3d10f0fc6471c14351ef8b9217842a391ef0b514c6e016847d094604740d144db8a26136a406ccb110194c662ef854b0b511bde00d86f6a62f0bbc18852e58caa4b9298ace771fb20e0c7ed47ff8fc61ffa342c6c10d094c4e404910f05094c46333854b21254c3e225860ea61b49cc296530b8d824af2984d1cd25bd4c1e84086b8a60b1ecc2495303824e0632315c7b30c554c06287841ca5ff177435c52fd902a1d5490d52fb850e4be63ae881f223d4bde2af92f58fca1d62979c26f021e0a1a978c26f050d4bbe084818ca5db11dc975c66f09694ba6282919ca5cf443c65052e5a1ae3282971c3bd0b514b86089828725ae4b7e25f92dd88de1252797c66b0969396672c813f051e3cba72cce59027e3d1a96dc49525b30a1c96bc75d0f694b5623c84f8a5a7203c36c860e9003200440752d1901e4b3e3f2855ca59b1fb42d54e11885a3842965d0b50b55184e40786d90c254b267a381691e01445e88b8838a58f172c41552c584e24482961c51309b94b0623f84f8a57f00c4037923b102144ae330827705d644aa95ec66b0d0d4aee3f98838a2a3454440452b9a39a124a95bc24b256b06e40f752b380a2028a958cac315620d2c55152af8caa1d543ed821705154ab60df92ab8382192a954c62f0faa14b2953c1b103dd47868f082e501414a960758466a54702142178796a54306bc0e5529f85ae057294ec6630d714a6e1218266a5331724919529788de137294ac067096d4a462a38560a5134a24162528f9aaa41f2946c6110db2206a944c66b251137d66fa8370a5173b2409f8eb2a51306ac943c6bf25013dbe09d81411edd4a1635f92838cd64a0615e8686a4ff03a406e8ec69c13109c1c48e0906ed49f626c83bea4f3014c093414f831e03cc0a75277a476022a939c7d9105534660208d18a4e30934065526b873249a624884ce8e030e64248870100dd499612383088e031c0408c52638206059292fc777062145e602f9178a4bb015c0ea525b80ae00b292bc54f0ce2192a92ac0c3018217d2929c4350ace0dca927c2d7049a0c0a884c2d7221149263e3883d0f8a1fb42f085a904d7187c35b426584d603041325247a21e1de291fca65247b164452f5239a1021ada919c5450abd48be29687d91079488e36086b0a4431414250412b81ee0572092c12b0036049290ec5e10d7148662e48824a42f11e48a652158fda16b2907c24d0611481623c84a0a3ff194c40751fb81be119a8fac44f0a6147ce2cf8682a3df15743f187f0a3d30a24313856086df1954407436586ca007c1b751e5901e1b6430b51e181be028a8e7c26f0eba0a128e6c7b31055)) (q (ReplayFast.packedGroup 6 0x439c0d148478b9e1572205c65f0a8a4ca433c41d38ada4d3202dc0670816016c0e98847071a0e247268f80908f019c03281091cd60e141bf8e691cca4ecc4234d0d8dde1ccc0e64ca98a16129a48fc17701412446237849292131adc841911e920f06bc9ac48d182124ba22fcc5a50bf1226693985308e1313bc0af4463851a493a0e9c1d31ef2102a0e9c05b0816042403281d3070a0dfc2318e9d0e12211e1bd80c700ce009400c84b7108e0d9c8e485248e13016c0e9837f070a019423187091d39118e20581d302124ecc1bd80c7017e118c423d3a126ee242425d84c1123d210e18985310fb21df20e9c06500b6102c1bd80bf03a63a7c1be8ea910864ecc0d5484382124d7429e84a91085074e032840b199e01a473e8b9f108e04241bd80bf004a00640e98ea90e1206940d5937306520c6c74b828f26ca0dec03480670d564e2425188d10c76192415c4847881601944238899027604f4748489980b6019c0328e63071a3dd2384c40b06f604249d4441181de47c20bfc19723e1016e0bf805b06f622640e9d3b326b9016e0bf840b02120dec06380bf00ce009400c89111cde016c7b7900b073e40246c380650fa232a477780cf07c2074c370925126be3eca0e9c0cf00ce3dac0348fd3006600848f1808d26be059c0b48fb31f1a10446c5929f051e400a02dc37b1cde4e94205817f00ca1f440e9813b00b6241c6548e5d046e1c2436f919526be396c0d781e10aca167a483c0650fa20dec06380bf0032241c4658d0d08c64784855405b83a604ec06a803306f6016c72e87090dbe1b848d391e326be3b44784839f1e153b4601280191da20f841b4405b8212031c05f80250032016c6c3c46325d20d9a02dc3f907c204ec06a803300da1b7c37091a723c64d7c6c382371da22fac02d4ed180460234047816920ba08447e291091f09016e02d8f0d1e0e065c95141d381aa00cc03287d106f6019c00c80231efa0e7c0a08f7b00da1b848f18ca91da23eb41f0808f0422084c0e98f6299534e9406380bf003232a420791e09f8b019c7b18fc501de04ba7bfc50d095139be0bf840b1c9a39bc7bcc13b108d3a5612d83129cdf019c7bc8f7a9c9b4ecc9cd4843833e210a1cdce4d072a0e6c82c4e4da0820e848234d0d86f6232c7bf83a292230c9c46449079196103c1d148df830e1ac2438c39b1bf521562e486928823008411b823d253e400a0bfc06508163a340328ea502fe122403284911d360dec9c4417f80ca019c733813d021200844888d0d1c9a1044737815f02fe467442a441180ca019c733813d021224446868e4d19861f4405f80191d2a028404f88710822176403384b72742241c0a488df05ba1ac4194853b217d10460328411082a3a8c1c88e9a90e34e844384e9580ca019c733813d0212215473cc50d2339343603280671cce03bc73c8e6f031e34349c24e79807201940338e6701de01a473c802102be05940b381190dfe469c09782d71d29244603391c9096e14749bb89099212131c4885385807205a408c53758a1612a297cc0690cde15fa93ac3872745419e33784b8a0bb084c047505b835e077a82bc5e305de4a72827c75d05154136324863d0971102e20585112529411633c913d050d001606a82370f2e45e436f800500d90e5e1c583971d3540a61c48f56913322641c69015871240ca44cd02b10b30e7c81443a390b2410c1d1904690b30e641cd905c8a6f0e0c1c7838d209d14ce1c68389071e41a2205c37b10b222649d3840b07120e0c1c68537276e413429990488a6f216444c93a708164ee429b500d804200649d74ff18ba2071c14592f50ac514de1bd8383071a405429b900d1fe140569d28dfea01b0e341c180b706f61ac47bf853920993fc61c6838f07060e241bd906927564122205c859274e102c465837b26e93eb606380bf08c93dfe06380bf25f1102e9d3889910b214e42054ee784b6221a6c3c0d500d23eb477380350426204491d806c881714dc05b837b018e02fc82d8e1707320e7c822905708164ee49c24537818a1b0c7bf8ff1202a14dc6c3900ca02b2324804839f20153fc636180c507120e347f88537119240427f8d01520cd3dfe7bf8389071a14ec29f90669eff01a47bf8ff10a6e39727bfc2371efe03549da83a3027e4eec0ca9274a7771afc8a088a89eff019c7be8f7f073e14dc7bd53b58a76416a9d3c85906f601949da8827274e4dd475353a780ca209c1bd93a726ea3ac29d3c065104e0dec1c293751d5945068a087c0a6eb4e9c9ba53b9804200640c18120a76f009400c849f0a0e0d9a9dac899276714e494a53b19d4e0dfc75053af85ca04829d6c47724414eae9c493a7a74e4df42cd53a5804a006432c836a8817009400c840b093e0d9a9c2c6b125f310342324fef82b209e416c4feda5f2486a7e5c50b1b2d3f2631182869ea320547a6c75525e139760348fef270a3fb272dcfcb073e3f22465c8cb073e0e8482e48cba0aa0e8c82c48999196226242cc85900ca397472d8f4d073e3d3a72dc8591ea214e49cd4859919622641bd885907060e3497493891e952166032885926ee39841bf93ab1cb521664658065274a0dfc72d93ab10b2133448f53ab86f64ea69749388a74b019473049258f22474487091d5001647c2465c5271196113c1bd80c7017e019449284691d45) (q (ReplayFast.packedGroup 6 0x4ffe90d828704de2e82509c14914254ea69d4911ea7fb11f425084a30672047401653fb8d6e17f429553f987be10e4210491b805a048448d53f7a7ea30f426689b2a7eb131c2658998a7e7471c40450f58a160d8c87a53f185c2488a9f7c0f702414fb63278651172923ee02d88faa7d70bbc69853e9804e00a410780c907bd41de0a29076a6b717249ad53e78052007c093445b88b6032a9f2c113050d4f8e32b86bf0d614f863228578a7bf12040165241a482447a9eec1130db539fe2e18e7ea7b7199417786b8a7b304240a2818ca7af0d041ef53d58cde160a891d1231a8d4b1632a92c4a7a712649e8c7b30fcd44f690d913d0f81467e220824f27a1240e481861b0c3a16bc4f784e0920720948cf87bf12054f46107802b07bd37d66fa8838a79f191431c84ae85670acc9e6c0fd02bd4f2e88f929f902a1d543d6929ea79318a424a53c781d211a29e2c6d725e13f263ed8809102a443c7e48678a7874cdc1ef53c18a8a161c2e492d0a77f473424c53bd828a0ba43f9826d26a54eee8b393b98ffa183a9dbc44f0c1d4db6331936ca76b19ac25753b3a21e0a2a305c60b0bfe3d6a9d7d0c3075d4eae19f80290cae1a4433584b9266e09e409c53a98b0220529d3c46f09b54e9601682810a67120c325439d8a660e729d1c1370906041a9cdd24706254e568408d5aa713044436d5385803e07529c0c2630465488e32b9222a6e741dc8918ca0a6cb14c43058312a6bf11642a0535da1024d2a9adc5911aa941f602b842086bf0d7c2104f519ea241f29acc5ad0bc21fb441d86b89a63432c83e4d2ba21e0a1a68bcd2b1a2e1ad4698534d8c9e194c5be534b8bc64a7299ec59126731f6c40a87c0926b044c08b8934a16b16b42e090b4a65319748475325848609a298fc49b25ae0a2a964c65125214a8e07b8128a543486c85e52918b864a4294fc495253318a414352918a8e467a944c65d1de535566aa867ca4eb161c9c04d0781ae341a08dc0410235102e2c4840aa4e7035c9ad526f81c201f2936c0812679382606b8e08905b065c416414b81ae052a7bec5c31ef93dbe2238f6e9b53039c6d4524981e24e1282ec03b20b914de1c79274874714dc1d1522b8bc249228f3c19326714706280931ea2b319649925087806a4a826a1c0d31a85091e1238ce89aef034c6bb4829806220a2823c64f210d235e28188d6837706ec82343bf884a0efa884c50f272943ae12490b29acb170c9484d5f8b0e4a626adc2ef2259354628190ea8827037c2094811819e20421fac083010a357c6ad922b1aa249bc6b2863f0c6e0fd2848c68d018a019c012868f018e0f7c03491e700ed420e35f92bc831701340c54e9984964242658c3db07b211e448dc339094d242e2b686d29207189427048d782b213da45cc08320ed1d06221926c87eb15b42c188a287e722041f983f524e61d0242bc44d0a551d0688480831172240c32a85bf01023a643a0819f253e21e2254c0dd01490fd644086550b7e32c444083f31172442448185bf1d321d040cf85bf1102240c1f988b9010202141fa91091d321d0425485d707c204940d080a5123621341a78873021e215a254c085010216fc48183f5068a442474c87410bae1aac04184a92442456423c88d70b6a3b6a45fc72d02dd22e68848511120619542df8083010a020445c85d71216203c41287a10f7e3a641fa84df0e820d141a789172106243a45cd2892212144448186550b7e020c04280812546470445f880f104a1e843df8e9907ea137c3a08345069e22e484188b6a54719542df908aa513442432a85bf11ea175c845928887e70fcc440529fa14e05ba944c0811166494447943f3920619542df808501024a2440783f322121d04355869f088e1502944c9030b7e49de74c87a106dd49ce3d086550b7e203a928c1c70439246e04280810b6a3b1245fc8bf1217175c490474192061aac2df8085010224742eb88bd1236071c10e87450e821d2488787bf0f460fd41a2834f12164784253810905154786041808508da11e42708912a213021488485aca2a706c40f651098b7e195485a43f38f420fca481d1090caa16fc48185d5124242d404285aca213442443e85d9112144262df8081038e08743a586550d25441613c82b0a17f4c7469e508388f248826fac8170f81046e248811a9bd337a4001800f1be9411e14c81f0a01706c40f850098b921572801c0d50da53f4e32482b49f8b0c6c9444fad86620dd27c6c0df01493836220824f0b7217ca369ce0d0da53e163d684949efb0d3c9484f7b8b82172c2e48c5a9ef34b247ce4f638b263d8a2c7c5930b1e165c64a4f6f87120e6a465c5e30bc2310a413caaf0b1a2aaa299c533104d20860718268843f087c410439d8a663ab41ce8eb08a6714cc4654f6b95523d8e2cb8ae095430d3c1a68aa09cfb00c473e44ed820a13b26f7c0db1bdd3c3623c84f49e17034c21581629e13192c6688eef8aa200b2768c65d22a61ada1dfc33307c60efa74bc1b9220939f6067927700d939be08284f102c9235e0ba907e8aa710fc46b43cd8baa154c1e685bc9cd726fc4e981c7138139a600f83392695399607a829b027117c633785788bdf17bc06485f09cbb014404f4e5b87220fac01e80d3084e0cc49a8878d23a21e143d38351097e1142726c08301e6063c8c24d87834a) (ReplayFast.packedGroup 6 0x2ba625f8113101244843d793c892b7202c9c8953512b526360e3907292b7550c0e38a5a9017194428793912a6a26344ad8b0b161e2ba42898547160e2c24089880b25be2bdc3d582790f7e3006a8594d2960f17846a98b0722ce4eda4c6c6510a1e4e44a9a898d0a264ddc600954716c226440899308aa8f4e44602c6510a8e1784965480b88de1224289866529ea20dc317880b258609b40a294d29803143c9c88c0116c230540e38d531b2e301c1a2859321b53006328866b0a1e195c2f08a931aa611dc6cb919d023a047c1ad949322ce4edc5ab8c050b0e51324c6c651183a26345ad85e1038e300460895458226413a600cd531b2e30041a28593276e1ffc99053b78b264edaaa1c6510d261d2c83955418fb654fe3bb8e94a72317049c8553d8fc254ee1a285608fa71f4c2965539838e0a22a9bc5470b554ece32a91df0c46448210ec1c727660872a9ac1590cae0b7c335847f2556444e13c913922254aae34892ab21f12c5658a94b312c91d363a68616a0f7096c83d877b061d54ce3ff8616a967113ca5952cd901e151c96655318caa2c2ca268c18aa5f0c44923d247050d527663f8b2d0ac61f8ca4e54d385be534c87c445b88a6116a4f7ce4313de16a29e8c49927a24c82a96c1c7262554ae1a28d96aa53259ca1d8982a5ab14340ac92d49cff044ca7147b1877a0d3c48887b10fda39faa93c44d23c95496328944caa471944a0355218ca643647be54ff803a009ca7f43f188960fc2a8fc04d024d4c7e089931ea677094c99d551d84de4b82a8dc44d18194216842911eaa33132461a477b8db21deaa8bc4c316d1545607481aaaa27096c54952ffa1024bfaa88c25b1529543e21f83daaa1b120432554a98bc252a2a85c145258554268b7878c8c27096c3095507803a009c09355058f861ebc48848058fb22012a81d4df2a0301440c654ff824e537a907d20f05b153f612d8610a9a7007401394d2a9f7291412d8a96a9f3044c89051678ffa1fec8b3908129ef1adc30f85aaa9eb178433286b6a9e719942f08cc4a2270c2488954f184b611342f08612a9df10fc1ec54ed8a223542a75c51111ad53a640d87eb0add539e22385110a55539608992dea9c709bc89054e1898a513a947d28f168943fe87f911ea52f425494b54df831a037405154ad85f652b2a6ec5e10c1d536e349875d050a188c77952c388de4b0aa6cc4bd098213144cb54d7936a12fc2618c3ea9ab34f425854d3824e53224dac9b5133612ec4d454d18046080406554cba9965312a67c0e9228d2d96226844f16c95336226860ea997031410454c985be53026aac64f1aa9531e13f82d8a98b0b7c13f802d2987055487c427f84fe0a0401651218caa4482a60c18d01ba06aaa5fc25b167d4fe69fc841ea97b0ce41ec54bb8cba4beaa5cc5e1273152de1de84daa96b0ef491554b38992226294cd29909b952c62a585e90b5552562e09494a95f1704a1554ad8ce644129b5d36b0d7152ae1de90b4a9534a343e054a78a1a365aa52d3db05de4daa26dc8250f7e203c3f684db0c4a16baa51c14509c152863bc8312a7674ecc3a2549f8bc216a430f86b8a93b1d1483952ef8caa5262144c6551012203c88787190512087404392eea9371984a0554998fb6525e3bb8312a92b173459f54938d2200b413f8f08a923084c145508fa7222cd464581c70b221974847548f86720f729dac47727694e462e685c9167134d612d81c71a69423e3e0908f102a189c9c8548d8a26477a853c655214d51d63489474a917071c5225489821e4f12a34c1c728d1521e597943b178d4c8e8879322a90b2f1c1778c1ea907071c8e754818ce21544325547f838e2932a3ec363084143e687c82d89a57193c695547b8c9e3bcaa3cc595151d51de0e38a42a6cf04249b3547584f24562a39c33928e301541b4546f82124bc2a36c64f251134aea0588090c4634aaa35c345021251a6a228d64a8cf19bc78452f7a5ee0a2a899c72b2265519627f847928c7015c02984a6a2fb44fc0a2917ca39f19548e7531985de426a94ec5e9263245a494e54618cae1a4413c866d0c954f869f084aea8bf095c189545d8ba21f6a982d321260a1f9aa2dc1c71475451e2879146a8b3436499054578226125284bc691212d515602b836aa8a711bc95c5451897a510aa27c113279551360e39406a897037404f54498c5a18c42bc44978986125a96cd2d90935505ea0b87e6a88f09e417d866d05763a5c15846d184de199c3685445a5ea0a2aa21c65d2815510623f931ca573194c95c530381264c0aa1fd24705151c5e3da8717028550f62f48b96a81f197ca07543b838e50e61378284a86f194c948504fa09e1a4aa1ac80f0fda4c62a19c2db244550c60e3828aa853170ca1451cfa39e1a4aa17c441019550b616d827905f60b62a15d42b0ba2173c58d542b9672174c62d54298b8e171458c54278882160aa12d08b0439508e25e9421822e4f2aa0fc2ef19b1507697a8288a83712f49e55419887215029e5d2db27954f1617793c4a82f1ecc24d541585d20c3aa09c48702b613d2a08c0870465503e2c486788817173c205540da5321262a05c6551de547368e6849aa8131a4413c925699ab335441f54078a8e170ca02d0d90abd28762a385c31439500e337864aa19f1a4486750bfa17e12daa00c43908d1))))) (q (q (q (ReplayFast.packedGroup 6 0x26f4583850d184a2c2c57c896105de132c6984c2588ee30162e884da960f2c1c592cb2d163e170ca284b078ba2316ca4184bd176d1aee2d386bb137b0b7c0ac920e91e34dfc6b246bb95de25d42658c5a8b4f125c63f826b0a1a11dc5328a4d09b719440e388090fc6443c14582850212189ca9d84a68513015c39c426b892e0a246468b3b18e6325c2e386530d761924136827917a619943ed88370e96320423784db0b4e09aa3a5cbd3192e458c28894f48d770a2424b8c8d18e6325c59d85c70d7623c464046bb9802248c16f81590a060b6487c801d0056354423f852309f215ee938930307b10a2624b8289166e2e3c0e38c910a8e31fc3289407104a16143de94b1191e3a5c2d585dd0af90a2624b8c7f164a19442bd828915ea2cfc2a3874b0c9209e457f86bb165e11bc3f989bc8d77125c35d8b3e8e97125c16f898d165e11bc2898b07028a4b0c3a587c28fe709bc33287f2960f50b416c8aff05d209bc33292bb2259263616f815921f23544291819b29a10a26592828904f209b4324849718fe1944a96849718fe19445cc8b4b0a8e19944c68b8708de1fcc4dec7f1160d263624b8b990d77151c63f8c7b22c50a262bd8b25092e31fc32882df05121aec64385130fb6209441b87bf25860514a1682d917ae0ba489646bb892e31fc602428998fe0564a1686bb17322f5c0e382888d770b7c0ac82d905d2140c63f86510a8e26343ed9539252220dc31183b929d61aea4c6c2df02b243e428194ff02b250b45a5819b29a20f1c63d88d68af72c9424b8c7f0ca23df42bd8af5165e20243a5c7af29ca25a22bdcf7d092e2c9463f86510d261d742bd826d04f230dc6128651104a1efc961814508de1a4c3ae82df0a8e26f4849850f0cca54e45a5457b892e2b9c328849718fe2c9441287bd0f7e1a4c3ae8f7d05be52c4889874b137a314c5b98c5f04d64b0ca2686710bba051474b85850af6070487c474b892e2c9463f8f7d0ca220943df86930e9632140a292c3170e263460f4c85892e3df416f8c7f21f23a5c64251138ca252dc5dad521038e2e1a4decc25137a2ed2642c5470ca220943de82df0b56177416c82e9038252c42878c850a26477c32d86232a72160ca1e4c85a7aa32127becf7d2193056416f91129efb056428194d299c7120492b4c7f8ba2170c59f47ab8a2644bc3d54c7b8a2231ea144c50302b209bc16f828898f71784a7a91690b552c9624b8c77164a3012631c6470be1316e2e88651251e071ca6d4c37973250ec5eb4c258ba219445c390d7290d2efe5cc8c2d1a6a2f5a5dacb7328762ed25c9c7810dd52e362e8865125992e2e6b28b7f89220a2a592c5d10b862c9259ad2d709311fee0cd80ca8c274c1c3fd44978c262b543098497171a2dfca238bcb166a071c2e8826f0ca24c4a5bfc613092e308c59a8b8d1673071c2e8954293570ef494844979726184c62d94471672291436085c3092e26ac3608651289a161440149ab8b8619445bb897708de209461287bd16d252c440185991715125e5bf8bbf092e071c137880324ea166463d449796fe26ac61b8c63038e044c24b4c5b8c2629143098a9718b6071c52e4c5b8b86550a612c5c30b260d34261930498030b7c01394c29727195c16f81590cd611fc955827918492dc63f18d5e8c27184ca238b7118022e4c5e889b904de316c59c8c7f25c231c2608c109224130065b88613288e1b0432b8c1119c62ce46008a5e96731b0432b850d26fa4c9c59c85da980319543ed88371802144c47894f5177130065e089ad1cfe31925b8c6130d82195c6718f7d1e5e3004328866b288e1b04404910f0f5e2dc48b390c90a1a365c341919d068a161408491c6a2cf5394a9450c9977650ec592507384de4f927beca631e5f170c6024ce38c26316e33594470cae0b7c0ac847f2556309614081391e5d30462df9097285130062df909728552dc65e2943b16592ce628786570cd6354c23b8d9721ea1a0c8ce835b0b3e0474a494b1b927e2c3e25f8a5895a348bc35d480b80a6338a309d535101652bc3098ad1161e2c6ca5a8ade9637144c62d8b6f0caa2c563ed8825106e1ef42f094f6961f52bc5958c7f18a22e0432a94f095a3309c6058c19296e19545ae49bd877a50da4adc4bf0a59184e328880b295e54d44ad86130a2630144de8b1b089a1d5a4dec6510d261d2c4c687db0faa2dc422690c88c2754d4405895b295e290c56886510bc2184c2268ab292b752bc4ad85130ca23014a8d875692b71944a578c09183a2d6c58581c72a62203c2c287e51aca3df4401834518221a846cb48f18bc209aa405c80b0a1e4e44a9a88f112b62e4c59c8655161d256ea9a850f2722202c478895b0bc226f4578865504d62c546a98b22937b1a44287939112b617849bb866b0cae096c13589bd08ee365c8ce811f06b64ab4a6249bda5de2de24adcb2b1702096c97748f18cd6195c6138c1911e22d7428985e10caa1f6c1358837182653d49b684771b2e467408e811f174e3094a04949284d7144c32987db259620dc135480b8ca2143c9c8880b12b6144c9bb90732a8e1f6c41288370f7e356c9b68afd04f226f46008b24a0e7202c621c651161f096c584d391293126f6335850f0cae354c23b8d97233a047408f835b292626f4a598c42960f151c57bc5e10b55256ea9a895b1485) (ReplayFast.packedGroup 6 0xeba011c26b033e0804011865905be09e44c2826a8047551c52593910e0a09ac0118201272219ccaa38ac7188619445b08c2d038e1afc34185851012436c8878b7e92bb071c97b43c5a19a388c1e290d4840308049c887058ca24cf226dc4db098213144ae44db962613344af4201a7221944382899304022c4426d8afe840308044c944db8bc2136a4d5c3fd0d611f9e1a6945880471f9c9c88c25004526360ac84f891f7084c73e40238046196413582df11f609e44c2d2e908ee19cc0ba92aa91f72614011826b11f626344c98651137a2cb44d58abc937b2e1ca558b7291f7264c32c826b0a121a444de8c0125d211dc6a9811f09420b0447d94670bde178481c49bd8c9212848a690f506b623ec13f498584d61afc4c2863d04f24a024c2c023130a09ac16f85090d224f8c2ed86bf0cb24ba423b937d1aa6047c4de91e8930b09ac011898502ea4ba24c9cbd7185a0bbc4c94b15877216ba583cb3d038e2e5a4dec691160d264e5df8b3e930b0b7c90746bb8276362a011c6bb00451ec6177830e8047008c3d8826b033e09ac4c68c7f04f219444de8b15165a11bc41587b3092a044c4c9941f13092cb660f8b2f178e521469a4b159732080457a49bd98fe2c9c5be948317791ec61358279033e18f49434059838e2902011c65104d6008c02c898d137a1ec46308c87069e24443d794af10111ec60118059137a09ac4c694af162a1ec455e4b15965e2ed462949bd804601641358c77189a263463486512955263628e8d5080b309ac28482df0d22176c9f1402380b2008c3f3c19f04d5125e3f093b8804731fc328826b00462b243f38c2d190e1f6c41294530eee1efc1a2834d188e11644c694bf092d263628481451c860ee40bb84188fcf2934100c5e117190166135819f0046080438287e700b209ac35f866b0d06161434882df0a124e4432b8541033a14844de93c302ee10641a2945313191f9e13586bf0cd61a0c2c293910cae1f9c02cc26b0a7201623f3c26b0a120b7c3488541033a14849e189bd02ee10641a293210fce1f8c3d98911152a290ca8894a0937b534487c498d931a3072382d28504d50806563826b0d7e19ac341858513790166135819d03a21afc16f85090d224f8c32b935f0a824a548f4807d08aa1c14206830105b205d4100805919c6532a4deca410ca2513452c498d965a4e44a4e81c7170925f69b486b8923319a435f91488ec30bbc3a5c6dd2695136e36e93da892f0b7ca0a82d888bb177c5c6445588ba1154065426b8e96136c1358c8b1662171c24b8c8d12321924136863d0c8e09e45c48bc9224204243b08c6b1247143425147618cc2193c3ed88150cf216143b0848d262232242bf84b503b604b414a491989b609ac6458b310b8e125c646864f12321a4460089230cb214345c4897d101e2f243f694b1191219c423b919d0942047c784497d8b8e14344b3c4770af5248e3a584db04d6125c6468c6b098a26ca3a5c4db04d6322c59885c7092e51b4646426b89b6125c1358c970e96132c4dc474b89b609ac24b88bb192d09ae4de874b0a1a4e4413584db0d22248c23b9159038251b49fa84a106b20d84a6549238e9614349c8826b09b611dc49184cb130215ec4bc492384d622ee32e939128f51d2e13584db05be008c3a585c716462cac25e846f0cba144c61b474ba8da12f426589a48af709bc45d426b89b6125c59d8b950caa171c491864904da09e45e9826b1902144ca79426b89b6125c135850d05be05648b1874b09f2148c41b93670af5248e49184db092e2cec5ca86550b8e263464085131629248e26d849716762e5432a85c71852248c13c8bd30cca0bbc864948d1901248e26d849718522cec5ca86550b8e09ac32c89230d2230044b38c810a2652dc3ed880f18ba20dc3f694b11ab611dc64a897d17a5136e26d89bd8c9209e4140863d12c304e425a48bb9822128a2bdc50d094e06342028cb089b7125c2bd896109b6423c64844db98e6151c4de939112c215ec600948b09b64ca445d84770a1a19643488589166619bc325919d0942153c08f949298e715ec24b8b3709b726f49c889610a1a11dc26d4c5f8cde192c5c5c54f1ddd26f62bd8ad9137a25842bd8ac1148a170c32881c71012443c3f18b8a937b258413585c3288525f687a9409290200b24b3c65905be11e40ac92ab0ce626f24b0c57b14b9169e1ad84a68af70b7c2d3857b12fa25842658f2f0a26259c32e86510ba2071c8ef880910560ba488787c705b20a140a28c5b8c52137261bd11f164b2054409862f210245f426e497d8b4e25842658f2f12f925862d386bb8ca24d6a2bdc5a70d7626342bd850d08ee2c9461b84cb233a12844b089af02120d14a344b25964a1aea61bc5a70d7626343288c37165a17449444c378b4e19442e19288964b263452d46bb8b4e0b7c32886bb0ce615ec32c850d08ee4aac0ac8b250cba30dc59689610b86132c7794c3788ee071c61b84cb233a1284a3589ae986f19742e8869122b2150c0e384772752447c08488152a7a129a592c2df08ee19cc32c92ab02b2194457789750ba2132c944457b8b4e008c2bd8b25186e12f455f4c378ba2309632892888af719445778b750ba212f4944402398020b7c0ac847f1aa2140c16c90f909f2148c00e8023005615ea583d2572902531235dc5a70d76)) (q (ReplayFast.packedGroup 6 0x468c016529188864a4246bc3cf11ad54ee221843f1c0154e623f8e969ccf0174733553784e60a1a733c05f00c6399a516c591145954d632c868f09fe1ac29ccc513273154c627e850902bd524e2869492a32701148c94eef9dde0ce403b552d88ee4674250952980aa43caa90d2e90a0a546e02a84a085970bd413b82caaa33194c32a8972868f084c00a80090e6e478c398905d039a17242a4834725a1543607b80fb09e9542e28684a6aa0b178c3319100a5bf093c96f490b886a242a1a9c03706660f9c1a99369819e01c2832c24f041d1b762e090650fda16a4a4f861b0db9419641d880f0c321ae2829c34b108d41469b493169feb03a42a04ff38ca61f6a7f5cfeb1fe641442b690649fd7414c7f585671fe9414e2b5856920a52f7e7608eb91d8610d40d7833106fe2f7aa7bd4f715c2161c57254ff95c251fc53254f78b22163456e4d0d8076084c686905ca9eb07cc0f782a3037953ce0da9228a9e303cc0a854eba55a081aa6dc43f2681535e0dc857303dd534e19a842d06e55346018806ea97b10e4a5e54c580365312a65c277059953160148368982300ac0148c10809301240ea54c385ca175c5df54bf81ca0eac234932b08c210e420f54b78372092c0f654b38182430aa57c04721e552ae0238126a83303840d550ad801e20d600a88349c5f092493d90ac8bcb0ce4a77451f879e38ba28ac5e50a2a1ada0ecc51f283213ca0ebc05703b2075aa50c05703ad527635f88028a9f153c2bf43418c8a13d427c834129dd2c8621f83d692c72c844b184bd12bd525e5938b37097e25a2590c4cb098a2c823e6c51b02a246443e652238d1a1754911549388fa12823f5c7eb10750bde0cc82f7290d524624184b4a673193c99c548781b210a48ad54858fda4c1a9ddd3bb0b51520e86a84aea8d7015c77951fb87fe47eaa34c6bf0d05519e2b685692059400e11b9002a22f199488b912ca8bb1b242575451840607dc135544d81d246daa23c1a50346141c19248df8312237aa1ec17d02bd498602e9260a86f06f40f8542b832e1042a14c43326a150562139350a813092c0654d71885a0cd41b8420b87320f9c6b841c18416081c0e085bc8e0303f4384432180661c0218bc321062e1ac2a03c19702694fb6198837f09220d429f2c5b924cd4f2606f843907fe028400f83d6a6bb4d743bb4f0d89fe3c329dccfe1051e407a9dbc0d500e120362e5880c9e9b3d3441b53a7a22205b29cdc72b02d94e069b48df4a6ff0364189537d85be0b629b3c3b90b794d7e2dc83d8a6bb1d9c9a6535b822e4bc29a6c27105994cf626592aaa0970e0c825510b8a1a442a994c50b09414c8686c8846856b01a403386470c720ad2989c2b92623192425a53098a0e4d7a939c42724e52e6604e8b98931b140c4c653078b8654da8cfc5b9233d4c162e19320a0bb034482e51c18baa4702864c4fd21912c4e2818b12a40b13fc9024e698caa4fb272cc33f1cd1249609d8e588657037c195441b80be249220cc41b0d56106201fc03f07160cc42ac849106a92f7e2b68bdf03a54c0e1ca803700dd45ee041917a842b085498152afa736486a10ac215255e525a981c7db10121ddc887949106254bde328945ca39b194c8e6426184c6098406552ef808e01ea970c11724350d9e02a8366a5bf03a490152cda286444490d50cba19619e295dc2712557043c97d511d88de044424a911d22854a461248ce8a48f491c6fa4f439e863a4409d8f74a51f08cc130820ea513144c896528781224e02940c04b00f137a61d18e9f1bd23ac293ac137273d48be09b84b4a3e704dc15a51a3992a338a083c63b0c7a041a15bc2b70e39464e06d80a2a2d3140c8b445778aee192a8bec46f093145a66f380caa2cf19c42bf515581f606328a4d19300ed44be13e8164a22700b40aa94c6a1f319cca8650f5aa0a4e9a624c4cb1891437e0bc90c98a3a434a84ac271212514ce3378532a11f1a3c847509385da0b32158c2c70561423e64a90849627055c589508588fe47ca818c243040d3e667e08efb042640026a1c03d1a853df6a1682c29de70ce40164eefa2aa01da74bc33f07ad1b5e36b82849cfb19549a64e238cca468a6fac2ed062137a61c08ea4970b140c2438157170a36fea7784f8970b140c5c284f507b2055c86f4d8b806a38225d4c671192a192a5d1cba317513596019806e9a6b03041834d31853612d2671c6730a65325613d8c94966701a40628b32996311fc5c24c9584fa00b2647c05b1119321e12981ee9863321c4ca84cb1861321e26284bd132d321632e908492131974484400580c2001263fc2c708d52ea65f182f5175126d6a6b89b52a3231b20a5d03320623f8480f902b1d2240e47cc823f0ada06440a54c7b82ae13e2639c6c9096d3186339848304fa192a623c50d08fa00b408e84a2988714444c24c37813a4c02616d31d184b19cc32482b085a319541684c1185063342600c0631bd12f5e02a812697470bbc1768ba2977f14249f14bbd81f203ec3254bb58ca632f25ccc50f1ba92e1628184f2868712041a14b7f8c9603fc25a4b6185da4d743a94b3f85da4d2a4dec44913792cf66df91e49667019c18382ae965b172c3494b13890e13d2588c2ed14a126f61a484bb2091264e3298e430b9642524c2cdf52731080617e80ca804b0064012806506da) (q (ReplayFast.packedGroup 6 0x4ab410755d187f21192ae7c0d52b7702e472455a3ab463afaadacfad1d8156be387924b06ed536621a8ec2a9af003c1bc8565256d393614681ec9a43159c1c7956906ed321e06b926098e7039c75d4bdf81ce358a39dc42506660f0205cc0b90e763b3403295af1d8e3af4862801d00360f546908c7303de321c1228bdf1d9d31ce0f58c729a4352dc05c4bdf8c063aea1c5c73f24963eb205cc0e107163b3c6908ebb0172430c75b804b17be3b22690c73b29b10e2e75c8e4d1d763b0c39d8ecd1d9256bc76390a11d820cc41c5856b046e487c75b81af1a41393612480e12b6e09a239dcec32b6a3b3c39d8ec91c9a10cc2138ecb1d8e0eac5f54e4d81c236f476095bb1d72535c9a88e4d0f263acc8b58131051a487c82d8eb68e773af48758eba83cf065402f828f001a47548d891f70022079a006c00b001a1ceaae6ceb305523afa8b8d17100e1572e0cb81931d6637b475a4ba5a316568c5d28ec30aca15cc1bb838f1d99469675e91a51d6d57262d2820e8e17004c00a91f10e160782ae3c06501c6032aae2c38d1d9107968b881e499ef08dc67b8ebaa4b7334492d54d7846a08dc11d8eb929ae3b3aae1c37d1d82012c1bd8078ab830dcc2b58eccab7f181475d55bd81c249fc72495ab249f00d4ad84e4dab763ae411b80e100c636f47648ec106623af490f90c500fa3adc01783ab035e3b1c21380d9282a39343c98eb522d6077c146828f1d7e0c6c92755bbab6a3b3c129857303de007486255b58bba0384ada8ec7075601f2adacecf01c236f47a98ebb01723b2475b95b52b73032491295b7864e3af2adad29317bd56ce3068ebaab63035c03855af8b0a038422395ad075a01f2ad6c04b218956ae1c28ec8ab530a8475e55a7886a0ddaa9ec43f2a795696a5b95a3853a3af2a6cc6031d9952f62b6843523a247dc1b99497802a074a8c4c0d9047e0e244854fc587f252f274fcebd199b04e407e8e9f1d6a3aec0c88ebf06363f14666927f1ea718147674e9f9bda3ad40c88ebf01ce3f12635d18d269930c65189189029d26d64da8e9f071241224dac37d07063aa24d1c9b51862536426684c71345305e26284cb18d527761768a8093b7276c5d382f517c1276e17782ed1741258e60b8a11022e2d8a4acc963292d24a6494895913ba044c4ed4959821e0444576492992be24a408b8958992332447a983e71d8d32461f583e31d8931de64884bf18ed568665f9561198d4afe06792beab3f0134094556180a21964ab0559d80aa04a2ab0c3392ac1566e49f894b022e249aaccc48d1a3d36b66d685690ad638726d6cdad0ace3662acbcccf091a327aacac657057e378a50fd179083627c60098370927324e450f811313e1516e081815c932b12441bf89949d43294ca2d8a9889c70e241be8ea08803100427194daab270dac01594a0ab2311dca01558f8c9e426aac6c44d0a61562e08b9120a7374e6c4154d2b821e34aaac4c65d1065414686481a49ab741446ad4a1d8ca2287284cc5d92131491e1389246873716141c7839aab0f52740d555858dde560e8e88d7089f711fc27d547d812a0b742ec823303f603aca3e802ca3df108420e8345077247ba1aed14d06ba11ec9fc558185ba07ec016815b298d25f6176897d1be955fe176935da6ba37d2abdccd72af638d20a3c0e1028d55f62889176aaf70e2470d4b918b2216345c8557982ce387aabac0d701aa3702099c0ef0265078e0d781e2aa8f320c1bb4d3780ae34dc1b55383a9162b52142c62705093df632b859c971f195c2d14b25a3161eda246c48d2a8e2e3c26293830996050435486a51efa06b490f80e100fa55d4abc8b2508be068c064957b04c208caabdc6591cd6043c52c4b2581c201f40d68657033e2c941638de319e20eac6ed8e5b1ba555e632c8ac0aaeb038403e95752af13df62469547171e131426581410cae196465b82c72aa23df2ab7c15928593df6aa3848d028204f46518cb7171e1314265862d0c6612bc32b82c70cb255bc4f58b770a3a2dd49e68f7d194e05245a7556f8cb2043c4e65551833e2b025c7c1410cae1964aa8956f171e2b22abcd0c3243e012c6b95575835a487c6738d83075635f472d8d74aadf195c32c8b2509222b22aa8d56f2aa12c9632b819f058e378c6e88cb7033a36f2246c48d0cae255a246d547091a1934aba448daa8e18d43548659109a269424684bd13661f04abb85110a3a45044d68b2513120bb40cf898eaaef18b431984aeaaeb19742e49134aae7320c6b855718a221d5a22fc6a70d3a117c065556f8cae1314089811113e555b60d7956b846e0782ab4cc8300e5559e2938466aacb462c3c15563884e42be8578d70aac310141b640db87660ed406d955f881e38a270fc0d31ae20f9470f555d832a1042aadc5c92ab31514968555781ce08ca981c0d7260551662e19458a19719848655555898a16444cc55538b2230ca5c7c657097e044c5c7445f8a42117aaa5d54b098a16442c689b6aaa3195c32c8b7d1352043c510554f9442044c4f9554d8b0e31d2aa5c6590b1a164463753838c5a18cc9c15547aa8e552c262859112a1552e32b954714ca044c4ab40db81be036c1da55498cae53daaa3c6570cb22b0c2c88ac8a7db01049f655438a16488a6cfc65905ca367aa9ec33f09d60f7a691c01d1a45546ea8d919ca347) (ReplayFast.packedGroup 6 0x3ada38fc57504ae1c7cad98ecc8e3f15d495a870f8ae63d4a2bac5751d751bf62ec90e68df70e94ae845f5817257147244575ab7256dc4648e14888b0e24ad84423806a0f7eab9807083c7078c1dfc03522e10c6602590c281cb0eac072430388820924ae342d3809634ea155c42706fa33fa128cec31d7208dc03195d708461814767844108863b147658085066a56ac8c3800d032e3acc05c8e491ae21e4c925916b0dd2041c1df421fab96065c0cc95cc83cf00d40668070820f0a3409c4105810a3b1203ac1051d76573c05c8e4901d210f412792df1ac6016c761928b00ea320c6b88ec51c1a16e42b28fc52b6904168758ebc82030e3c92940b581d6480a006cec3020e3ad40068433085a109c7658ec51d8e13bc852400d8042003476581e7043e3b3c22180cb24fe3b0c1288eb92b56008410f8ecf001a3b2c9488ebb01723924801856502023acc05a805f03ce04141ef878b032a353475f421f83ce0034765821f1d76040475982511d72041405a8ec30ada0c6210fcec304a23ae40068ecb03ce008405c86c91c92462476341e784a23ae476181011d6602d410f824f1d9e15b40f3824d1d7d087eae7821e84a3092c1288ec302023acc0768027017239241c482d30aca0ddc3c890e103da0a3499795a284a3003476580210d923b1a082c021019a575c065843b1d8d0036013800d1d720c0c1288e4d001a3ae4181825102023acc0cb8ec3020e3ad40828103016a03b40138ce119be501c387924b088a46c4042800f1d8a0de416b856522ea07d42dd82ab0c95111601385748607003475c802706061114ae78ebb048a15d62ba856503dd11162228ec301da04047598303280e1c3c925800d1d72065c0838eb5020602d401391b1001e0de41258565235a07d2222cec301da04047598303280e1c3c925800d1d72065c05a844529ae46c2222c1071d6a04146708cdf2b9e3aec12294f50aca15d2181c00d1d720a340808511020e3ad4082802720ce07c2006c1011d66003414784451d7d00362fa8ebb1d860c0c767856d048604047598197016a03b42ba800d236111162fa8ebb04860a342228ebc8633079c75f8ebd06324892181c5f51d7604047598197020e3ad405a80ed04921c841ef91b1051a0a3c75f831f01ce0c0c0aa81a287bf041c75a8029004e02141ef8ec48beb17d4add46ed8b7241922fad5cf02023acc0cb8ec3020e3ad405a8029004e17d42b68ecf0dda0214762824f07bf11042dc820f02b60f7a376c1011d6602d40cb80ed251645e22face33215a0de22bbc42724fd041e0808145020e52422bacec302023acc0768021019a575c0658ec7087610e4765882d1d89111618c8308877f0efc03843c3a76e0efe00381de84130a3c0ef4101841204041278ece82030824080821f84863aea080cec3077e3ae4ae783c31c923af407e8eb501fe040405a80270542087c0f843c3841203046b443bfa9b2573c00d83bf1c92180c3028ecd1a823b1a1dfc3bf00c203f475a8083016a475476195c529790efe10480c101fa3ad405a80210152064c0c88ecb1d7e095405c82511d9e392475c8ec32b8a242a104c0210412032c93f83bf1d9e2f7cadf43bf841217dc1e185b91d8a15941df8ec2878708242fa43bf8042082406580cd077e3ae405a842d017249fcad586d31c91082610480b91c920354aed8eba8413082475f83c31d7a0a7c66643c388460efc75c806101fa3ad404180b50036111437d91d50dfa1c7c8b591d10dda15d476783c308723b0c763856d292e108c0618373103215da1e1c0fd1d6a020c05a8423077e3ae403084450e3e1bf437685751d9e47548e880c301da006c0138ec50786083c16491e71d9610ec7618ec70ada0cd436383730aef39241bd807a87873b147678423010602d403086fd0dda47548e885a507861364765843b1d863b1c2b6833506e6112c1e043c388460f0c19a8ec28aeb108c0768027088611047618ecb1d8a13648f383350ae908261df8eb900c203f475a808301fe02d401382e9032215dc39082090846110c22086fd1d863b2c76286ed09b20cd441a83c2841315dc07e82e9020203fc0138ce119be338c10485b72805338e2fb85768e43008406695d7019610f4763457780423b3c39080cd2bae032c763843b0aed20d62d282088e433b3c07e8eb503220efc75c8061010602d4a6c91d523a23b0c2b6883506f115de35a8eca8413083c9a98208877f56a41df457587860b24ae4421f99be338410f8ecf086a1594041866f0c9615c4766838f1d3e1b3a169c02703dd02d605a85752b4609f41698ce119be090476785b719c515d605a8235077f009c0f642d3816a08d401381ed016a0b4c76782412b450b4e11a8027041e08d401080b50052006c0138ce119be09fc24181ef043f15d42bb40b59d7208f475f82371d7602d40108246816b3ae411b8ebb047a3afc11a9181047e3b3c2208ec51d860cd42218ecb004233dc76382371d7608f475f80bb016a02c4076802900360b2413f82d705a63ad426c91e70e3a1c848e886ed07860efc2d28ec1043e3adc0d786cd006a39246e195c32b8133de11f8ecf087a33daaeec42b04824752901c2492405576e75e82432165576639f919524961b7c1b9800900e50f561ea8ebc8837106c1b840e581ca01f2aebc0d72b7557561be8d4eaba7)))) (q (q (ReplayFast.packedGroup 6 0x49f606a8e10a10b1a3c842522984f65202901c2db298d479e06e8e28a34b193c32a8b86923f037448f513180a644c2821c121024a0154902504180a20ce420283689fa710e4ae84e9d89de43524dac24f0b7241d231dc63b1fa50e561ca89b5071a0e141bf8e9c872b0e54820839907223a8a820d041073e3a6a1cac3952085461e08f811d171546061a2955aa2f3193c404516d8c9e203c3ed87e5102a19e430f86230aba44841a28109094945ae4af8bfea2a709ac84bc5d9212d45462f192d2a26b144c65c46138bc6184a897c25322a544a63028312a1d717744c250d99b9a12d2867c5cb2999430e9468678a15b19bc9f0471f8ca61c7a84dc66f20cf11dc25750558b9a4ce27e2c5ff061d3d4e2ec90ce8b1719442c585450b9e43648294f43a41637d21cac39520a932667fa84650a811cde0db92288d97071c91943478bc2178c64c41cb835e0184109803b01021cdc1a391e30e621b2c05e905d039609d42e5810b22413c7e65281389d9f45a41e880ca9d9b195c33595390c953b2e2a68551041d125e2e485e1092e4c12764c5bd1d8f093c2fb46138c26183a762c5e3043d3b0e23c92e91d83147485f4ebf81ce06aa75ec4b501ea25823f5c5e326961fac2b74ebba88a357a75cc5111e193ade08794e29cc7194c8a8495f88ee4674250805506d200a419e8339096a459409c8e6500ee45624acc95f12b2398c5204291a2520a42731ce63147a16645244eb58baa425a759c6611d4b193c89a4e638b0a398c5234e9f88fe45da731c5c90ca6178c67787fd106e183c294936c92b3149c4ac495f897613244af4e498caa203c34987e50eba3922726c5d1038e1f843aa8e49850a157a719d21b25ea4c126e1c4cb2295366e26594429ad31dfc6fa4d418fb634ee3bb8df497b7354c5ed4cff8caa5512574c65515d133de263914a8fdf17843f74ce3821e044c5054c5b8e1e155c88693348fcf170c3f349a781ce511a166d13f106e1d9c3178c5b059925ee4bd89a7156d338602a93e706d5337e06081a295430d3c5b349a7a56225ec1a48aa892f72a8495849399272269c088811712f5269e4d3810f16f533363619326995317849834c7381c249c261bd09d075d2f7e0788320974b0e0c1ef442f885e49f25bac445084e4e2a464c0fb27bd22162eb93f0908f04ac960484181ee057a41ac0dd105f013405047d38a261f4a416c51325521372413c58f104d20662ea93968dfb18b431b86fc879b00ac103820d049e0f323ffc5cb26711e5e32a909a8f2750b417d80fd256e0ae23c5c34f108d1d3e1b18ca88e431a84210471f82224542387c029003e0482386c70d1436043c5ba470d8222044c4f646fb80d2094ca1745f5887245b22bbc43f019515d67b98f4102763a3a231c279225d0f567a183d51e3e050473143d5827e04f472b43c384761d3a1cac9b5072a3a92151c54d0b35087e2e485870a8a183c3ff855c841309bc95541e7822e4d8424d41e18ba60224a1241db868a0ee45cc41b9840a00b20d8c5d50bb209aa083c50d01320d8c20f41058ca64a5a05cc5d9186d01d607b943c80230144779400d879200262ea8e00800b001410f80e71d7608e475f823b1d9e08dc75c80bb017239240048ba50dbd002610f80e71d763b0c00282391d7e08dc75c95bd234900160028ec30aee087a002c0051d7256940064005801202e4724928b001a001418d8ebc800b00340048eb3043e03040088005031e3ad416b8306800b576c75d80091d6602e40028e4880230024759821f019a02e47248083015e3ad4231870c801b087c06680b91c9201740048eb31d7e065400691d523ee46d403a8eb9051e0824008932e801b00340048eb31d7e01d475c828f110901d6a5b800d9d7e01d475c810503623b0400681b9010a3b1410f80bf28d63adc005828d00123acc08386df234e4cba083c107043d06c610f8c73043e49fc0d8918b03b64ada0d8c0b91c921b7c7018ecd0e1e4ada082c0091d66065410f80cd0172392402e87970dbe06c408286d31d81076e7618565055506c693f821e820b002475981950172392402e821f019a1e5c36f80bf001a338466f8ebd05320a8c0828eb7020f56f476141058362496a03ac21f00123acc0ed8ebf032a03340068673105e0ae475a864904f2059405c8e49043e49fc00480cd1d8646bc1c4871f09de0412004c21f01ce3b0c75d83d51d7208dc00486df231646542fa810700ea078400a8374820f002436f918b0bea3aec1ea8eb9046e46540068ec7084e0dc400a810703bd002600681390172392475d83d51d72087c06680bf001a338466f828d0ce6002476584ab1d920e340f380711d6e00dc2ba81b524b63b02004c2370172392410f843324fe56ac22283c30012366c39f43d5801a0f5210fc21f1d851b4e01b83952b6115d6006813905363af2128c4390df501d62b68074843f02e472495c504a23b1c2ba821f1d7208dc05c8e492b9e242c03ac0751d9d09462ba821f1d7208dc05c8e492b9e46241288389084e3b3c3698565049e032c0338eb30e42210438f4721832a3afc0cb8d4d1d951c7e02e878a843f092c10f46cf8362497210fc0690e3e3b1c8db8ec51d861c7c7638069043e3b2c21d9408843f02e472495c5085a021438f8ec70aea573c05c8e4900ea3b3c11d821f0d9e49842b28035254e) (ReplayFast.packedGroup 6 0xb8434d8987131609b413789f5a2b22e6a4c5c2e10d5e0b7417284b1126e08444c390bd25d20424433912117c216542e78bdb17b1261e17082dd05ca375c25892e902121a6c35486af126e219c49792a904e2486c3a991ed130e262c4f4cc1f02924d345d189e798c204824c5c4b125d20424170886704e244844c58d53134326842e78a909343172c605498ba8f22a624c3c2e505c228448908a0f0b2a173c5038d53141124be4978555096218e49bd93ad067a4ba4954802d01ea4e7a4b7c65d208924be49784b105ca316c974492f89624eb42a188670d5e0b8416e82e5126e0d1497482110a9a04244978be1184e09c42e09120925f195408485c9101e1a4c3f2875d0aba1644950486785c20b9435784b1126e1f0e5b187c30b222d723e1d3390b922d72258c4b1186116de2f68e00896302ec6eb82e505ba0b842888a9509622f745ac8a0b131613760a4810f10cd12c64e386a314f611bc0a484dd0f861f1c887883d0962530c26292e112dd12c6970896f09862d5c64e936d16bd0fb62e5958a859b052416642c19d2e12d20fac11717e902ee6eb82e505ba0b8435786a304220fb495492e902424034387802701ea03dc05d8f610962017c9d692a90a823e942908cdf263648041838ce9019a038476f8f9d1f2239cc11c8195006227947d1934107c2058c2138f9e81770fb497482e52552048407a80270e1e403423b8dd705ba0b8435786a319be12c42a085110a4233a498d830701c202ec2c292ed03ea50949bc85dd0ce63b441608ba3203d07d697492a9024203d40138477284a4de433982c103ea40cc748902b20723f848c4900081770b8417282111bae0fb4974900d19be1a8c35792a9024203d425885410a42480416e83071342009c387931b01c233a407c93ad08ee149c40180bb0b6e261c9a083e11aa624bc4138e67207e41a480b8f1b1d6241bc11c80311e1524be16e869b1d964f7a2dbd2eb0bed02ee066869b017649542fb85b727bd02ee05d8f171e36183477a40bb925e02ec6fc89e707ca204437887a908a20e842f3906e93cf40f411c9010930f403c831860520bd24be4d08987084a24ba4d0c191031e3dda497cf811d5241ac0c78431125d261e4978ea91d061834758492f8106017401891d513ca46d47c0903d202228c4177915a8963429425843ed87da375c1728125186214844978067130e3d3c03182dd05ca0584793806705c21abc354869b0d5a084466f85391b0e434490083071eae03340738e611ef200142138f370062064411c89e502c627d47aa498785ba0b940b0812505c2337c9008987060e3de2386c70d1342045c4ba492f85ba0b94170892f05ba375c1728c3102c2148409283ed05c21abc354869b0d5a08444f48d87019a038406e80e71ef227f44c3c96d05da261c0879442930f2d6c4b7911d16b125b64f3898712d927f67938f211e6e3d5c73080050322017c11c803113ca3d544fa8163084e3d3a4fac3e107d64d047a549e587ca27924f4cdd72149279e0878111169d2796212816292770dec038486782da1c9c391910f0f7e4a6238bc149021e4e9a1f6cdd705ca0b7417087170d4627944f386af0d5a51144f983ed126e04921f6c9e513ce0bb44f6886725d227ac329893b0a82148466f9201060e37d466c8f01207a1ddc1f687ad13d24514488493ba14a24c67fa81a28e2f0b9416e82e10e2e24be69a81a28e2f0b746eb82e518620584288869b0d521abc170892f0d5a14e46c380e713ea049438b893b1bea0bb43ba903d200a420430286bc8e2f28044ff8987126211bc24a812d0e2d27d6357847725524ba408490f3284a4de43398ce3058227d44fe82ef203d338e138924729762842618c6a30d361aa435782e50d5a3fd46c3493b941a282c6719360926327f44c38f211e8e3c9c1778c30896311dc258492f926624b4497893b126224de23b942492630bb41388655126237d466c86d70eee1eb4488855b126d24ee4979445127543be18887770ef21d5440b90ee8b2f165c6aa5361a6c24b729d3d3a7243525fe4bf954f0222043c5be497f935224ec08b897e9baf0b74a2382e52192375c28e84b6a3bf0bb441291df23da188c849522da45a424aa61c96324362d8aa5ecd3324195286087871f0c524482a4fc27129f1525e329865514b131262628c48a903172455b544785ca0b840d341e7869a079aa22cf432295510e08b898a930f261c4ff81131259261e08b810f130d50f617082c6937317242e089b8a85f17244ce542b8b76192aa12c66b2a5a12d2a04c51d03b23262a03d50d2085500e31e86350c861924ae953fd82ba13e29f2c2f522594f862e694fca2a73ad48a9479384fa1e4a271c38709c54f7e32c959095ef170457b42198b8e08620ecc4fd03b12e160138b84a50f0b8c94350df8a12437a9c9c42d27251cee1f1873aa49f0e8492746fd8a0e1bf2442c68d110931ce0328c72a7a3109caea45a78a16169a9cbc68d298506de0db94a0a6d3033ca68533580624da22a7c66f0a9d47ee21c91faa61311049f25307827a50aa982c06928114ad635f9308906b060441a52b182ea2102954c4772a414a9e06f955ea2270b7c889528f85c24a3a94bc5c327a14a362e0949ea517194c86b492580d624925c2c01b17091fce32a87f2a4a31744928421d8ba2087293fc50d27f9)) (q (ReplayFast.packedGroup 6 0x3a92147c26f096109a6172809d04bb176411940218b92161c01040c5815201ba034c5cf0a8a4c82010c545259d006600c825d110e01a4033885f252a4e7c2888b6710b616348a082e905de0abc427401980320314034806700420a34184826927723dd2134c0c500420a341848065110e01a4134813f1d120a3c73b4021817e068c033806507aa05d40c18109110e00844609247119a24dc9074021856a51d4599401980ce01940108019024e0f52134c06705de3dc212ec06900ce097431d82b528c22cca12ecc8f1106221c3448599018a0c2406385f7017e09a41bd82ef00d201947fd902320363a247eb825904ba242a5bbc54529d12d9e03492f927aa16148754b638a8a161c2ae4b5980aa54025abc6512781138e2718ead209641625a9c6470c7a190c324857f2676318a127c5bd049e53aa271cf6f09c63a9a5a7d28b050e18a49df4b438b964c3a58ec3e5102129ee9c18a5c9463180430690188deb37bc8ec85070de924be4978f63155d287e02e82328837287c007841a941702040428eda89d713ac21f8e96941356bc8f846dd8bc21b72320c673096a4e7c3208649141128061988a00941343e48d14a07991a325c9158c809403018c21a91d286ab1244020835493ff121c242802c93fb40e4302900093f7293412d8a9e926313f435f851d126127d635f85408b6f16dc76449eb93d63a143028eac93d718043018e8093d3195408b904e93cf11049af45a98712400a1f4c3e907c616a24f2d10329ce45da4f1c6591aad25de025836c92eb11fc2594973904e166c81b4971a076519c7f24255828a0384828814504a925be835860320211ab6182827f241d095628180e100ca31cc1e884f709f2095432288190b7a1ab42eb91d71a7e537a4b6d0e319e511a6075846892d74e4c7138d70926f18f4988492b869e505c3c5486799aa4d2a20bc41d1cba105a421c09d0bb24fe23d8c7b118ba174c59d47b18ba2173c58e4769828a4d72148c29106211a6e96b92dc897712ec34d951716ed12ee4b88977097625ca35cc65119dd1a6e26484bf16cd182e32894588bff44648b045fda24a472a258c661208911563278fc8860f17248b642eb8c12210a160d0a1297d089e64a802d0aaa456202ec2e105ca01740d340bb8b82355202ec2e50962115405d805d044e04249748e7d05820bac92f87db0cc20bac183897c89bb14446ad42c182124ba44bf4227817612c402e84551bae0b941609247170e27cc0a4920d0eda1cac11342c1817612c402e8dd708aa0b94160912b0a2204b425b427785d6432a0fac2eb04ee54ba02ec0bb05ba017422a84b103ea17f426e92e908ee535428882ef227e450441b87550b224ffc5a944dd896202ec17282ef024a13722fed3c516a9137622a82dd03ea0b8402e82bf860a0afc79d41f585ba12c422a80bb05ca04249748e7d05de19940fa84dd0d72411c41b883f0fb61dfc30487b089bb0bbc1838cd883eb2d540fa8a04860f17ec86540bb896201741728dd70176115418382dd14cd0c1e17684dd02124ba473e85fd0bfe27ec183865d12fa17ec66c45ff822e2edc0a4957e8bfb04249748b4b168613144b544dda48e2d144f1814922861c8c8f682ce88ab01741709284860f0c44166d20b0f810b06176924706221ddc3ba8725210244fc113cb87228627ca02ec2e50962017411384dd058225fc618851105da0c1a160c05d09620b941708dd70176089c26e86af0d460b04288893085830bb42fe82c1059a131422a89ea85832e1c16089f28bfb0bb490d87530eaa42043bb86bd246a17fc9d944dd8ce64aa4974812101ea4de2166c92b059a25d222ac2ed05822e1c183d381227d0b06176814922861c8c84091ed2459089e17286af126e0b9416e8dd70d461abc17080bb1262144402e84b1044e0c1c1608a5909862952160c22105810c1e49f89272a322534138814923be424c2e48769109a460a113c227129624fc138892712a21724ac542278d46327409286af12621484288822714b20b0655f84dd1399089e17686530442270466c81111ab2337c91283070bee182c79942218226491a02ec2e505ba271416e8a5105ba0b94351805d0d5e527449b896d05c224c429081250d5a088411382c108aa107466f88670d3619542fe882b22422a0453f87b30c52324424c469b8bee16641b2839514f9115635186af12dd0b066eb805d210619cc4f293111bae017484189e505c20b7487d82c1233e089c11082e50d361aa4357949d126e04942c286730d5a4f0c15c81f900d2115421083450caa17f440491c7150d279633986a90d3612ac14d864b0b764f0a160c6730d521a6c1608b2105364cda4c5c125255204824c3c5e10b824b4a4b7cd59126124be2c88f6a925b00a400f81288bfb182c79a85fd1e710176a1e82e50d521a6c02e92a925d2048493a89e680bb1a8c35782e105ca02ec49882dd1bae0584354869b0d5a0844092892d12da3c8c4338e5700ba14e47a08d8701ae34d406e80e71e7600147988191047200c44f28f3f1e62467c3028f44925b24b44ff84c51409219e17286af0d521a6c35680e11b0d12c634d82e105ba12c4433892f13161aa435782e51bae24dc9748109255208444c382870ea61d748f6881f13ea25bc4f48a1093eb1f0485e498b84da09bc13889f4930f24bc43384b105ba) (q (ReplayFast.packedGroup 6 0x12c479d4f758962164456189d314e62f9474b4c03a47a12c42c889d314e62b54330826f18053dc62c88c169edf141479d4f6b9906534a7b0cf71027e3a227aac2ef149d3d1e330865f179d2d4e31a8b529e8b2a642c48a9a9e7f143479dc66f1e7311dc79bcebd23391206014848112c12bf679b8afb0b862bf279bc5c70ba22f42799c4bd28d93cc62588a6c933714744cd4e9b822e4b6274bc26f2b152e7633a8b9c8e1f4ba43878c3493c717644f1453791a23d421cdc6591d2d0e4e1cd85371d360e4c7514f2788ee13fc27c945b1d713c8e8c78eee9e4319841378113098a4bea260c4cd0982269278dc675125d3c062418f0083b336e40ec83d89e2f03ec5eb431d818203242334315862a0c72785c0e908cd3c2609b82b89e0319cc9174ef58ce611dc7684ef38b8a0ef4a1a4ee786b230c276fc477217e467260bcc1712a13b6ea3b8a5a9da31964325869909453ae632c868f08f2192a758d51b00593a1632c847d1751321627986a70c95317e99883b086030c040654c3d8a1a19146fc84a2987304dc0904c35a5520da49d644b18b2212c2159c27905f60acca1642278d1a089a258c67529ee19d449784b10ce6161432e8c390a0a365c954937906b204dc0168b8b186930e62588c3d159a254461c93891585310609b8640987319d4a7b8675125e12c42c289d312a2142461c8ac31b2e467495483591bf230d46184c398cba12c461e8acd0cea30e261ec51d288130e69ee923e896312c456a4c3583d2459a258c675186a2a1c91f8951099609c432e94bb187a12c40848acd23922b0a61acc3518720bec0638c41159930f632e8513187931064a8865d0a26132c61ec9090c0243fa61ccc3515322544265865d1b8630e4920881305d2180c84080c727322b3261cd14b103e1dfc6428603061d30d656a8c3513a50bae30382ea986b30d433a923f187217345f281ff148d30e64a884cb1a5530d656a89d30cea48fc543827118671974601d33d12a12f962e08ade975f09c4ac589d2973b24bc5ce4bab8902317a5cec7c1102a47145544b6b858640da2fdc6090bf652925a6d46f25d1284e2378b352435266e23b94d525d11d0628e8974896313142584307860e2aba23ac2f5210247b48968511299605147864307925e266c3a08b4d08ea3b445a6830708eb2eac5b582f508ea45040a28eb914252d365a68be4933724bc3a0899b14fa3b3c5d58b6b05ea1f0423a9141103a051428887d91e1a067c61c8e85239630f24cdcecf180526660a494bc8e831d045b68baf188230d42e48e7f13351d063a08c332aa63b3a3a0c7410b223b3c3a0c74117562dac17a89991d622e724cccb6b227a044c4cc4b9da93617ec642474197ca2e743a08ed18b923aca767c5c926713ad62f09484911b143c4464a13942630e2758d5552aa517b62f585ed01950836956820c9d5b4f3415c4ea78ca24b425a0c65922150c1e2c8830716812d365a6830788ee0c1a74bc47718bd3a1662093f518793a0e0b2818c9ce750e40e18e67a8be09a2601cbe51882300c13b8baa9cbb06d492e48839bda53023a0c88317cd006600c87408c83006432049ff803227fa113c019044d389e00c91309c2b006490146ad80321ab26fcc019230d375e00c8ece8aef00642bb48c9803223225c5c0191715317e00c8c5e9bab00648db4011803200426abc01924b534d600c946a816b006405a445f8032117a3fdc0190ff533be00c9580975300645d44ce9803251f2671c0192749337e00c949299ab006496f42618032098264ac0192899324600c945c991f00649484c738032444a631c01922d1318600c8ef2988f0064847420180320802618c019188d302e00c8c9488b7006422d427f803209fa5eec019298d2f6e00c927e9237006448d4bd980323c225cdc0191c292d9e00c8ce89667006493842478032091a49bc0192401233600c90ba8d93006436446d580321b52065c019019500b600c802c88fb006423e48a98ba222a2460c1c7287e3a52454c1c713d122967a98eb500452286087938c913b17649f8488d85ca02745cc818d0772528a443c2e30a1e488a441c59117c921fe2e482d090f7006416f815925aa0f4ca63485f88861bca42dc7fd27c1213e16f91b2837300641b4851f02b606e241cc7350c95201627f83410e6b006439a477b8a0233aa3a6ce950ef64f8231dc805219d0cfe2eb86b0867707ec287809d0c760cec19f8dd48c77006416f9113005a0b5c8aa45df8032458c0fd89fe857705d40d140eb86b64ca2033c8350302048409280fb22990196073932480b703ac94940198c7600642ef80672106527433582bb252a12d402d851108da019443f8883114222749b685450fe620e231dd3770bbd183e19883508bbf22a444e82b58cba0ad2258c1131fd90f562e292e2861313fc8e140c785be3fba05fd1950dbe4eda012c42706e10066012805b0032228418488a900cb166444640198032009601280bf2b0d009618488a880330c244548c8f0b0a006484880bf0cae1a0444e854500ca21ec0129099034501962e4888700ca3b9c1ea874d0eee111c3f083af068a4022012cc8f017e227400c86810b0a12c445281a30bae424406380bf272e119c6cf80248963172432880650bbe1f6c3fe860f088e46041d743d59d2a221a184c0190cea0b1a15ac5c90b22) (ReplayFast.packedGroup 6 0x304a548d0bb2461275e1a784988ab7045c145855b281909de13b84b11d9d19e62a68ba884ef16444eb8a6b0cc2193c33c88150fb6275c5358b53152202ec58c81ff04ee29fa4ebc59113ad44c62ee82ef20392f3e2588bcea24b17248924f31a7963cc2895c11708a944962e58b6ea03337b48694bb38a06406223dc4ff1765102e27f840a81d711ec075424f8d1a093a674c50b19d132163478c8480cf013403345a9884e16a2386c1670e19447627f9407239124a649485d1109944662eb953b04c1444e137827114cd2ebe7a38ea496a7444c2c89113175e259c25885850cea53dc5a98ad51e672b0c8388f32975f444c0cf85912122444c4b38dbf220644648388a87175e2b0a88cd091222607fc4b34c4ba9c2312a638d4e118e1444e8389338a2173dec752467d899619f440e87d92b1936fe32c8dbea20719d491f8ecf247a1ffc5b74dbf8d1a175c6df50cf89624ce2848d0cf09624242867d0cf220642425a9cb531ff5440e4b3854d0b0a19bca5b857ea1ff164452350eba5ea4e3a867c67529ee42425a1c84d12524bdc40a43f196860fc42ee936692671c3449950cb8a1a006c08f8e82a03b193cac44dd7874a15025b4c1f91bad19de08b92db253e19da59ac117166a4d6a071c0e304652d962258b6516d12c5e2e585cd162d3a2680d901d07123a2220bc43d082d42f6339864b096a0a7c03b50bb905e03041074ead9d5a4d4a0ecc6c303b1424632e8b191d4920e634688389ce72b6c4ab84bf159110662e08e7281cb06b40728418a11f276455e8089149941e62268948a0e7317464083bd192d315e1e480ca98ab172c62a499f98ae313425f899ea0e3172ca40506f8b9a17245234069869e01a2835c25b147118ee31d958c98db31b41a78c569087143c42150598b9241625b8cb711011418e12b941099cb17744194c758ca233922b0c82b101e1ecc3f285610c4a151424c8c74a0bf348c6688556888b00d4222456f8a8a15ba764c4431d912f3e2c68bcea0b3173459850518b9e1a4a825c54d0be140fe3289558a0730d3c9e9878a967717342e48b3a92cb17342e48964a047108480fd401083d40664ff84f4a02f0564281848507a613e280ac68f26c5123e40791cd25721f9424745f78182030c2fb47618b961d8261fd071187d3d867b0901ea01f172c2e48c5c8d0f1afc343500d8b9650ba675c68d19d5402632894048c27198c3094de787a2379a58cc5cd0b96172458c50058466175cae94c2b8b4630aa801c5ef119640ea5c5c66f1716160a6f4c3e712d530ae497874688cb10ec2324c1592c200a4a4143a3982a2b9a1cbcde907460e5c6154bab8d1a15342998bab00593fee346854d27bd3fbe5f584b689b7136c59384c312d13fb6014836a9f93113c2258ab49f473e8c4aa4c3f985e113461f4d558032160a557d339155d216642c8d5498e731cc73b4fa3929e2524a5a894c9e1b142c20f4dbf8a0a439a2b5cfe1027e3d9a2b4cdbf0ad215ac8174dbf9fb6159c7f34d55a05640547484c739fb60e247ef4c3d873a0c1a271c0c103490e4e1c984e298570e8c9d84c23a73a3a4a42cc8591d1e0e147464859871a21624b7c96f20de405c3029068982b2af41de8ad2981b17646c3430b81920c2a3f3c6510fcd2f5687293c68abb194c40787e5069a157431292b897a314145e5c477233a19ac75e4bbb8b0e15144954bb388f2102c19c84f8975b495c5c58ba8973309a412195d2969b30f4a3a4a8b84d2442405c81b300ae0ce469a8c7316264fa24ebc5cf267126464b3864f0f82205c5cc880892234b74446c911021222324c1c0d700dd102e23c8dbf1e1902ee05d89d71322260c26684c509962eb45dd8bcb1aa64eb47b78bb3068a2f542058bd09323275c4b38661151630344c84a8b93ae02ec4b384c5169a02ec26584cd0cc2259c5458c0d8cf2207c603c77f262d2a2e4eb8c071846354c7b793ad181a30ac1a28a8a969b305454ec2ef21952a2e2058c2693af259c2e09338817702ec53b80bb12aa2a2c05d89670cc219dc40a875514c64bcc4eb4a8b953a259c3308677102a1d9c3aa80bb14c641cc5458b4d158d2a2e83c8a8a969b259c3308677102a1d5405d8a631aaa2d341354d55817635545314e738b922b7a6aaca9d12ce198433b88150eaa207c3bf8e731ef6355254ec0bb15393e7e2e087da9f3b019413440bb92ce02ea759d3911d653e468848c6101710d7690b835c99230324648420b819e082a452c50f11491dee347877a9e2f127478b4b638b922d8a427c503109d36060748d80970b00a45c24a0b8106282a2d3c47b0b4d085632a821499c71a446714e59805239627bcc66b22d5348621a8d2086bb142c1ae4bdf8b824eea105c03d04151f360c987cc96eb0e245ba4ba5806e2e92104c6610411242e0a08bde847f08fc48546d18caa1b42190c14106412e662e485c117a12c5658a8b989eef260408789f89eeb007c04d805527f13dc6668805506d93c6e337847712c1300e4b38ea497cb096c91a4a318cde11dc75e91aa92df28c44b7488d868a22324b3c9670b2212c4539496797ca300c28684b11e36354c79f8f7b12ce2e425f2cf751ee2300c2c8864f15be2f943ed88370bc24f6c0cf8a989eeb164433a923f17ca526a79dd5131481300e601923c945b16345164c038cea53dc7ba8c030a0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x66c273400982be06840ad84e505b62d4c0048ceb0bd619c41948ce50566066c982415fa85a09e4346854d0ce2057c34e864b02b641fc0d0869f1c02066c2f6415f8a9a19c4272815f0b0a13c499385b10af113c689b81ff0342057c91f84f103a250b40ad86a51c0217b495886591a16066c4bf44f1a8fe2b820afc2fb285a06840ad854d0ce2081413c91370d1a13c49e6815f108241fc15c801b0052192c74286a512fe38042b98d2c89e3067c89b854d04f21a348ac85608343056c2728203285a0bec16d91370d1a16d498481a10cf21ac432c80cb256215dc5f08b5309e21dee0cf85608cf30ee40ad854d0ce250b40a2827903fe44dc346869d0d86192c23686790ef612c43e088150c5e13843c9905516511e4e270933927be17344948aef28362c7a3bdc54d0d1a4f7c4bf87930ef613823c9cb2f170e289c4d885cd021e429c0b6477b8f921cb40b689d88cf309e4346854d0d8606849849137141e45643618b530ac339cc3c941a18b6a056c2a6867109ca09e40ff942d0d1a068434e864b033641fa0d0c0c3261250b417d82db226e1ac40cd8561034214922b0c84109e212c427886590f822d0c68b44f18cb225fc68b415b8a9a19c413c942d05f644dc346956f1d72056c2b083cf26121c24278864b04ee25fc0928d168ac311fc33882790a9a3ae4ab784e5040607fc89b868d09e6192c3528e012a76139e09286a519aa24dc20e827712fe423c00244e5a85a09e433c84e509ce13a42b086710a9a32122b0c6a703fe19e4ab784ff09fa0b6c350877b226e09dc4bf856115c119e6a16817b0cf11e4e56d8ae1159229945ef89568cf350b4353815f20fe006c01486790ce61e4a1d1cb530745448e891921aa1bf14243478db90a3a437c4d58540a3a714347bc51cd8eaa1eb48e6455b8f5a1d542ad8ff2988b178c62251cd850e18a4a2b485b9c9a216a8b6c5c112ce52a2814d16d15313d3e8148f4e85cf060c1734c47988e04e269ac64b036a040c69a51c780c6021421691d4a38b08dc82d51c38ce64c4a0efc6ef23a20aac2b2859c839706bc0e5823703bd1c8634f8720a36f06bc0e5956aa36729cca8e8acc96e3015c0289230962b17245b8498d8b861944305880f068a1fb458a40938126217a46bc6550b82178436e87db104a20dc8f686bd09b24252049c2df0d1e17541e7898d11ae18cc32290a90125413e182807693e31954827446980ba11a411948318cde3af2212c42507c620c20bfd1a7231610cc4f8817e93570fec4d545f78bee06aa116c22d04c9468e064927a95572a3c4338aaa9fdb006c7f6518f8bc61d328c4d33707ad461e9a293c688fb11f425246878cda1a1a8c1cef71c960e2477c51819fb610cc7f151758962411a49cc5e3127145b612d8a46940f41cc503516b927a096c4a25169887e14928b3c0650465449e289912725b9458e34785011139456e2f186630a224402878c67321e11fae33187eaa2ab09f49d1514d8a020f3c9fe51458caa297a593cb27022e2782416c46f10590cb68fe832c8bfb17f4a7250f59856278a75ad10901720d141dc90f497bf172408986510fb60dbc73191cd0faa11b42378345069e2b4c55e89e51d6a2b9a0edc49703b62f7a8a0d2b90c4a3a9a247c651091d44fe236957ca263192413d827d2a36128c66f8120a03f407c230504b94c6071c5254f4592920d3c4a54c6d9e8a24f24b4c9e1021e25a2583c4612091158632885c910121f8c2b08b070b0e2d8c636904b22a143c613e91f2945b11847ab45618b92194451685612a9a0d3c878441781860f2420b81c0a25750746af5105a66e0f72881d0cf19bd2d66286811f16b2542a867c11f06c2542a866c4c3270d01a63288068a0fb04dc1134d399a720da42524b978b0e2e5a825c44d157928b6328880f0fca48cc5168b96a01317548bb83cf179d3d160e3893e945b19445164ee78bc2298a307d5650c1d19e634686789d933b2c8ba9166867f1a3419f4d9b8c92546a695d52314c5339617d910499bf3b9c66f4c578a1e026483e4c438a9a17b42f8435f8a1e02641af4be18bda0032049c5d5219a16f40498018979f3b242de4b0da4764cd242fc98d0c8a217a516c809264640224c6c3cf1319283e2ea85bd28a2315a42fc68d0a1e0f3c40c88d702b2217a43dc02b270915ee286815910f6047c5ac8308850337b409c828126f906e62d3847906121d3c0dc4455903245dc2ee8c4284ef09dc55b83ed87da259c99c8f7b07db115488185cb219e0fb413b864f0af6366ca0f89808af7193ca0f8bc888ab28b41f685cb141e4ba4084827708aa4ba4084850508ee15ec8908bcf04da3fea507c277267212c45074a2d945a259c99c8f7b145b172c13b83ed219e4ce42c28a2d141e29cc74b858d18de44c48254a0f8b0a193c5a38661141e2e42516c5850c9e27e43308a2d141f0bbc672904a87db2d4c13b83ed12ce309c2e2933887db2d4c13b8b5d141e263c08783ed1842132c1048d2b174e174c2588b0d25fa07fc5f043ed96a609dc5078b5d131e043c1f6865925d24aa489f81ff02422f8401380f917563d1489e43ed96a609dc5ae8a0f07da259c61385c52256304a1f6c3ed16a609dc5078c1316ba045c0ff913f96a609dc58685d308aa12c4a718ba687db2d4c13b8a0f07da2f8285dc05d05cd0fb65ae827107da) (ReplayFast.packedGroup 6 0x31cc06b83870952512c1f0805108a23f6425587a6870f36446c780c30056081c1148d86860737bc60691d8855f030c0d28207805606047968bdd035a00aa0d1c04d2489017e0618318805700ac7b3879b0dda3f6477280c303463f842b5813d1cee3cb46de91eb1fca0dec02f83871fad017e7ed842b00be034c0408195040e3f8c6478fe70ad23394aee42079fb6034c294820706063f74140c3e5215d081e3008fe683473584157402b9dca00ac69e8f2d007237b47c481690f3604e4215801b01a6111c0618fdb00c6068c7ee8e1f06f601ec63941a39a7a3cb401c8ded1f1205a409c80290036009c06183871fae06441218207050238540d14387863e4992015c79b1ac22f8477286ed1fb21e6c01589a702ce3cb401c90f11e3e09ec7f280c31fb60e1c70f8fdd18c2012c73b8e090ad209242208d6297c31bb47ec802b1e5a030c6de8bdd9cee05047f049a79e5a43c40618d8f1b2247f40d1908325d20c7ca56897f1e3e057413d824326ae40c413b85d7134d00ae3cd86ed1fb23b94061802b1b7a2d9c5c9ce770062015422383391fba3f6c639957921e500ae3768fd900aa43c43cd8ee51fca12c45b3802b06723f747ed90f317ae0f941c3868919be0d6c6174b6780aa35843bd49b59cb217967ee8e1f1fb511167ed80551b1e36442578e27107211141f085e48f37030c3768fd90632111c639879b02ce3b9406186ed1fb20c6473b80311fa226d47d580bd247656c24dac79b02ce3b9406186ed1fb20c6473b803101a6015c99a86e123c62e4c045479b8dda3f6406183191cee3f842b581412a523cb2376c6ed1dc91cee4da87828ddb1cec7f0442b885610a47f38c8f1fc501f6061807c895747446a742078102081c37682111fce022c12091da839f48ec6d140c381861e6a06ed3030dbe462c9e88fda818703840618fd901d23f7c73b8fdb006e0cc45ba40c381d23f7c06180cd884e3f6a061c0c3039e18f432484b5039e18f432482a501fe2582061c1cf0c8e18f43248bdd01d23f7c06180c11b1e36447eb80dd1dca03845b38e771fa208e47f080cd032206547c48f671fb612ac9b486df231600946b8832f1fba0b2469a83e1088912ae0a08ded1e5a09e46d940cd9cee00c40408bdd019a49820e7c1cf01ba3b920e7cfe101d23f7c0e78fd909561cee72d8fda8957073c7ec8be1018603045b38fd101c239dc5ee80e91fbe4da495f86df0422084c3c08fab0c0a41d47f385a50b721cec7ee41cf97c2030c0608b671fa2038473b8bdd09564afc10882131f56015c0e744ab97c2030c3cd80c116ce038473b8fe101d23f7c6c78d910ad6050479680f5095a12ac6688e27088a3f6a5f0c0c301822d9c7e880e91fbe2f840748fdf07ca345c7ee4bdf8dde47449e844459fa23eac222923b20b926d68c593d08f372f7c7ed80e91fbe3f8c226879b1fba030406180e91fbe24dc77280e71fa231ec10882131f5626d45f04c7b8182030c49b8ee501c239dc5ee8b0d10211e6e0748fdf01ce3f4406080c3126e3b940708e7708522f7419a879b2b0a2c723cdc0e91fbe0f945ee80c10422084c7d590750b4a0f043cd86e326692f7e7f180dd1dca03845ef8c7b1fb92f7e0708e7700622f7c0748fdf08522f7468380e91fbe345e1f083eb13ce0ce47ec4ce5a3a2569a222ce77088a3eaa642c1411e5931ee73b803101d23f7c2148bdd07ca341a5f0c6051fcd2f7e5ef80e71fa12f7e7f380e90c0a3f7a5eec37b01d23f7c6398fdb172f0df49408fd8972708440e74b77a57e417410889b51f552d3e2a98f889687194490c4b279a5e34b435841db8a8e02748f7844703b5216e2c3885a9033199c17785e326d51d1610c92e70e891dc604e91c113620f3c347881903fa191432386310c7207e43b88d5720092bbe83b818c941f27fc63d802c9363055c243851e90bf217c1354929939a2964087894a91af17842e092ca8f270bb446b477b981632923b8c50f01721b5427947698efe1cb4189906302e519e60a293548ce303ac28582dd26a6366c5ee465f877a1b722fdc65519b116d632a85cb19b116ce34f82e50122555a2d8c5b10212448a2d8c50f013a0b943b4818c8ac30bb404e8df50eee1d543b3921b27b24d3222dc653169d0d7e2ec845b06be3e42278c66505ea5232273c6552596189c89044e588ee41f48d74455896229cc17785fb2b1e180c80e442f87f2427c7e98d2306ca531499991c885f72e8c15a89da85f30bbc53442db895e12dc2418138859313bc59042b386660f9c2178b930119074e5cb8b948343197c5bb940e802b00746bd4007886a15b4aec81d3002a001cab4837282bf0024135415b964e2bd2004c15b09620b6c00484e503fe44dc2ce81d116a6057c6c18fc3065233aa0afc67309ca056c5a99137001216740af82db19d64adc1948ce482bf056c5a984b104f2002495b82fb051a18b46fb8dab057208f40af877123ee416a0afc4b105f637dc31886330baa080ca1682c9061a0a3417c819908aa39049e68bcf033615da0adc00903fe44dc0ad94f70b3a0744a7f8d8282b709e400492b7285a0bec89b868d0ce60ae40af93cd02b616cc8ac877a82b70b6c00492b7295a1394346815a82bf0b6c13c8009256e52b4272868d210a16cc0adc3290d610026272820303fe44dc0d080090d4a196470085eb0bda)) (q (ReplayFast.packedGroup 6 0x3b949b482ae815b1014417403f9fb600fc0568fe1070a109c02a80010a4e033473b80d708a20f841b640cd81863302056c03d1259017e7f083852b0500fe7ed8fe1070a109c01e80010a4e030c01f833901d63f747148ee501a60a0201fc49d09123f6c7f08385084e0004293802b099e1edc3dc918b0f4e35c47ee90bf0a3a10fc590934307c23b940698450807b062c69f8e77006200f47ec805502ce000401581751f1200fc7b380f51a7a432402f8fdf172631cc03a83e107ca3f741ee94db09ca049a02fc02b213e3f847ee807d1fb500fe015818f007e14e47f18cf30e0e4644a7884d709b2427c7ee403f81e6063c0158cc91fbe39dc01586df26d20e7c7f0403d9fc2059c061803f1ece017c01e800100560e6403a8d7704160f847ef8fdd087214e469e86732a7212ba02fc7f91ced00fe000805f0f2200fc7ed405f8056048a01fd41528523f7c29c8fe2800300ac06180dd06f600040668fd9007e0f0c0b3805f07c20ffc772803d00ea39dc3fc8fdb1ece02b404686ef0dd646d40bf8cf3169e3f8a056c0dd000200ac1bd83c302ce017c1f0803f07fe3b940668fd9007a01d473b8fdb1fc2030c3fc8f67015a4d443c8812382ea43841184075a6d2033c6b6405f80020aec01fc0c3007e1fe473b8fdd01ba0dec0158fdb027a0604026805f024600fe7ee800101ba0dec01580c31ece0bf41d58fe11fb639dc0d2803f1ae23b943c8882f21c20f84679896b1f12135c03a42fd9fba03347ec80dd06f63f9417e804d008e014c7728e771f5615641a942fd9ece3f7406e837b00563f6c6b8879121c233cc7c48175005603741bd8fdb1ae21e448708cf31f12017c95141a5819a3f6401581670416062e0c08ee4819b000406e837b00560e9c73b8fdb019a3d9c0c58fdd007e35c47728791254e43840be8230831739dc7ed8fe105fe0aea09ec03f1dc9033602f818a800304f47ec8fdf00be062c7b380cd0001062e02a80f5024d000609e8fd900aa017c7ed8001031e3e240ba92a280033f847ef80dd06f600ac00080130dbe34fc4c18e768027462c8d38371002647c209ec0c305fa3f7c09e8f670056062c7ed413d81861fe40d2813d1ced062e4b693d0827b00ac0b38181070d037601580c303163f649778e77027a03747ef42fd9f1205d40d2413d85fa062c7ec80c325de39dc01b8fdb027a1b7c8c58d4f17d6460209ec02b1b2204f217ec0c325de0bf21e1c05f02490e1e6bb8ee485fb4c540c5c2fd03150bfe015840f07f23b9403e8fdc85fb017c7f6418b97ae017e7ed805f1fc2062c7ef84890056030c1c2847705fa03d41c385291fc647ac0d18d3d095a39dc77281a5078600c403e8167023e3f644da8fdd18162d9c22242fd85fa062c7ef805f1ece0bfc8f58e7685ff00ac93990e119e64ac47c442fd9fc2062c7ef8385084e017c01580c305fe3d9c25b8523019608d48f58e7701ae30048bd81951f123f5c0ba812b05fa06a217fd20500aa017c7f0818b1fbe030c1c385291fc647ac0d18d3d0a463b940d58b9301960bfc3bd43879fc2062c7ef838500be00ac4cb405f80be3f840c58fdf0056030c6c78d531fb60fac08f811d294e36f41ac8e7724e6438441a81751dca3e2403e8cf31fba3d9c1c38805188d0fae06181a487874f4401e83eb0c1d017e0c583b50316017c1d6438787ba2c841138d3d096d0abe6608e76840f161c2c689ba8317081c23082af070e3f741bd8fd9066612246cb818b1dca00f41f383510f06462c6b88fda870f081c15dc0c3070d0abe10380c3070e0abc1d38e77040e3f6c7f08fdd005601f441a8ee485672c9426842af88c2081e7ed8fcb1fc200ac20783f91dca3f748508206846333cc7c4420780fa39da09ed36900de3b9406a82311fa101f61c6803f866a10b49c593688057030c0158fdf007e39dc7f0856b02823cb469e867300fa04f40d59137134611dc64893c6827b36440158fdf007e39dc2b58fe102823cb469e867300fa030c07a898b0306363c855818502ce04f486485391fc614fc7c482071dca00c406793e717ae3f641598fdd135642720c2c53d0a7e14e49d68477081a324464c413d857605d4a56815c80fb00ac7ef807d08ae030c599802b1fbe04f403ec0c300563f7c1038ee5007e39dc2b58fe102823cb403e8fd11a7a19cc07a81a50356059c1868185184a32447858cd51aa63f9c93c83c31f55061601f8e771fc2050479680c30ad606940ba8f89030a059c0d58d3d01ea081c7728031019e00ac7ef82ff1baa4b047ee90a51fc63b7c1598bd71fb101f603e8d6100563f7c09ec539007e39dc2b58fe102823cb46168d3c80fb00fc73b856b1fc205047968d3d0ce600ac7ef80c31b5230946488b9a807f00ac7ef813d0a723f8c7f090a11fb201f41d58fe51fb650a43c687851a7e487c796803f1f5504f609e8d3f1e5904f60158fdf21423f640618109218e3dfc09e86a10a1e0abc7ee8387863a3752157cfe1040e3b941f38c49257a267a09ec02b1fbe42840848fe1027a3d9c8638f7f01864dc4a0c8fd9040e3b940c680fd1bda52b489b8e831346135c23f837b263a3f6c2a98de91fb9081e0d68e771fc215ac0a081a31e5900ae0158207035a39da103c2af040e00ac06181a50a0e3f844178c84855f0abc29382071fb6109c01584470186363c6c883031cee) (q (ReplayFast.packedGroup 6 0xac0b3803f024e3f62012c09f1fc600a47c480391dca3f841dc80c31cee00947ef843907fe3f6c1c680a302ce559c02f40a380023cb401592a704ee3f6424882b32851027e01c8ee50186363c6c880a3080e102404f809d1b0d027e00080391dca028c20293751fb2030c79680291f1203c41f083ff1fbe029404f816700563f8468c87030f124fb47ed40a580023cb47f0849100820e440158045009e39dc7d593030dc21e148b7835700b2046a051c43f00023cb40148f8901e200e47728fe10056030c06e8fd902320294051919302ce007c73b8d1912160f5c37f80a909ae352208cc0c30246007c08c94ee824703747ec84eb087e000479680291f1203c401c8ee51fc200ac0618d8f1b2202840b38d190dfe0eec0c4812307b62e141a084d702a2063c0c88f671fae0ab409c4123818604660fc857681bb00e40938ee480db1cec9f6402980723b9406180dd1fc613bc03681670e12058400d8029013e07fc74e406d80da3f7c7f080391dca03747f1843f09de4d0c7ec80011e5a00ac08c8f6701de346437f918b282a3f6a08cc0dd1fc613bc21f80c301fa457409c82790602329206ec0391dca05dc06e80391dca0ee40368fdf004a3f840008f2d1bde10147ec93750922273206ec0391dca0ee40368fdf004a3f84294842900023cb401581671bde0f842028fd9008212441c880dd08a21e9c3c387b906ae0ad426a40dd80da3f7c01c8ee502ce0ee401291d9019b0364056c2231fa1009673b80d7004901b601c8ee50772030c6c78d9108720ffc0368fe3015a13a406681671bde02847c68e77004a007c06a83d91fa2175c192822f215606a2066c0ad09d200048e48d91018600e4772806d1fc60ffc21c8fe107723cb40668def01423e349538e77004a006c00f8fd904ee03540ae83d9092228847e882dd0bae4f8c95240cd807205dc77240ad80723b940bb93c880db0ffc27782c90bea00a400f816503fe028a01ccfe100023cb401580391cee033c7ed838d26d201b47c481691216037403f80cd1fb101b601c8e7700563f847ed838d26d21b943dd86e10f0a1b7c8c583b900da3f8c0008f2d09de02b484f8fd909220cc49a88fad09a20d5421a8589034102b61dc803900da3f8c2778e771fc23f6c1c6843f019e3f7c03f81670e0214940918f6680733f6c01c80759fc20004796802b018601ec0258fd92356265201ccfdb1fc20004796802b06f601d422380ad07563f647f2849100723d9c08c8fe328521e343c8916f0f7649242688f89096237b208cc5391b02431c3458f7f13520ad44d240399fb60cc40008f2d0056030c6c681191fc600e47d680190ad100e624880390f1a1e443c287bb06a2133c1f7875682334c1c871942880eb3f6c7f080011e5a00ac7ef807f01a6059c0b48f8900ea3d9c09185531fc614a408c4123884e0004796802b0186363c29381191fc613bc2bb853b0e1214d40b082350052106c59090d5032a33ac16a8fd6823303bc213819702fe28243d287b708a2134c2c687fe80eb1c0486890c701fa54c48d4406d9cee033c012cfe11fba00047968e77006600ac0368fdf073e14a403786df0dca1eec03a802524d23f6203ad18b1fba11047ed8fe70bc6569a012cfe100da3f7c2948e77073e10a401580011e5a00cc03786e90f5211441f0934109ae47241b28e771fc23f7c1cf80011e5a00ac019806f0dbe1f2c8c5852908523f6c1da8585004a0ddc28d833703321faa036cfe11cee030c21c806d08ce000479680330056030c6c78d9107c20ffc1fd83f907fa3b947ec839900de01d4370816723c606a419283171fa23f5c5bb86b51fcd01b62938fe100023cb473b8033005601b436f86e5234e1f2c3dd93071ece04649358fd88233149c73b909f09ae14440008f2d006600ac06182511fca3f6c8c08d210a363f9c0cc873d1fad0236ab9806e80ff046463981191cee04f4046805700023cb403f80ed1fbe00e4015807507ca3f740d98c60823304f404680572189023609e95ad011a39dc0158c73105101fe0008f2d007200ac7ef813d1fc2062c03f8e7726d21b848b78119091220a4108807507c2075c046c21101864a6c094407f9fbe04f47f0807f031600047968039005602341f0812302321bfc38183bb0ee6064c7f18529099d064e19c80011e5a0b24a6d94ef1f12135c99f819104aa3f5a091c07f027a0ce404683e1091225da046cfdf1fb6109c09e8fe100fe062c06980011e5a00e4061808d0dde1bc48e887a908a214a47f183770aee048c1d48fe50c1a15a41248fd083170e147ed407f9fc204f47ef80011e5a00e401580c31fba0f940c58e7703260dec03f419380023cb401c85e51fbd062e1cf8074827b3f7c7ec8fdb17be350a094ce771f5600ac47d8fd0824f10140618e29000239e4202833900a20db2091c0c300fd03760008f2d02d203c436f83bb02a2030c0c981911fc63f5c21f8b32819b135c84f40ad8672427c1fc91c912ed017e0008f2d01e210cc01587cd09ae427c7ec803fa852542468c403da60649642124001807e00f400093ad024900fe01f8fdf1fb63f848508e77071a00fc7ef90a11cee00f49538ee500aa00ac9b486df0dca469c3dd805f091204a407a80f704623d9a02fcfe10002149c01584ce807f3f6c7f0803d0056030c1c2803f0f4e1b8c02f8fdd015a) (ReplayFast.packedGroup 6 0x2a9c10a8113097e094455285030352144496d8ad084a3295411a94e50f6a44dc3bf8311151d06a652a81a90429092652a8241154e085453482af04922a8c0898251154a140c0d4cd5121a606a453e424984822a9c52a8a6904de08d433582150a1a11dc259812d1bda445c8698248855f295453482af1546044c2888a551e9a44b2157c2350cd60854140c50d1e7109463d594e484830854120819f151d09064a3821504820b7c53e8a5503064ba41108aa2848308d410a926f04821e3c5df85bf0bf62952120c30d046a420c15e8a55053e090408482510502491c53e428194aa085428482350d7e1a441808bbf1fea16fc28893b284a3148425b4241846a08549378a550caa4ba455181130f2a33642df8bbe842b09041288a6914aa095454789c9128e043c9238a7d04f219549cd814504aa2a3c4e4810f248e29f432a8cd9214e0ba40b9821526a628f212ac235226e29a4128ca551392251c087826f04824482124c513154909062e48aa8846b2aa449785c9155d02fe01a80bf238908c625887c0845f152c1ea42198b961b643d087e520a60d2c2a183f0811b1eb4317808c8417287496983e31d4d076e23b910283af172462a41d38d261dbc16741698caa17344154041838e151c2e3827119424dcc47887590ea6010438c87ed23da494410c85ab0b5e351c068816907ce0904218819123b906a60a28c6a834b173459e40eda07603b48fc41a196c61f843fe87df210217242f1934b1d8a4db482b82f70c21065e23c84ff09f2100c23d419399ae386c1c18e04831725fc15a884c82fb0b8419f4161821e28aa0a8c3e107d904f660894708253444c890407fa38211e4184807f0a3d049e5c68a628247141c7a9411b84f23ab208cc5e90a96171496540f18ba62022076c56912e103765278a37038e29ca069d4ff1add03366368950818b53fc7e140c381d63ac2056c1fb005902a62f0850f0bb2076a052c66f29223c6a051d37f0a6102860a282e926a901fe02680f702fa0482037c5c90b9a01bc578806f00fe4492046c46f122101fe03785c10b9225e45318b79098a19748a58815103a1eb43ec807f109a1b6c24a849b170211b41a2919b13ca2e2203fc4c52296205431787ad0cba0b9404e807f170207fc3b891c10bba0d14484913f092501fe26286db08de2232037c0a10b920234054807f00de028c084884d00fb452c40a8767013d01be2e480a900fe029434680a1011a19d42df84c1182e141c037807d21ce123489e84b10c0e0c1c0cf8459024a349a037c0a10b9201740468c170a0e02a403f8675061a0bb42b0806f024a213415f40a9814a07fc05040a58b82172463889b881473d4479892fc814317242e6896529c22c8a04fc50f05ca0274577408d8b961724625900c80ff2624a708bf280df12c4037407d96ba304ca70898e80f32e440e940758a0e4f8a037d1750f82207c3bf8fc480db2a9c25f8aa2807b01b401c803d1d9d01b601c803d04ca40a40e882c71f623a841668312807f141c2848276807b00e42c88a990b22115201cc26503a227eca7f82c71f6100ae7248d2a8053444c1434025804e3102009c5e323f100060128fdd00023cb40158fdb085a004c01c8167007a00a48508fd91fc201d47bf849126a20eac3c68fe50d1245bc4d48d19096203b409c40299fb639dc01480011e5a00cc0128fdd1fb600acab48d70807b00f401c816700fe3b940c3818902ee0dec63991d700f100f601c816700fe3b947ef8013007e035c01e403f804a3f747ed8d7124961ba401c816700fe3b9400980011e5a00ac6b2803d8df239da01ccfdb004a3f740008f2d005600f47ef8039218e39dc639803301ae023201cc03d1fbe3f6c0128fdd0186363c6c88527007200fc77280d307ca558c1bd8b96807f37bc18184150de900e601e8fdf004a3f747ed842d1cee31cc01c403d80260fac29c853d1fc600f40128fdd00023cb40158ded233a36e47c484d9126500f61f5853900021a1c29e8f2d279e4674616867312fe0ba48ba9089127100e60128fdd00023cb4015803301ae00f40378fd90dd21ea422883e107ca479c77240139fb600947ee8335085a3d9c009803f06f200e438387990782169403685650bdd01b67ed80251fba0cd42168f67002600fc1bc80390e0e1e641e085e91fcd017e16b91be80733d9c0008f2d005600e201fc0011e5a00ac3c890e1007304cc679955d051a3e2471f8fd680530e347f0401380023cb47b380251fba3f6c216802b07c200a47ec83e71dca004c73b93150082353c3c8924b21c21ba406284108027000479680ef004a3f74216802b008a37bc48f81671f123f840c7837f1a32004c37f40299ece00a47ef83e11fb6030c01c8ee5007e39dc1d38465096d00fe0128fdd005601f47f040399ece00a47ef80251fba3f6c21680011e5a00ac6c78d91254e05dc7c4818f00723f448508e77006603547f0838d00de004c36f4039a54e0144209832a80530f840128fdd01860f941f18ee51fb201448f392b3123e059c7c480cd031e000479680ef1fb600947ee80290e0e46d48c891c702a208d426c8fe3126e110c7f3823b015900a60c780011e5a00ac208402580723b9401280451fc2000479680c31fb600a405083e107fe10147ef806d1fb100a604f8fe31fc23f6c0008f2d00523e2407880391dca)))) (q (q (ReplayFast.packedGroup 6 0x4c453a8add157209bc1a792d88263008c3359137176a14440988503203225d2098c11302622eec8d94131826229aa094c6c10cd61a0c83891370502327432a8585024f45445624041824e0104011806d0992149c36091d306ca25ec5588449160d0106093802300da13241c3852701ca1b0489b8657110e143c8a99099272204a4084919d11262b1c5618895150201045204127804601b426483870a4e039436091370cae044c093888722a642649c88128824f049c0118113091201b4264913714d609bc4bd92d88263547455941278046044c244806d0992149c335913707c21124240812706ce28b2093c06d07c2149c23089bc81cb039489b86c10cd61a0c0938a570262297452785850b9611340d08a610cca178c309910105ea14442898a511aa2296a0d0ca570696297a098c19f024d0396093819f0cae1b04093915314ba221c53182e30cd61a0c2c28023226e297c0728a61193a01b493784c9173e42643f38a5908ee0832072ca5f14ba298c33586830046195c1408a5901ca12fc22e8b9f213228d2093d30b226e293c360866b0d0616140118131034232745308a5f0a8a17241aa812514b207143ca836b14ae049c52e84bf1cc20c6c27181f3124a050c7f98710824f1b0464e8a610cae141c191889d19d6178c0938a3486d7008c4959039097e11bc52e8a5b0e8237b4864435583421b043358a5f193a298489b83d523560d145ab41a18cd644dc1ea806d0262008c89b8355034229640e284c31e9e39820d0c06d27424ba452b8a5d089213241b581a086ab19ac89b8beb05b504c6937930b0d8219ac4e09137149e3274530835514be0f64333854506360c8c09882db096a1444236864908fe0b6452d911514a103fe3ca8e551e5603fc1e1436ba74246aca62813884bb0d941b5805104b909fe5de827f05050f666f690d9096d0f5e2418b7e87ab0d4409243c3827e050478e40ff827203ee07f853281cb143c0d680fb01ca12040c68e9d05b50d2e64e91d306ca118425d8b6506962a84824434b993a0f841a591d308c20d94824429584de199c3af86d1052a11b409684b481f752ac07d8ebc8723009c00d910d19c50e1e9378b9e850319ac14043798eca49e21bbc0dd1d750dc68f580e10e9e01ea1abcb5715c90d56328914486a7486c5424207840e26dc2c88ae4863306b4070831921810d4623b8ebc866f0d3498f43338d2631d43ae82848657044c22d432595f60ad457f43179cd231746408ef3192d0c0e70c80d901a23942180c2e5067d0bf632a86930ede351a10cc4c909862b020e2c9290222044c4e041a19d523e0409d8f56821b3fc40d0402392a2008c4a485cf021a1c144ab410d92a20bf401182191e8a182c4aa894b1292173c49f86511092211486d8ea7039203340e2845b0a92566c08b810d0d9a4e5c377894f20f2549c05e83f685fb25442c285930cd601b418086830d825064a8a83b48433008c4a4893f12a20b3417e89530cd208642c286830d820c0c18b8944843325440118949059a0bf44a985cf0ca2203c19286ab0d42141427f8c9d1f460864036432592a2008c4a485cf0ca20b343498325019a54ac3058955110a07fc4a28d6912850c964a880231292173c724893e859b0b344ab4311a33a1a845ff43038d820c0a011c023128a24fc4a88311062f2ce449e431180460c0e4a289510ca2172466c82ed128607fc4aa82ff8a8e235a011c2cd12ae24fc4a88651004624f42e886930eba44dca1d894080470b344ab86c10046249c4a8865105c2458c4a682ff12aa170c2a38809060644dc4a04303927e254432889990fe6250c237869113c6252a17fc2cd12ae0b84011892712a2550c4a591371282172417f42cd856a2542011c9510046221c15a8956804724fc4a889550b860b34066802325ca250a166c2cd033e253a166c95112aa151c4c685d912a225542e1850f0ca216144b389570d0a458c1668941129a13c44a143018b0a51a217fce97127d0bf62c385cf0ca211dc8a8903f089a0d14910894e85f31a7c8b342f78d364bc2012c01b00490bce2d2916c85e30b7c2bd40e585a6039216ac0e908c90b3634894328593063ca78400d8bd6003215fc5511aa9076623f81d88437173410d42bb86f6136a124c0572b2509061a7845a846b043c0b6421588fe195c35f84fd1262437ca0441a984e2525c8908825021224a48f6809e820b17342cb406d928e29541248a8f048206a41748655042a08d4445888f00da0bb417882f314fa1a4416f80c704f22efc552937d0b7e05143ed8825105620243bb87bf0f66443c1598aa302260414721917d050e54dc1458519066609d4021910723090ace284866b0cae365c23b92a904a101b61248a8f048206a417482350cd6085432b82ed14fa1a440638279154a01b42868d9708ee128c08f825199a24ab4618406d954e2954551806d0bf909261209137046909065348241049228f2120c241151e29a40d482350d8209444a38a5504de195410a866505ea29f455491d312f62a8c08982b3154a0abc2a381ff15590ace6a8852303ee1fea157c46f0c5645f2128c215046a195c84b82f514f909264a385cd14aa09bc10a91211cfe042473c8aa284830be40d4c947046a295410a824903522a8c2868477094644dc0848a8f2a5e09c453e8b4d155506a61248a550482) (ReplayFast.packedGroup 6 0x38e02381f104f609f432383430059011e00885d700aa014c02692a9008e354c2858f0d08420f242344047802207c402a80471b2e1a845ff829b05320a5c8e14047802207c402a80530bae191c026920500ba08cc023801f01c630dc2de80b5075d038e0f882790022015408f920504ee4aa4023820108c20e52008c0e30022015c8d5401181c6004402891aa802311dc071874f03e209e412a827700220abc2eb805d03f208cc8d582790ce611dc1b0804b04024c7425a829b0daa2162008c1f1055e09e4071825525d209f413d86470bae19cc02e84ff1e4e0c24a9a8de728ca004411982610d8909562eb868d00ba367c04b90cb28ca16cc5b440e3a5d207c413e827b0c8e175c346805d04aa00b42d38281054a31842de81f9055e038c2868d9f0b66318c23194c1065217b466a88270b3601b47e4903481c74ba407181a6855f19cc23b8d310621038e0f8827b04fa175c01682a50c8e31842de82810b4e4ba489b82ae80f74cac071807a855f09dc73485dd201e30fc49792d2854b07c413d847c852b0a9414d832c85030d648d5425d987e40d212ac1f104f60752106c50d034d07c610681f125d211dc49181a6841b07c434691590aaa46ac92e81f1235611dc3398659041a3c041b08838841b3c04106424188c208661c9806c841b44dc0f892e91ff619cc02e84770cb220e43a785d70b42209c5a98ae503e608cc04b8255157a162c57041f396a630fc2308327206907c60f9867303e211dc32c88392552047c0d341f3a26e07c433981ff1ff611dc32c81f323d6168441c8055023e4ca4902839716a6080661d802316da2f9c38b8a1483e73fec23b865910720d84023859d076507c6346927522b107769d681a68393439429241a9a24209c454641a18cde007415f9255171504e66898d150d6104c63378480824f07c40f9801d296504360ef8da281ff3734a8d93ef0945039610082d8808343aca1d4029899247d2010c0e5008244dc01089c304de274c08681272742008c0e285c922410086011810d226e1b043358683024e4e840e28585004200a407f8ac514da2b0c97887590ea61f940988a410ba21b2a098d3a1226e29b41378ac3158a151444a889307c21b04335868322c62afc368829503ba167c1bd8473039244aa07fc0290042008c0869137024e4e840e280ff00ba458c2ec813914e62b3417b951d09862b54098806c827304342ec916300ba008c89b8127274207141a6806d0b9204c473f8a6f08de29c425f871e8263116403a83190f2903fe89b906f01fe04c41bb8a74826341bc73f802281ff008c73f8a7280530084011810d226e1b0409393a1038a3274036802909860d3453982f7159a458c8378e7e8053008c0869137024e4e840e2865514da2b0c97885c921ad00860148023021a44dc360866b0d06049c9d081c50b0a3d2c68e8021193a01b426182191586141c7f8889d1481008689b86c10cd61a0c086812700464e840e280291a3a3d2c2c28021097e03fc837845a81ff01748b185d9035201d42378b3514e100869d080208053008c08691370d8219ac3418127274207142c28657068a0b4c3ca80ff005204c409c81a100432b145368ac325e200843ac41a1804606840d441399bda11fc28f8139221a0f5a0d4cacd14de3fc41378a431d3601742ec84bf00ea2b2a0d0c46f14262cd45398a671fe24a5c51b81ff14ed04c632a89c3139a274c4ea826f0cce15147f889bf22c60abc4e74029a61619ac1a28023021a44dc09393a1038a0c6c19183d9096a00a4324847f139a273c16c8a13138900a61ec84b508da192423f82d900521d6c39587b309322afc8a18a8081ff4c2c360866b0d060b4c011810d226e049c9d081c50b0a195c64e84811fda51544b0864501fe51541a28327064609748378e6b01ba4bc413787592b161f94561938f1481049e33583d4821b19ac89b83d5021a008c09884c900da41c43608c9d0cd61a0c89b8657034206a433586c10d0604340988023099201b464e9071097e19542c2812720e21954ab893b48343008c264806d038a043c0a08477233a46ac4e989cb13aa1a641a283a9074a1134a1b821f1cf615b47514131821a44dc0d0813083531134a718a6a8343008c838844d13963adc5354131821a19548388898821b04340119137034227445388ab515aa043c09841a1804644dc5e881c514da2ac456181318b9e538a086c1a10912049401181130d8219ac3418585226e41c4086813100d9043601181130d823274086824114e5043674b886110c6274c4ea834f02190686360866b0d0616140119137139629ac55b935b0eb21d4c3ad87e50f66068464e8ab920e215149b794a109161b420d0c48900da25ec86641318986122422583491eae3d2c87e81391fdd04a63c5862513ad010607280410252008c0989137033e29c455a85cb1cfd04c689b82812aa104a602080e50d8219ac34185850cae221c0949551294e4e841a28109033e2b548a98ad91c662a12094c887004644dc0cf84191cfe29c2020c0e50d8219ac3418585004644dc32b852700820a04094888722a6106488994f915862b1c540952503522902094d1370d8219ac3418281193a16140119071025212fc558844d158a19548a84129a0e244dc1408023025211345588e7f14d504a63609071226e327401181290226)) (q (ReplayFast.packedGroup 6 0x11c6a9817508f503b60088f4712ce354c88540e3836608ca060c047009a00946a9836106b2048407b840b04ee281a012cd53008e3dec03c804d06c20d64012801108ee196497481d929aa03040908c5b177a038c32d8c0315c9038ea4785ef0a7216741da81271fd609dc83940c1833e01e60268d53002211dc03c92e901c603b408c80bb1d820302071c04d056a038a08cc1fd03b503b6008804d1cd2354c07681ff13b609dc5ca8c29137628bc4508bfc81db02ec64b8ae50232317203cc079056a01e402680e3808e0d141ab4079809a354c008847700f22e5480789bb17a609bc890807b8212043c4918a2e80f301e4071807b1e8e26cc5e48c8904de16348228109021e248c514407b9e8e01ea071cc59176226741478109021e248c50b407b8b96502c26582071d4901e649f8a5d00f219f45b7404d802211dc010866b25061a8479b4047a356011ca538822808f529c9d681a7008e004451891ab0042098c2ce8cc10765011e02e8d970d56354c8d5883504650096008863708ee190c31f83511da1004623b8011008e0094026807b0ce612d402b8673026e4314100407b804a19640088047009a19cc23b8e5c809b365c8d594a70d32014c8ac8c5b08ee30e4975404b901a3172012c04b256e0044025804d004a0b1c2ce94f701d9012e02580e3294e0d6423b90cf00f60474008909b005a07a40d040e3809601ec23b80e32a360612071c04b00f6354c02380110ce6017423b86590d561a6428284ff093e45640f881fb01c6155c00f84af214643a49d740e388ee4bac84d90a3295e0eba03dc047002219cc23b8659233a0a048d58ef50d320d84780839b02b901360258047002219cc23b8659009a01ec8ac80e305020572071c011009a011c03d9159009619cc23b865918b64ab40ed407b808e004433984770d2e18fc34c8ed10942546c0c2811d250e12d43fc8200809b012c6a98047002219cc23b92eb213604dc026863f0d1e3b44a8781ab01c21fe2026c04b08ee4bac09b8d53008e0044339805d0cb2495c914804d03b62eb482193cd2a3650b435581f0809b46ac1b0802c80970094023801108ee196402692e901c601ec025950b26ea129c18486990ce6441413b8461125e30fc1d19060809701ec071804d25d200943398477037a012c5a9892f187e12d423082a12069012e02581bd03d2013423b874f0b4e3c0401641bd8096038c03d92810aca0094023804d1cd24ba433984770cb2153c0de850b0e9e07cc23590f117b107ce2ec867318560c547848bd8837b2d4c1b4805108c224bc61f81f31ff23f3c80991b71e3101ee026847700f61aac251407b809a46ac02692e9041a01740258047004a19cc23b865900f608cc9958051037a1a547808bd8837b31fc358407b809a0174071804b25d2009400886590e36090c3488ec8809700942d0804d008e004433984770cb201ec2d3804b02ba4562025c04d004a209c025407b809a4ba40128047002219cc23b8659104e11840259159037a417c465950b0bde41b413b8c3e8097017423b86970d321d1c253804b00f506f602380110ce619648ac905f008e456402680110ce6017423b8659094e0e4c355807b003e0572026c025008e004433984770cb2013434b85d922b208640de82510b36155c66893ad0481094610c8047009a1a5c8ac85d908ee196492b857128e230d4120d1eb0481086602685d90d2e011c00884770cb2094492b9471186a1184071857d24aa4bbc10c42518022013433980250bb2209c2cd86ab12be03b62f780ec809b01343399378809b017402380110ce611dc32c8137009a015403d820119a24ab401642018d1e06ac19c948283e34ab4548404da94e4eb409b805d024201348fe8232835711ac8b2807681c7168c012c025233a11dca8d80e3008e0044339818503561a5431f868f17fe07c41ad809d290645220f8c4770cb2523c85e41ab808e11dc32c867301c60094a8d919d04a206167808120804b038c02380110ce6017423b86590d561a8434c850d09fe127c5ff868322b233440ae9229193a00945b88d3882bb4ab42ab40258ce615c49cf802522ca046a071c047002219cc02e84771b2e529c99491ab240a1aac350869917fe1a0c8ac80150e6e2a4462d8571273e493408d40c1862e2b92023c01104f209ec02380c100ba11dc2ec809b0e9e014c91840c180ba11dca8d86ab0a1a2dc48d58bed1521011e13e827b04f2190c008867300ba11dc32c80c113c6011c9748505226247ac3588f79030a257c25a8859054e038c8328b8a81c7209c2cd9002808f011c32180c104f200440ae8d9f01c5057613d827d018209e4321805d08ee1aac0d5891b02ba439414a86f3209906ae0d591370c86017406089e304f6076c2308b530b4624bc12e41ab84f609f4016864300ba03044f182790ce60c9c43d81ab0d5607c40ed895e83e3017423b86590242138c25391e7200906ae13c8643002219cc23b86591b3e138cae940c188ee030429d931c818309e400880c101c7138ca0140c18d4211dc25186590d42190c13d8279002219cc23b8db32ba603248338bdb0de5011e13c801103560304a014011808e07c413e801104f6038c63094a70241038e0f8864704fa004402385d708ee16f40fc80e3093e4c740908443119a175c32385bd088609e43468db30de5) (q (ReplayFast.packedGroup 6 0x2b47c88c5705f102b602f83f903fe4eac421405f836202140409301141607fc0fd81f700be481c77f8f15214602b2065c00b019603dc0ff93ab07b903de0ff950e81974d140488081010a282c16b8eff03fe002c040808524ce149478a80ad8d6a3c4a03dcdf303de3ba2005c091001607fc9a2807b02b2282c0fd81f70196213c0ac8a0b07e64f9ca7780ac8197213c32b81b1078e0f2c03d80ad2a7a1b24065866b228e4ccc1c880f525d502b628182e502b2213c58984f524f21924119824726a5002e03d800b0122525c05685d905ca0f3c3b88cd5260102b605680831242239c43f8a62815b021485a400b80f60244041808103e203dc00590fb1dae081c50580830102057422683d11e163b72005c07b03e203dc08c8db3001602b207bc08312022a1456085cb059e194c699400b89de0204042809103f2318c28186570602175c0ab8167000600142d9951528323c3c727800b1e06015c39a8bcf0aca3824783400b814e002c042808106423c42056ccb107a6140c6f3809102ae1a3c04081fd13ce16ec7668ebf2a2a0a0c826829b1dda3be43028efc812f03dc8dc4091813a020c0428091012e02b4477890112262a142e582cf03a61db430e90b0815b020c042808103461e7c87b81c911d1025e048809d0106021404b891303fe068448e409783fe02140cb88ff24562412048c1770a0607640f98091012e027404180ad03e2080410790fb1f35083e0418085089e113447b88dd059e1dac3b787ed107e16b49a58905114616646214201813a0804226820785da2372100c2e50cae020c0428fa10452088c98490151f1e3ea43018f970d023e9a0f9d1fb258107c604188e911b2172c0edc2d1118902b628181ff0bbe2e141a08511015a1214a3081db11d203b447a41db810a076c48288cf0cca0bbc9ac41dba37203b43cf939511a907662818177012e027432b808511de24042e581d903b607fc2ef8341123a13ac2f085ad28c21fb4469883b27b5076e28181d911de0fd40418085150a0b3c3b5876f0fda20fc2d68b3f123a228c1e9854d03fa2ecc4ff851117524f9446941d991de020c0428d5d09f213dc24384850a2202b48ef8a848393237447f85ff059d068e04191ed034623b416788e283471efc041808522c106862d687f50f8e390c03d8ac0832f065c0768916832f020c04291610f8a1e848dc4119823205760418085010243dc3cf91ed01da239c16788f48233020c04288e9120a16b491587f711fe1dbc0ac82cf11b9006600c82e5272e04640ae4179a7d2059208cc08501021a4434783f50232065c67d411987ea48443478691013a017c107807701920f6a00cc01924260fd200cc12707e6046448c801908ae2efc35f86570106020429c88df02f223347708a0b049a4c240ceced70d6a3b8a00ccbbf05be228c28486bf0cae020c0408541033a237c0bc80191d323b8c76a856d1db10466440815d05be068c0d081130232236c2619157042a238a0d0c2df0102072447588b7034223820e4c2df0a120b9c8ce41bd8102086c2e6908a83470204429884b10a2068645c876b03371c6410d4197a7d2453a0aec3f3177d04f68bf83f4824f00844554119a31a22e207fd2150ed503de3d192c681db021404090f722e616b2075c675007903961a98a5c812b01e476185d925d24eb40128477012a41041fc80e5078a42fa072c07901d64aa497480110cb21a34072866f0a9a3fec0fe827e81cb01e401280eb009a3b0c95492e9002201742cd882710821ab40ff82c505f6408204ac0790bb24ba4026801101ca02540768521019603dc2db863907a903de0088025009a01e476192e901ca210402e92a901d61ab43388307012a4eb420780bb17460b149778e8881db4ba40d184b681cb004407280790bb201742828659083a42a406040e58d22413a060d2e9002211dca6a407981820134012801100ba11dc8f58d3d01ca51cc25b92eb096a356431e80791b724ac42cd920f1879039602681dc81834ba403cc1a7009b11dc491807b0022013416180e4809b013403c811d01810396008802500f647ac02683070b1e25cc2cd8c22818300447fd81fd050501e6026802523d601ec0088079058a02ec0118305174634f47b04079809a11dc9a4802523d6030403d80110cb201e40758c110cde0c1c2cd839d033e118203cc011009a11dc9a480c1023a009432c80791c4e2e6409e4079804a01e437e8c3480f3004469e847700ba01e45ac811d005a4d24072840b265a065c04e826101c5039625b847700ba01e45ac811d005a066c9a4802521aa42dc05c8d22809b11dc08e807b00ba01e45ac8025002203b40cd80ad08ee4d241a291eb023a03ac4b0863d0cde34f4072859b096e148421d804c81db01744b0863d241d030600884770d1e18dc3468691182a01dc69e8305061646f4259407b8a1a00445e5407982ea39e2026c39d15522e746228c3f043e2b92025c05d13c600947bc4047858640d2012c011004a3cfc84d8f6f08ee20c48e481c8804b011c1a2804d004a0ad41ab4025804a046403c80251b7e011c0268e69068a354c03d84ff223a03fc96083b904ee012c646407b804a07fc011804d1aa611dc13b8b95145e32045fe807b259900960268d5300223dec01280c12392281c4b38bae81830304012804d1aa603dc0768a0681ef) (ReplayFast.packedGroup 6 0x41e284830082073f2403640ff82c22972062c1d1018903de9c887da81db2e849798a02819719d45b540c7a24218a473140c18bc2319a00bc659036a0a2488d84a48007000c00b40b380062802058c003190d02be0019260815b000ca4340a78006241a04fc0032361026e9548184813318fc777942700ed024e2e88e4881232ffc01082bc811b2acc1a78abe810b31f448c8c788107544452140818226473203fc5cd2a8101d6405927880bf0dec8b8404b8bc228ca022c50f0baa1a341e7807f136211e4083835b0e6a40241cd81bf141d009e084809e8037194c3494019811a3ad43ea90ec801f2dcc4f9808915e9002e18d81a68007000c15a889e8007049c001800f10a6002c08788c48017000c041808102e2049c00788c50e56049c005800f02d222ca007c091001621f2001c00310d2000c093886d0caa002c0de88648017003c00588ab024e020c0428019003623bc48980271582011439387230ec61efc26f84e123c2144431086290cd6004425988d3025a0a4a022ce870031009e4898083010a020472187c90e5a42e452e401b8016225c00d88ab0d7e006432b8083010a009c022805d067e14144c9890c808b020c04088bf0125009e02287c90e5a01742eb88ab000604f4041808100ea009c85c88c6808b020c0428e4300ba009e2eb88ab0d7e195c001813d067e01d428288fc8037002c041808500361fd43e38027008a170448140458016021496489148037002c042801b0b5a009e0418085122e390c26f890f0a22030200dc0850f7e16b45a189208033003c001808510ee006c3e287ed003216b443c40198006003c43b8019003722ac35f800b000621d409e8083010a390c4398505009500663e3876d03fe0062007c00b0006020c042801b10ea45843e4876f0032003c0ff8878801f000c005800f10e9006e04180851d0e1c8c3df91610e5a002c03d8914801f0214915400b9156195c00181270016017c007850103fe0f3c23f8847258245dc8a691c902061444013801b11d62eac32988a311e6178c33185c91989003e02f8127008a23a48dc85cb0f42003a049c65120a1017e041805f1d0e1c8c8f682cf0e5a002c03d81ff11c901ee328885480bf002c0ff800310d600643b38d3a808b22ac00181271262226a005c00b00060214022887901fe0062022c083010a011474387290e461fb48f685ad059e239a022c1270106236447a85c103b500660018127010621ac167886c801722ac001813d05ba002c00c8045123a13f41f993e2808b000c04285ad0fee1cb47438862803301142e080ed003221ba022c879120a3a1c71c91b88033021474387290e5a1fb403d400b824e021400588f50b8216b43f6800f86de2312005c47f001e002c28888ab0a02000c09e82dd0bb24f8c0018085008a1fbc2d6400b91561404001813d05ba17649f1941309e60064007800b008b21e448e8e870e461cb439590810fba1df435b91290a5d003e30c861f11ae000c43c8e870e5a003a00cc003010a006435986dd10f244cc74340198a0213cca0988ab000604f416e85d927c6002c43c891d1d0e1cb43ee801911f200a442e4019804a243c329800f8d261724490400b879622ac2808003027a0b742ec93e3010a17042d693590f7a0ba4677800b292e2092005c09b0bb214041ae946506c633a481140039156049c00c889b001603dc0498003112e003c0418085115e032c461400f85de020c04291610cf64a22001c0ad008a000c08c9451014e02cc05780b10102003c0bb9419192a00147258efb1dee460c0a08c00801f000c02280ad001609ac2dc86570d22055c1f9811928a20b7c040817b02ee506475f8c950d6200143409497001e25bc0a089eb1ca5011608c800b010a0204022800528323afc7278ef11b5e017a022c1770005003e42580cd00be25948464003823202b413c828d014e02c4041808526fa000c7928a0b1f2a0a7414f9243035a3e2c7af8f870d7639c2001c119015a09e4336809305be1a4432b8003031a143c9a291888007055432b80ad04f21a4433693370126002c1358205005a4df40228099213a000c14f80c68007003c00180831cda3e4c5ba8f9682ab0464056815522a9055e286919d0233002c0848118818f195c99b8b21096d025e0898ac0812702b4005826b012603dc04b80c705d221f444088910caa174c66c4119810221f4440821d113d025e056800b04d6024c07b8157012e2b0445e88d30ca62c5c12d9318812f046445688b50caa025a0abc159202e0b7c23c82f116b21ab208cc085010204642e6821b0e921e8c87b836f118d0466040819a81ef002c056826b116623bc07b88ed012623a42e99277118903de477800b116623140418085019705a43e39160815b002c0418889012222c4abf88ac812354fc0408743043501ee2d7861b0d25017e425825b10a5002e005805f012202b4505915d00f619ac25c848302c902b6335805f0016467c32b90fb015a498c73781790d1a50aa056c07b0122020c040819d1dc101ee005805f012245a43358657010a020467d8a0b02ca498c27680270c96149404080850192110c765807b1145017e00580910196017c8b480910016032c172805f0a1e06c4056818d03fe3dd419d80f7241e34f482640f7a8c24d149eb40ad83f60554048800b01960b9432b91530362))))) (q (q (q (ReplayFast.packedGroup 6 0x35e46dd8cf91b4e48ec05e4063807601d40678063192a331a067c5850c6218b412980ce80c703a401d80d100c6161407780df01b603f6466846681df03a40688cc3000e32ac01c8cb306f600ec32b8c9b01de059c05e86ef23a204cca6940ef995600e46598c9b04261a9435482330cb21bdc32b959d04ee056c64f40e981a2330c19a842d00c6001c6558039196601d41bd803b07c2103c64d905d0dde1bac8e8878124a6534c1e08cdb0aca169412985f281a305a401d40cf8cae15e4a7b40afaa9200ea03ac03b0b0a18c43168170807718b43198c91007603a459940638c5a18cc648403b80ea1594003803b06f6018c6558d831aea0e940218d7302ba00e49db8d6a80c702bc01d8cd7074a32fc03a8cc3007232cc1bd856500c632bc1c5956c80c7330c1d28cbf0662018c65d837b0aca18b4319857319b610d41b991d1095e00e465986330876033c9368c9b126e565c0f58830819f10ec35386590d4a06540c88ca3194e03a4852853901fa13bc23395972a3e107a057c03b06f601d42b28039006a02bc6db8e1b1bd6035411c80710dbe4654ab68d990ae638740678e1704961b22057c03500ea00ec077837b0aca00e4318862d01a20e946e48df70afe512406a823904a601c405780e90dbe39048c5857729a638aa068c03500ea00ec077837b0aca00e41d980d11b6a035403886df23164654ab68d950ae6569c70340af833202ba068c331025e01ce01a837b0aca00e403986df231646541b980d1086a36242b98dca80e70dec01c807100e602d40a080671a1d04be198803506f6159406a80710dbe462c1ba40ef86f6159401c8e3b199e371470983a5006a03546ff807106621b7c8c5919506e610d471e85731b4a03460d793468077001c32b806d01de00ec2d18e3a807701b400380390cb204bc6598cbb198608e4031837f197e0d941fc840f07c2331c64d842d00760344109816303322fac669412f80da00e435486570cb21a941cc838d1bf636dc1b2840f046633d410982ba81df32ac6ba838d1afd039e2468b2680eb01d40038f7d1c8237dc0cc8cd71b0600d401c8dc90472035471d8e1b015f0e3421980ae81c700e406a80b5106a123468740cf833210dc05740b9961a417205ac03901aa033c67640758876001c01c807500863df47028cd71b92360c06a80e917d614e4233837b07c201c437091e320ba340c8fd8e2b174a386a021c0b9197e010c65540758cae01d41d2859a80eb001c01c8cd71b92360c06a803517d61b2429c837b063a01c41f0840f0dc2340c8f1905c800f038c003858501ce18c431680ef00ea02d42bf9197025e342205ad549000d01d6073800701de02d42c2837b0c6218b403a8177193d03be2c286310c5a195c32c94f7031651242bf8179087a07ac3fd82c680eb03bc0bd80751a3505ee2c286310c5a05de8cb81718afe5522077c657058604b432b84b112ae04ec07780390cae347c6878e030dbe462c7d681338aca53da077c4b10b0a18c431686350cae465c2bf82b915ca36b421e8d1080eb04ec0114007816a0dec07386a70d521a74352817102ee381401b8075164e001c6a580ef025f0a84a5b40ef8072372406a8e1b0c6218b42bf8dab047e391421e8ec680eb00e46e480d50cb201d4092821102ce4edc37091e30116089468140078072372406a813b1aca1b7c8d38007051a04ca003ce1b02f2001c8058daa800f04ec01c8dc901aa359436f817f1c82469c0778007025e39146a68df682f318c43169449225e15fa0bbc65701ce1674318862d058605dc1508cd50b0505de31992ea82e3333c32c848d06f2327a05ac06d171e02d20b4c657125d039e0738dd101c7015c01c86a90cb21a940e8887b03aa0db420780e281cf070c01c865703a236c465b803701ce378c2d1859d06f615946e993b702bb1b7c8c58fac827308dc0f293b681cf00e46d882110cae1964701923f0dc218248f180e709622b84564834f13d22af440889d9013a33c2073c0391b62182432b923f0cae4b940738967056a07fc54340e7a39e29e205cc037006a35ca05ac193016a21c466140b587020e3c65f406f90b201b2032c34f091d00e6032862d0c6a01bc01c8d61244d00e603780650c6a02e405a86570b4601bc15480650542039c01c80b50ae637946e78137004607a412286570cb2099c130845f21ca1ad41af8de116a644646ef85e118ed02e6193831f235902d60328327007201bc03286a70c621aa434e86570cb21a946f184b101a6098c91f892f159217c44ab8113027204949f386fb016a02e469f8c5e81a7195c0e880d280df037401c86570c660b0c975806f0d4e1aa46f68d3d04460632037c6a70d521a7432b86590d4a04940ae40398cae167432b94f700720c9c6f140398cae53dcaca806f007218b431a8169256e07fc91b82b082d3195c2f783471c8901be15a81692a9219643e0881518de01bc7f941698cae53dc0b493090bc639120b4c6310d4a05a43168633179e12ba0b4c9670bde39142f189670bde391415a81658bc2324a0b0d4ff1a1505760c5813882af55ec03640dd8cae074432c82c31ade53fc06e80cd056a2b0c7908a5e803312fc2898018815b178c331880910661ae49698cc50fd21ff40cc856f0c2208f40564155a7022cfa09ec5470415049e068821304bd046635c85cd1645) (ReplayFast.packedGroup 6 0xd3419b81e71e963b6c541807106c901864338b828007010c54a806100062d446fa80630eed018600189cf00c22fdc17688a11359018632a85c91a822a0a001cacb139e01cc0218a5b152a09bc33282ef29124f1498b8d5b10ce0a4436b811502161de43ba851700c206bc3b190811c464f6c00185e70e1501ce53789cf008601cc52d8655011e2c2c02181ff183a0bfc60c408f94b601cc521865504f207fc56685c9168601ec66c87bd0e5a0ba49a98145046a32a44d74073808601cc5ad807f0ca22e02039c0730b9a19543ed87771d2a01d60218c1880e7010c59c8a9480e3001c09140638d722e02028c10f0226286a021c03b00422b4a01dc2b5159900e64fb9421176d00ce15a8a991ab62a7498b82ef0cc21dd497f85110b0a19d485694f6800f001c31686330969001e00386310066010c028862d0cae00e435283ab0b3a160c0a6803b0d4e1aa40d68421046652dc84882a101a501460288033000e1a9c354869d0cae1a9469f944929ee039a01dc0430066001c01c865707520e9ca2494f70075014632b805100c624bc71d4063971e01460198e3d007237140038051075618147184051806638f401c8dc50c0638ea01dce451b92181471a4033800e487c019848d0076001c01c86a90cae1a946bf94ff035a08ca019c0071a7e1a9401c86a9006608cc01d865702c1010e9378006807755dc00380e10bba1444484898512ce17b4aa54033835a001a018cac1126a2972003c6a50076490c35380070366075402b8421005e07441088033006200e432b907100860c0c0288ccb193632fc3068da319ae077c66140518d4a1a9c21085650cb219340288da11bfa08dc4bd837b00e204e43738751283e097a028c56500a236542d48dfa80a3159436986df0dc2462c8f182ab1b4633d2021c0391b8232cc6768db5039e1b4a01dc039007635ac6598035000e370401985651c1236da01dc657006200cc2b2800700721aa4352804300a2332c657860d2ada335c39f85a30076492c1bd82331986534c15595a080a300cc32b80310086159400380390d521a94aba80511b4218346d585a300760dec1198d991b4e1b7c8c586c705563674ab08d9480a300cc32b8043006a1594ab691950dbe4edc7b180728087159401880071956359c0288d7c807700cc2b286570b460dec01d85850062001c01c906f008632cc6b58d892aea078c6d394ff0cc21b7c8619195269d010e2c285650c0a010c6558d6700a316a46ba404381b2195ca7f9047130a08e42148199014e32bc01a80b0807700c40038039199636846e08d7d2aea0efcab640338062001c01c86570b3a53dc66b8dc91c6a36acaba82370c0a39140ab837b1c1a38ac0198d83017e369c14686e72b2a1d44186825f04220372019c1d124860844681933524762c72018d2b7006600c40038051006201cc01d8033000e018c0214073800e195c1bd85a32af5018e0e8856500c615cc71a8e1b1b16360a031c657007a0c340e8856500c618146c280351c123872031ce371c1e35f411d8035276e1b7c373918b0ea2534c0938e212ac233f2021c6570076074401980310aca001c03985730b46010c1bd80631c1d01ceabd83b100d9010e02185650c6218b432b85790b460dec3028e1d00ea381a01dc0330062001c01d805199ae15cc66d8605199500ee0198031000e00ec7078e1b0ae6181470e403b806600c42b2800700721aa435280510ae638d4abd806d07621b3c1198d832ac200d49db803b1c5501460198565000e18c431686570af2168c1bd805100c601cc703803700eb0aac92586e9276d01ce302803280c700e4aba86571c6e37f411d80b31bb60b0c14e82a11be206546a2405180721aa435286cf046655840288d7d1c4200d47b593b680a318146c28e2d006a4edc01dcc830d8d00ce01c80070aca00c46598dc91b6e15cc6e58dc1007633b40198d6b000e00e46e08cb31b6e0e2403683af1b8a55846dd833500e500ee01c8dc91b82035c0198d6b006a0e2435486570d4a021c119803d29fe2d4c1f0803b042e4ce201dc08f19ca1bba019c0390cae1b3c8cc81d11b6a33b4108810c806300e40188cb3000e37041d0806d0b0a15946db83b1074200e43678d6b249e109caa340318b0a159400380310c1a383c1c7806d07621b3c01c95750d52195c3528d7d006a3844710956119fa08cc10990ff29fd00c6003860d1995001e0688007007616141d94007807601d40678031192a38940188ccf007237140038d7f006a384c01d927d0aca02ba018c06300a200c401980e3016900ce003803b0cb200c437b805100c600cc01a80b92b3219645eb40338cb235d405c803317ae342a05cc657026649f205ac007007600e432b8db71ad600d40998e108063014403180070076034403a80cf06f600e41f08453081e02d40188db7084635aa018c0b5017235d4673803107bd02e601a93b70dbe1b843c091e320ba33d493e842d066a15942b383c10bf23412028c06301a20dec003803900a20f841fc840f1af236ec05c8cf880a3018c003803b01a201d4067837b0b0a00e432c80e901be036cab080511c1635e46dd836d006a4edc19786df23160404716843d01f903a603180070076034403a80cf06f603a400382770d4a00e435482330cae03bca7f8ce681df09dc32b908e81d302d401c8167192a)) (q (ReplayFast.packedGroup 6 0x2461989d280533a7c0014009806600a41188815056a193c52f8ad513a6014407e8a87001210643ed40fd846220543aa82b525c2486c4688ac280a30ad40148231103e2a640288d69150d01460148675007a08c440a82b50c9e3e7c0ff8ade806700a41188817056a19d43278a5f020a00f401991bb156d00ce11888132102206c36c88150ece1d5425882b5004e2a1c32e81ff15be106490e94dd05e60144a5c402981fa00cc15a8675020e04040148b53013a354c09282c301c63452083c033020b0ad40cf8ad481fb0ad40148a5f14e642446a980fc82030ad456a40fd95863c840114033856a00cc53940fb9aa62b0a078c4fb000503be279800281db2fd49628b7c81d71dfc00d40e98caa209204ec5d90a0e0272073c9310005038e0e2959a81c30e541d7806c804f009c90d4007800e041a06fc0070511037600380fa81b7001c0be40d9800e20e206bc0071ee1034e003933681a3001c67540cf800e14ca065c00711490306003824e817f001c32040bb800e0ab205cc0071ea502d60038ccc8167001ca7940b1800e4262057c00721f1029e00392288143001c5ec409d800e439a048c0070d61023e003864a811b538c53c401f80b22b0a00ec01d003e155a042c0070ce634c432540759b7e025201fc501000500a6014803f00662e9a022c00728c61ce201fc03f005203aa01fc0290cea00fc0368033008a2e847a18cf7012a2f22022c1ff017500fe014806d098200fc5a3802900da130401f8b5d00da13049f5403f807e513c5dc93eb152500fe8a5881f1302301c4c7402980da00ec01f8029056a130432e804512ca51ea022c2b50982452c40a946d01020462014c06d005213340114029805200fc01d914b102a14dc3aa82b50c9e1f6c00385050d8616fc57e8ccd0d1a4ffc5a08f76805301b415a803f0052000c9fb8045020a2cc2022d14b103a1f648e54029856a00ec036899b27ee452c40e87d9008a3d444c080291791011615a899b27ee452c40a8767102e204c27f803f02120c24022827705c6540c0a28159056a19d4327808500ea11d40788bb080eb03c45f440458212266c15a93f72296205401f803b008a217c0dc8f7712ce3aca022c03b007e0ad44cd93f70eaa01d402288ba80eb01d4409914a80eb01d423a8f76810b0c949068b0280eb03b401140438192105a01fc03f056a19d49fb892f0b46032a01fc19f007e259c01d804300ea0a3c087802280eb00fc4c8404392ce0ad44fc87c1102a09dc3b386c300e20b2c501403f800e1b0c170803f067d00ee15a8a5e800700ec0108a9514b62b340018e9525ee1dda001c02300ea010c001804d159a021456081130b921ae419589f10eee0d3c0e18e67189d02160218003009a008c55f85c915d1020e264806c8087001c01d866b00ea2ca4011800300862ba458f850d233a11dca53810900aa04749e2924715f22c041358279107101d65218023159a01d4003806d00060b9401d86bf0a1252740268585157e130c1c386b10b7e157203ac075159a00ec33680031232020ca348585009a2afc5598069159d020e00386bf020e02742ec92b508b20f1203ac03b061a4a12030c2ed05f900ee01d8ad280a3095c17484470a222a2a021c5c90b9a2caa001c003004500e61a6806c800700ec021806118320234021806116b6043c03a8b0b007201b400180511232306c0e38eba80c301840428083011e2d12041c0850b9201d40018051008619b4a348edb0106161418987770fc21d542af828514b5021601c807500a201b40018527010a5272030c08d007201b40018051123252241778060810b1614042918f1655023e046810f00ea2be42e881c713e1023603a805113be00e40368003123228940218a0d13da178c42d8a2280eb01444e78043000600e4036891900ea2d6c5c186630bc6219c4be82e905de2d445a2866d256e046a03ac043000600e403686bf0a4e02340428075183205542e58bf700e2314203ac08d021e195403a9489248e2f040318bf6811b17240038003011e043c35f8abf08b64b1404681231505023e0018505021e023c0489247150502460218a94811f001c32a803900da000c48c86bf00860b74038833f011e306c6048c1d0b0e178c09e408f8006043c32a803900da2464a448b4300c61ef45e194b11789014602191a5144e307c5c3810f2912491c5e38bfb190201442e4806399b202849cd4051990201445c38a27007201b45978d53115231a2028cb870086307c513810f248e2feca448bc7234a314c59685cb0efe33649cd8e9505d219e459740398006010c0318039012a018c0478c8100a2010c60f8a5b021e2304597408f80a2296c087865d099a0ad403a93a921de490488f820925764aac40a881d04e609d40a887250e2a050c6868195011e05aa01cc05100c6010c386803916b62e1c32e84cd223e205440e944527d61c9438a816d0286063c079808f856e054a01cc06300722b4a039c5c1018d00e6028865d099a452c95d8815103600e42ca855b1c9a2fc458f81ff18ce0304a424039899a01441048039096219dc632405180c627b451384cd00e601449e58a1a80e7000c0318a270cba133488f88150eaa27b497492a90212061497889f680c7273c00180630d7e01cc04d809080e7000c9748063824a296c08780030d7e0dec55f8acd0986) (q (ReplayFast.packedGroup 6 0x39a40cd8043008a09e416c942d05d20784076404582b60b340878089222250c2021c17b02923b4c972800e8067010c8ce80331b2e061408e8055004204240088477008a161405f949d1bf206dc39a809b04ca40a42f780b51f76030c52f40458086297c021919d0066365c0c2811d00aa0084084801108ee01f404d804504ca40a406181d11f7101168ce80331b2e061423b801100aa047403e809b00860084084804503a20b4c061879c808b01f4060867308ee0044022919d0066365c0c28055023a026c050804300420424132902901863ec43408085012237e405d40c3a0523a849578a86818311dc008919d0066365c0c28055023a01f404d80a10086195401081090d462ffc0428df90b3e354c58c902913e22c24750407da33a00cc6cb818500fa18fc32382b28177167c6a985da80fb004401981d11b2e420cad68673008646740c28021021211dc03e80a115be02143ce8ea10176491c51c40bb950e448c1768ea120521d12021c4770066365c8ce80430a8602fc339807d0a8e061405d80a114c502fe33985850d121a0c34a80848177010c313919d02120a1c3ac87e50ce611dc021854300fa151c0198d97068a467400880a12722412c2b14043808611dc008919d006600846cb834500aa061408e809b0142172432880f718ea1ddc75083131bea41aa050c11d00aa19cc0088477044e1cd41e68e5906b2030434f91d28137518439a826a813319449f94043a33a00cc6cb8055004219cc00884770d7e51a4841809b023a010c4af88351bae09940c18521096a3c8c73280d90121010e00880330d7e467404d811d1b2e19cc02a84771aa647a41ad80c3181602840f4915f013100ce0218032814f04e47f88a5c8087010c05394a6815f065449785a31f85029e021919d023a00440be811f03360d140538359044e03442a3819c814f029c8ce8173008600440be811d033e049c6d982cd023e0424339847728e2348ca39895f05aa47ac19e80bf03be06ac05780bb03ca09b415384432242052c0418a5c814f4674021811d033e049c16684771aa6030c0a981c901062e7c05388270b362fac0f89068824f11dc98e4043802246740b98185275a066c23b8043180a0402021c1090216057409392cd258a05c40bd8043040e076c09581c482e700348ce81851b2d057e1a291aa81b7046408b8122801b036c0b980ad02be0034062d4f70b3a019616180c4801b05cc056806504d6080c00687fa80cb05cc056815f058602b40bc80ad02e6057c79f80ad02e6066c0ca8065059905e6a7b859d0189055e0ab82ef0f8505ce056819f00790546056810681b700f4056c1ff0352066a04ec6c3015a141c2ce94f702a2027406d81790bde391a0a8c1970336084c08081911d7502b60cd817f29ee05cc0a882110ca2065c18680ac82e7084c0cd81970a8a05fca7b819b020e25740804089a28602240b9420783b6081a044c127011204ba109c8d1033e00840c540d981b2176a107cef91ffe084c7df41938ca20cca0b1c10b0326058a105c58529ee51a43368a750b0e29ca104c20921423a4c81b81fb2059082681a92811d26079c81b4207839603ba036c37d00d908161c2806c84030e0c03641fd871201b20fdc38d00d907de1cc806c83e7130c03641f1889e01b20f5c37f00d9079e1cf806c83cb135c292400389ea000a0f1c4f70005077e27c800283b70f3c00141d98a3a000a0acc1590005074e2818002839f13fc00141cb88fe000a0c2c0550309010e2ea8042813318dc04c41c99aa60dc20e2d2c10a4906fe2e49140837b194458a40c38a16030a0dcc1ff1dcd06d62a58663045e0ef423787f113de4ef494e41ad94ba00a40d681b18b92066a014c511005106b652e8d5300da113c7348cbd09920b320d4cf2f01a101d633784770baa153403a80c08347164c036406180c20462047d32b143d007600e808e8083010409941a1839600020cec19518e9058e08594e3064903b666c816280cb054c08680fb0b9e0192004c00901d9066e0048ae0811b002404640c58012031207fc00901fd003e004800e809700240254199801206a20cbc00915c9065600494fe832700244b44191801251fa0c6c009187d05fe004900e82fb002459d417b80121ec20bcc009068d05de004896282e30024a4a416b80122f8a0b4c009189905960048b7282c700246074161801228620aec00913c1056e0048b5482af00245a5415580122df20a9c00915b5054600488a68273002459b413380122f32097c00917dd049e0048b04824700245fa411b8012284208cc009140904560048a8c821b002455e410b80122bd2083c0091499041600489f28203002453240fd80122a7a07dc0091591009e4048825221e47b40134065897e0192068c00915cd02d62f1816480fb1a4413c808e80a3141c06840298a2600a201dc507016900ce008803c801300ec13b8051006600248a5881d0fb201f400194ed0a5901f6028914b103a1f6415a803b156e0024289885680a3002415a84cb12a100ee028914b102e00ec8bc405180120ad426384bd01f601b201dc033083207fc837403380120ad401d8a8700662b0c25e9423279651b44e9810900a201f48374051856a00cc7998008806700ec15a8a870066014440a87552436042473c405180120ad46e18950806700ec15a8a8704e2) (ReplayFast.packedGroup 6 0x14e011800900a6003c8419033010707cc0418ac080a7008400480871d1e014c1468dd9011a003c8418689026e4d1489c8ebf206616142cc89371ffe050477c8f412a0e49e40f781a11f7d02360438e8f1ee604fc81940898042069a043c061010b0084a0c405380d6018404280531df1021601081a7031206040c388830ae9014e0298f731a7a3d040a0903280a700840d381671d7e44e40358ddd025a15d40ba8f97001e541c0f68001010a014c004800f2a0e19ac46480b2810b063c079813b1ffe021c7df820f017a32d437786eb236a1ccc1dd8135210e07d40a7407f95d2008a03bc077158501f6004802101cd01e602e805080ef008454986511686172403f87bd19b229044ee81ff00eb32a4563406d80422a4c0ff89dc80cb17248a84061a106002201fc03f0171015672b81fd1e79013601c81be80430084004404b801e541a023c1a314bd010e0f89238807b025c52e403b80120084610803b150a4b1417681d70b62416201dcc210ca600ec82c9541166100ee329803d101e44843f6862715ee00ea01ec5c1007707fc645402795b237d40ff8a84804b1f543108f84802b05d40d340119d22409c100902a8013003c0048100801b203c40487e50f5e04a2004c03d0022009c06d800d0011004601281ff004e19540d8880f0fda034400a803a801b0044006821303620232008c00d002200f402181148023003410981b1002100f601381b103164b12013c02700ca03ea013c00d004e067c056800983624b145428009018e12fc1664027804a06c407d8055022900460128198801b00440138101001a05dc0d892c50099009e080800d002205dc0d892c5004d004600681010caa06c4008803d015a1a4c3ae80468023070c01e8101001a06c40568061020219540d8869301f600442eb8117006701743b44011802203f2013c0ad02d500460d8800d004e03ec01981010ca60344349876f1f3e20dc00885e1022e139a008c0d10232012c0b082ed212a1e4c36e86bd028a00fc1dc8010804f03ec01380330229015e24c82870c4e0fa2013c1b1001a194c404801b23fe443c3b787ed004e046c97087c2804f03447cf88370bc20bb490e928d0cbe1af431183b90a22424c0a280f0801b009c00681510362040402b8123059a0cac1a7819a80af0404013805705da16d2013c057001a0544013816902ca04bc923806582260b3202bc00d02a206c4549816b0f860156a4f82cc801b03f400680550362096c3cb82ed02290156006815b02aa2f943bf81b10035009e01e8e7d00aa06c4013810080ab003408a404d804a05aa023cca101b60a2a022cb9f0c7e166433487d1040a201c2178077234248242c14043a26e02b2020c1df29de000a01dc18b224100ce0568025801a0092015c34508b500960838025020217344f881c703350096007818a802b189c57b40118a22078a007c011004a24bc008800f05860044015803b004a0b340268015033600cc1a280412742054c3058bed010603447fd8972808300540198057002200ac012800f08c206341b490350262166a019c01100760094166802b009a005423b9329235632b4019402b8076013400a882325d100560158025002200ec026805d002a4ba436180471a7e43d200ac0110076013408080150336009400782cd0b9207c407f94e3026500ee0088025001e168c032402b802200ac0268095034d00ae0078011058a00ac0cd8015004a00ec30580d10d1a010c02093ad25520824090859b054603e40674043802200540cd8025001e010a01dc011005600540cd8025001e00ec021d2e9008307c4020403b8056003c00882c50076009423b82091062166a01dc011002a066c01293ad1efe04240f880a680570d1400a802500220774006800f058a01b417d83052035005600a8043004a00448c380950079005603c8045008600542ec840d275a00ac9ba401580f2010c0128015275a2f52015c10900220094007817d0336015403e802a802b010c02283f9081e004403c8025001e0214974809d007600541618075251e02ba042c02500862f5403cc04500860044012804d001a01e40428089033e0fe49e380c9087a0702044c0850a1600949d69375299e060480f408588ee103499440798022013401e4045808600942308011001e021403c80450f86055c83d810a808b00449d6834525d2042402280990335021602180250022003c2308c350262027203ec17d011a06b202ac2cd0ca220ac0b187d9038e29740418530808329740208138808f00943874045802205fa021c043002200942d140438022003c023403388c206347b99033027e47ac74740258066003c23b8831002200946a9817b032e066ca7b85450022066c3288195280900ce8ce81cf0d3211dc8d580251aa6004400780c5014a19bc78d909b01be0374200854d058606540688fbd077a043200bc1e71ce90046008866b001e0d42008c021001e0af4188400f8066141400780210419003e01980110d3219cc23b80170066142c008817b0a1a39a40cd8043028a20ac022872b059a05bc0b6810f001d010e019850b002214342548042808b14340088044808700cc285801102f614340cd8043008b0414022815c808700440ca8042808b071c02240438066142c008817b0a1a066c0e786af0086042c022c9f1032604240af404382f6)))) (q (q (ReplayFast.packedGroup 6 0x17c04a8211009e00740f985cd2941007605f802d018a3aec03340118faa4d92000c001296e000400880b3256d0046008859f01b90046008800101ba01842b9801d01da014a00ec03313fa081481786051ff900460688001016a1a7c06e92b7006a0044064814d011d0046000801101be016c03740118022003c05a869f1a6e0d947808061143e09a4acf840f00610006043800101660184007801d20e2172420c8ad5158603ec56e401d800202cc030800f003a2b5c562807f14c10076007949701ba161400e800f00c22b54561807f14bd00768a8903f088e0d14070400180020074008c0a70021007607c80b50d3e4cac000801d028e287a00ec1d1001e018405a869f01ba1a84160932b0e4216142cf85650039000694080dd0b0a018400780f91a6e525c02280b50d3e032c029840f143e261c000808320023f047cc8efb01e6292c8db80290085020e00780610106008a022c0c3008a40aa07dc02926da20f43ec895b004503e603080e681a3018407b40b3806a02ca065c10308c2014a061c20503fa3a4205ec08d096a12dc0f281ca814f029c74681f72049029e0f581fb1d15019669e80d080ab000c03b8113001500c6029805503e200c2022c1e7040a3a3200ed49712f6040c78290071fd246dc7e34005a48e2a1a001c003000a338400e8022806f2adc0e38a3e803b01dc00e81f320910076092807712f607cc01c910900660274808400380a6011400180ad0769000e0228807001e001405380bf006e161409285090a82060c28880b90b7e5414016800f000a000c022801d014e02fc03b94970132161405e85c9001a019455c9247024a032c54440bd81321614a4b8add0bc63abc06185ef1d02027402e805120e24542053c00f00ee00740229497006e02f47548585014e2b540328ad6808b34fc002402181e203347da40098042011400440f7804244e207ac0211e7503ce01094fa81e300848b540ed8042461a073c0211d7d037e01091a281bb1a2400440db804217da06cc0212175035e01089a081ab00847ce40d18042220a067c9f5001103260108820818b008475040c3804238ba060d469001102fe48c8008817b327400440bb8042532205cd3e3001102de95a8008816b4af400440b397f20022057c683001102b6340800881571afc00440a58cfe002204dc66d001102363358008811719a4004406b8042309a033c0211531017e0108a92809f00844e3404b80422d7a024c02116b900d62cc800880670084132402f80422a5a016c021153500ae0108a3a803b0124004802b000a014c2cc802f011a00741508033005a008a019c245009607ba016d011027e3db200ec0090042014c04685990cfe02dc7ea8ff704ca00cc011813f001e3da49f39507216603d414d802d03f20072019c06b1e2e0382017c0090b321614015802f006a16043fe86170c2a1724019403594c2297c2e495331abd00be0108053006a06bc017872f0e624654370893b01563402017c021035e00d42c2802b005e07341088265034900be2c2802b0b9219448f2402b8056013c017828d0119013e0078005004601ac1bc8fcd027e3d9407a8bd701c100de4018008805f035401a805f238900ae0078009000a00dc1a2802b04ae02dc02980490cfe166401781bb01ae002c03b8023024a09a4837832a805f03547d78035005d012603583b4806f01ac1db8009005603540028599256e3fa47d78037005f24ec37091e3024a059c05e80671dd500ae1bc8005814a003c05682110056070c04d8f35015e012472f80d503aa4974017804f1e92001449d800b00ee1b848f1881101160fbc4f44049815e012401540af836600aa04dc021001200ac056822b045a34a475f8bbf013500ce2f18adc80570024010800f001602b4052802b0b3200cc54c8add0bc63d6c2f781ff150e2d8490d403380120084052802b001e01dc05685990b0a34940198065153500ce01085c9001a019455c8f9d0bb22754019807a815b008400480a5005616647ab8585001e34941328f35205207447948ea10b923cec12d800d149228d44ac8a3f2916456c95a402b805602b4004949d15a902b6015800f1586029c7ab402b801e02942e4800b00ee00ac1d640a7897e008a052c00f1eae01dc050c1f3004502760109028813700846c9404780420af200ac68d0161002e52c893f0016011c25f903d0042294c023808d127e12fc005852705da14c43ea862f0112294413c937d028a4b0c0ac400b8016008466e80528017008402385270136002c00a81592275005601080470a4e000c49f93450029026e04d800b808e149c00580528137008400180470a4e24fc012801503a6530416f913a802b149c28981e5002900960109344802b00847ac8f83027650647554003927e2964023809b05d22c3c0928109224e074c00a81cb0006144429580251971026e023893f161e0424023809b224e296204dc93f011a0054092828d02ce0424023903d1f4a14c43eb8713028603cc164871d236a4cba00ac0470a4e005204bc0211eaa294a00ac0210029011e010800914ba24fc04a809b14b207cc0238a5f012e00e44e0849714c64e5c1328a3504b6404204dc009011a0a3435f8c9d0416525c52f806514c10266a4e8008812f059c08881251ead02560108a528123002435f850709ba1502046c021057a) (ReplayFast.packedGroup 5 0x26452e84bf0022002c174827900b64df2008c0990111002e04c8089001e026452e80190022007489a8cb90016074c0e5851101de03dc64a401d8132297422381f1010a0ed200cc00f0006026400e8a588023198c0048a6080070264012800303fe003c0088a5d004a010c13c808d0012000c5318ee70b82525c52c809514c2018c25f866313821f4c00c4025802202340608025001e2c3c52e4025802202340608a5d0052000c0128031001e2962018c65314a20bac6a04025801e3d74092800901ce009406d80611e1625ba014c0110129000e0078011292e00a42e4800300be5504576402980922bc42e6825b001e0124a4b94988007003c00880030b9200cc2c3802914ba12fc0218045006200f41894029818202fc04d804b169200a422c8090806702640078011292e172452e84bf1012398c03d86b90fc61894310877f0faa20dc2af8515018a12fc731847110121c4c189930d014633640a182590a2e0bbc04f4029801e00a412d8aed15d62bcc32987608053003c1778819061e03ac5bd40038132003c0088a5d03e203b400140118132004200cc1d3003207fc014402f83a609e4014c691039605640ef80d300810066007801902b2018405d4011801e004402f802f097e031c04092db0faa20dc03985c927f601ac01480d6805f00440174027801e01da008c00f013200445608033004e172401d8088804f084432a80e90fb644843de87770c4e2bdc0134033a70641644f84027804e2912008c00f008600cc01e801100ed00f63bc877d0e261f640a191cb0a5a04b40e58511235d00ce00784bf00ed0046574808100210086033897d150d007625f803c800302b40004017814a0002004c00f001201fc027803524de0d940704009809e00d493780090042005c007801d00ca00840198507002e176406c80b88067008404440178002013c01a800f00fe49bc05685850112007403881d1002e01dc52381f300990086000800f009e00d404180ad016209241a2850f00fe49bc00b805520de00cc01080f500a607cc067945303b10086a4b802129320312010cfb3040a3eda00bc03301e2033401080171f6d020e027807f006a49bc070407f8002013c01a8beb01160b6c9e784b7054233549ea4009800200d45cf80090f9e07ac3e8406580ca00aa037c05f01ea5262032c023146a28e41108a4080c30de406a404f811602bc055804f004a02f405580890d461a84032405b828a20b40ac405383e203ca027c001011602bc055802501ee02f41508dc6808f4b145424045812a017c0628cfe8087011c000403184b628d200ec01d00ee00b62e68ff32a7d0076011808901c6)) (q (ReplayFast.packedGroup 4 0x275200ec003000200d400980110046044c574801d00e2139c56c401d8022008c5748113008e006e05b8511198900560078add15862ba43318ad500e20082006c00f292e161400a8023003a00342738aba801b00348ff801b101244849698adf0fda1d743d7862900ad009656e800d157100560078014803b003c089801595622b0c09e8ac6800b003c0018011006a008ca4b800502262b14036874a800b003c00a81ff0006004401194970b0a003c03b8005293e003453f4015801e001c0e181ff0006004401194970002035403b80e3002a527c4e24015a9421a4c25f875d00ba01440724005800a019a008c00f0046172420c8067158607fc089800480170254004874d0bc62982003c00f000e000c2c2800b148229640498ac28017001c011800b012a00ac08985cd13e1002e0038023005a28d4089906f13e1001e00780030b0a001c52c8a5f037a437453080350071001e0038023000600042c2800b083241c400a80888017003c7248cff1585001e00180010016001c20c8009002233fc0114011801e2b0c0de8ac48017003c001800101c627c420c807920e1000e01180030016044c32a8011001e017c56185c9168633643de806d00e9004600780030016044c32a806f0b9a1724591400b8086003c52c800b0022006658880948023) (q (ReplayFast.packedGroup 3 0x297452f800f000600040028007146a0254a4b85850b92002c6a0800914a229840dc86630c761f4c01f8a568017003c58d4007800a000c2c2800a800b003c0018007000a0044009802320de00540068ac2802b003c02c80390655004e0078023292e161401a906f0026071c02c8a4915d2198c2f1801b14f5004e0628a47231e2b72008c00f000a008ca4b80070006004401a801f000e00dc58c80030b0a044c01285e300d202744004011801e01dc011811303e641c40634005801e001400880770046003608981f3018d00160078023292e000c0008585006a00440028013001a0054013801d0c46198cac58ae30152) (ReplayFast.packedGroup 2 0x3c0018005000e28d452c85850012297c0008035007206fc007800514b2297c0018007146a002400080350141000600785c900022964a4b801714c2178c0058097003207fc0388a6314ae06d4017807c8017003c2f186630b92525c4194009800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34005 : (runProg 6 (evenMask 217) (s34005,get4 s34005 0) p34005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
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
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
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
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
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
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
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
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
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
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h63 h64 h76 h79 h80 h84 h85 h90 h99 h107 h108 h114 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u21 := (R u85 Z1023 85)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34005 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3829,(R (R Z7693 u28 28) u108 108),(R u1 Z3 1)⟩,⟨(R u85 Z1060 85),Z4971,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1955,Z5590,Z1955,Z1955⟩,⟨(R u56 Z2884 56),(R Z6616 u108 108),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1280 121),(R (R Z5105 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5826 u114 114),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3115,Z6834,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z428 65),Z4527,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1590,Z5227,Z1590,Z1590⟩,⟨(R u126 Z2382 126),Z6092,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3413,(R Z7005 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4807 u76 76) u114 114),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1821,(R (R Z5391 u90 90) u114 114),Z1821,Z1821⟩,⟨(R Z2664 u99 99),Z6392,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3620,(R Z7283 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3866,(R Z7739 u28 28),(R u65 Z25 65)⟩,⟨(R u85 Z1104 85),Z5019,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1976,(R Z5632 u114 114),Z1976,Z1976⟩,⟨(R u57 Z2940 57),Z6654,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4170 u20 20) u84 84),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1375,(R (R Z5127 u20 20) u84 84),Z1375,Z1375⟩,⟨(R Z2183 u108 108),Z5960,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3202 126),Z6861,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4679 u114 114),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u80 Z1642 80),Z5270,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u107 Z2432 107),(R Z6144 u99 99),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3449,(R Z7049 u108 108),Z3449,Z3449⟩⟩,⟨⟨(R u80 Z804 80),(R Z4860 u76 76),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1837,(R Z5425 u114 114),Z1837,Z1837⟩,⟨(R (R Z2716 u84 84) u114 114),Z6430,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3675,Z7383,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3903 u20 20) u84 84),(R Z7798 u99 99),(R u1 Z44 1)⟩,⟨(R u7 Z1149 7),(R (R Z5063 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),(R Z5696 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2959 121),Z6702,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4254 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5150 u20 20) u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2256,Z6000,Z2256,Z2256⟩,⟨(R u126 Z3303 126),Z6893,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z561,(R (R (R Z4753 u20 20) u76 76) u84 84),Z561,Z561⟩,⟨(R u65 Z1704 65),(R Z5315 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2501 u108 108),(R Z6208 u99 99),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3527,(R Z7132 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1894,(R Z5482 u114 114),Z1894,Z1894⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6514,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3735,(R (R Z7527 u28 28) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4049 u20 20) u84 84),Z7835,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1210,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1210,Z1210⟩,⟨(R Z2077 u120 120),Z5748,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3022 57),(R Z6744 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4383,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u126 Z1541 126),(R (R (R Z5181 u20 20) u84 84) u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6032,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3352,Z6929,Z3352,Z3352⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z4776 u76 76),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1753,(R Z5348 u90 90),Z1753,Z1753⟩,⟨Z2585,Z6276,Z2585,Z2585⟩,⟨Z3574,(R Z7184 u108 108),Z3574,Z3574⟩⟩,⟨⟨(R Z940 u20 20),Z4935,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1924,(R Z5515 u114 114),Z1924,Z1924⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6558 u28 28),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3776,(R (R Z7593 u28 28) u108 108),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3833,(R Z7713 u99 99),(R u1 Z7 1)⟩,⟨(R u85 (R Z1072 u69 69) 85),Z4980,(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨Z1960,Z5600,Z1960,Z1960⟩,⟨(R u56 Z2891 56),Z6628,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨Z267,(R (R Z4139 u20 20) u84 84),Z267,Z267⟩,⟨(R Z1312 u28 28),(R (R Z5110 u20 20) u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2136,(R Z5838 u114 114),Z2136,Z2136⟩,⟨(R Z3121 u108 108),(R Z6839 u28 28),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z440,Z4562,Z440,Z440⟩,⟨(R (R Z1604 u79 79) u127 127),Z5237,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u126 Z2390 126),Z6102,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3425,(R Z7017 u99 99),Z3425,Z3425⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4820 u76 76) u114 114),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1825,(R (R Z5397 u90 90) u114 114),Z1825,Z1825⟩,⟨Z2668,Z6406,Z2668,Z2668⟩,⟨Z3641,(R Z7322 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R (R Z7749 u28 28) u99 99),(R u65 Z32 65)⟩,⟨(R u85 Z1112 85),(R Z5036 u114 114),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u7 Z1986 7),(R Z5641 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),Z6664,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4182 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1384,(R (R (R Z5132 u20 20) u84 84) u114 114),Z1384,Z1384⟩,⟨(R Z2188 u108 108),Z5968,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3206 126),(R Z6874 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4734 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u80 Z1651 80),Z5285,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2459,Z6152,Z2459,Z2459⟩,⟨Z3455,Z7090,Z3455,Z3455⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R Z4866 u76 76),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1860,Z5441,Z1860,Z1860⟩,⟨(R Z2740 u61 61),Z6440,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3696,Z7391,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z3979 u20 20) u76 76) u84 84),(R Z7808 u108 108),(R u65 Z64 65)⟩,⟨(R u71 Z1165 71),(R (R Z5068 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2041,Z5710,Z2041,Z2041⟩,⟨(R u121 Z2963 121),Z6713,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4274 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1447,(R (R Z5155 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2260,Z6008,Z2260,Z2260⟩,⟨Z3318,(R Z6897 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z609,(R (R (R Z4757 u20 20) u76 76) u84 84),Z609,Z609⟩,⟨Z1723,(R Z5322 u90 90),Z1723,Z1723⟩,⟨(R u57 Z2515 57),Z6224,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3533,Z7147,Z3533,Z3533⟩⟩,⟨⟨Z884,(R (R Z4909 u20 20) u84 84),Z884,Z884⟩,⟨Z1900,(R Z5488 u114 114),Z1900,Z1900⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6526,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3741,(R Z7547 u99 99),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4059 u90 90),(R Z7844 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5090 u20 20) u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2081 u120 120),Z5766,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z3046 121),Z6759,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4427,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1553,(R Z5195 u90 90),Z1553,Z1553⟩,⟨Z2330,Z6048,Z2330,Z2330⟩,⟨Z3359,Z6965,Z3359,Z3359⟩⟩,⟨⟨Z657,(R Z4782 u76 76),Z657,Z657⟩,⟨(R Z1761 u114 114),(R Z5356 u90 90),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2620,Z6352,Z2620,Z2620⟩,⟨Z3593,Z7222,Z3593,Z3593⟩⟩,⟨⟨Z958,(R Z4941 u90 90),Z958,Z958⟩,⟨Z1936,(R Z5536 u114 114),Z1936,Z1936⟩,⟨(R u63 Z2836 63),Z6572,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3787,Z7607,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R Z7723 u108 108),(R u1 Z15 1)⟩,⟨Z1076,Z4989,Z1076,Z1076⟩,⟨Z1965,Z5609,Z1965,Z1965⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6636 u99 99),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z287,(R (R Z4147 u20 20) u84 84),Z287,Z287⟩,⟨(R Z1363 u28 28),(R (R Z5116 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2151,Z5848,Z2151,Z2151⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6844 u28 28) u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z453,Z4582,Z453,Z453⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5245,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2401,Z6128,Z2401,Z2401⟩,⟨Z3433,(R Z7023 u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z719 7),(R Z4834 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1829,(R (R Z5403 u90 90) u114 114),Z1829,Z1829⟩,⟨(R u56 Z2677 56),(R Z6412 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3647,(R Z7349 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R (R Z7755 u28 28) u108 108),(R u1 Z36 1)⟩,⟨Z1118,Z5047,Z1118,Z1118⟩,⟨(R u7 Z1993 7),Z5665,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),(R Z6674 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4199,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1389,(R (R Z5138 u20 20) u84 84),Z1389,Z1389⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),Z5980,(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,⟨(R u126 Z3210 126),(R Z6879 u108 108),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4741 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u1 Z1663 1),(R Z5292 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6166,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3489,(R Z7118 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z840 65),(R Z4881 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1867 u99 99),(R Z5458 u114 114),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u85 Z2749 85),(R Z6494 u28 28),(R u85 Z2749 85),(R u85 Z2749 85)⟩,⟨Z3712,(R Z7512 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3995 u76 76),(R Z7821 u99 99),(R u65 Z68 65)⟩,⟨(R u71 Z1172 71),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,(R Z5726 u114 114),Z2052,Z2052⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6726,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4342,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R Z5168 u20 20) u84 84),(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩,⟨(R Z2266 u43 43),(R Z6016 u108 108),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3323,(R Z6910 u99 99),Z3323,Z3323⟩⟩,⟨⟨Z621,(R (R (R (R Z4762 u20 20) u76 76) u84 84) u114 114),Z621,Z621⟩,⟨Z1734,(R Z5332 u90 90),Z1734,Z1734⟩,⟨(R u121 Z2548 121),Z6244,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3550,(R Z7155 u99 99),Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z4914 u20 20) u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1911,(R Z5495 u114 114),Z1911,Z1911⟩,⟨(R u62 Z2790 62),(R Z6538 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3756,(R Z7578 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4082,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u57 Z1242 57),(R (R Z5095 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2093 57),(R Z5775 u114 114),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3059 121),Z6773,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4446 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u63 Z1562 63),(R (R Z5202 u90 90) u114 114),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2339,(R Z6062 u28 28),Z2339,Z2339⟩,⟨Z3380,Z6986,Z3380,Z3380⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4787 u76 76) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1787 u43 43),(R Z5369 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2643,Z6368,Z2643,Z2643⟩,⟨Z3609,(R Z7248 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R Z967 u84 84),(R Z4947 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1945 u46 46),Z5543,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2873 u120 120) u127 127),Z6582,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,⟨Z3805,(R Z7615 u99 99),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R Z7729 u108 108),(R u65 Z19 65)⟩,⟨(R (R Z1098 u21 21) u30 30),Z5010,(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,⟨Z1972,(R Z5626 u114 114),Z1972,Z1972⟩,⟨(R u57 Z2933 57),(R Z6644 u99 99),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z291,(R (R Z4162 u20 20) u84 84),Z291,Z291⟩,⟨Z1369,(R (R (R Z5121 u20 20) u84 84) u114 114),Z1369,Z1369⟩,⟨(R Z2161 u46 46),Z5864,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3198 126),Z6855,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z462,(R Z4650 u114 114),Z462,Z462⟩,⟨Z1637,(R Z5262 u114 114),Z1637,Z1637⟩,⟨(R u63 Z2415 63),Z6136,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3441,Z7029,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4843 u76 76) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1833,(R Z5413 u90 90),Z1833,Z1833⟩,⟨Z2700,(R Z6422 u99 99),Z2700,Z2700⟩,⟨Z3663,(R (R Z7358 u28 28) u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,(R (R Z7765 u28 28) u108 108),(R u1 Z40 1)⟩,⟨(R u7 Z1137 7),(R (R Z5059 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),(R Z5681 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2955 121),Z6688,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4223,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1393,(R (R Z5143 u20 20) u84 84),Z1393,Z1393⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z5992 u28 28),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6888,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4746 u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u65 Z1692 65),(R Z5299 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u80 Z2489 80),Z6184,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3501,Z7127,Z3501,Z3501⟩⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R (R Z4890 u76 76) u114 114),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1871,(R Z5467 u114 114),Z1871,Z1871⟩,⟨(R u85 Z2761 85),(R Z6508 u99 99),(R u85 Z2761 85),(R u85 Z2761 85)⟩,⟨Z3727,Z7520,Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z87,(R Z4022 u76 76),(R Z7825 u99 99),Z87⟩,⟨(R u56 Z1191 56),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2067,(R Z5738 u114 114),Z2067,Z2067⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6739,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4371,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1496,(R (R Z5174 u20 20) u84 84),Z1496,Z1496⟩,⟨Z2310,Z6024,Z2310,Z2310⟩,⟨Z3335,(R Z6925 u99 99),Z3335,Z3335⟩⟩,⟨⟨Z635,(R (R Z4768 u76 76) u90 90),Z635,Z635⟩,⟨Z1740,(R Z5342 u90 90),Z1740,Z1740⟩,⟨Z2576,Z6264,Z2576,Z2576⟩,⟨Z3568,Z7164,Z3568,Z3568⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4919 u20 20) u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z1920 u69 69),Z5509,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u126 Z2818 126),(R Z6549 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3762,(R Z7589 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4107,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u121 Z1274 121),(R (R Z5100 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2115 121),(R Z5817 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6811 u99 99),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4499,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1574,Z5214,Z1574,Z1574⟩,⟨Z2346,Z6078,Z2346,Z2346⟩,⟨Z3386,(R Z6996 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u80 Z681 80),(R (R (R Z4793 u76 76) u90 90) u114 114),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R Z1791 u43 43),(R (R Z5376 u90 90) u114 114),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2660 u99 99),Z6378,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3616,(R Z7265 u99 99),Z3616,Z3616⟩⟩,⟨⟨(R u85 Z1053 85),(R Z4960 u114 114),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z1951,Z5561,Z1951,Z1951⟩,⟨(R Z2877 u127 127),Z6600,(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨Z3823,Z7625,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R Z7698 u99 99),(R u1 Z4 1)⟩,⟨(R u85 Z1064 85),(R Z4973 u114 114),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1956,(R Z5592 u114 114),Z1956,Z1956⟩,⟨(R u56 Z2885 56),Z6620,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4130 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1282 u90 90),(R (R Z5107 u20 20) u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5828,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3118 u108 108),(R Z6835 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4531 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1600 u79 79),(R Z5229 u114 114),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u126 Z2384 126),Z6094,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3420,Z7010,Z3420,Z3420⟩⟩,⟨⟨(R u80 Z690 80),(R Z4809 u76 76),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1822,(R Z5392 u90 90),Z1822,Z1822⟩,⟨(R Z2665 u99 99),Z6394,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3632,Z7284,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,(R Z7740 u28 28),(R u65 Z26 65)⟩,⟨(R u85 Z1105 85),(R Z5030 u114 114),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1977,Z5634,Z1977,Z1977⟩,⟨(R u57 Z2941 57),Z6656,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4171 u20 20) u84 84),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1376,(R (R Z5128 u20 20) u84 84),Z1376,Z1376⟩,⟨(R Z2185 u108 108),Z5962,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3203 126),(R Z6864 u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4686 u114 114),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u80 Z1644 80),(R Z5271 u114 114),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u107 Z2438 107),Z6148,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3451,(R Z7058 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),(R Z4861 u76 76),(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨Z1838,Z5429,Z1838,Z1838⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6432,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3677,(R Z7384 u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3974 u76 76),(R (R Z7799 u99 99) u108 108),(R u1 Z45 1)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R (R Z5065 u20 20) u84 84),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u71 Z2023 71),Z5698,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2960 121),Z6708,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4255 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5151 u20 20) u84 84) u114 114),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2257,(R Z6002 u99 99),Z2257,Z2257⟩,⟨(R u126 Z3306 126),(R Z6894 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R (R Z4754 u20 20) u76 76) u84 84),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R Z1706 u99 99),(R Z5317 u90 90),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2507,Z6212,Z2507,Z2507⟩,⟨Z3528,(R (R Z7133 u28 28) u108 108),Z3528,Z3528⟩⟩,⟨⟨Z864,(R (R Z4906 u20 20) u84 84),Z864,Z864⟩,⟨Z1897,Z5483,Z1897,Z1897⟩,⟨(R u62 Z2777 62),Z6516,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3737,(R Z7529 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4051 u20 20) u84 84),(R Z7839 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1222,(R (R (R Z5084 u20 20) u84 84) u90 90),Z1222,Z1222⟩,⟨Z2078,Z5761,Z2078,Z2078⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6754 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4391,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 Z1542 126),(R (R Z5183 u20 20) u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2323,Z6036,Z2323,Z2323⟩,⟨Z3353,Z6931,Z3353,Z3353⟩⟩,⟨⟨(R Z650 u69 69),(R Z4777 u76 76),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1756,(R Z5350 u90 90),Z1756,Z1756⟩,⟨Z2586,Z6284,Z2586,Z2586⟩,⟨Z3575,(R Z7208 u99 99),Z3575,Z3575⟩⟩,⟨⟨(R Z941 u20 20),(R Z4937 u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1925,Z5519,Z1925,Z1925⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6562 u28 28),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z3778,(R Z7594 u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3835,(R (R Z7714 u99 99) u108 108),(R u1 Z12 1)⟩,⟨(R u85 (R Z1073 u69 69) 85),Z4981,(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨Z1961,(R Z5602 u114 114),Z1961,Z1961⟩,⟨(R u56 Z2894 56),(R Z6630 u99 99),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z268,(R (R Z4141 u20 20) u84 84),Z268,Z268⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5111 u20 20) u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2138,(R Z5839 u114 114),Z2138,Z2138⟩,⟨(R Z3123 u108 108),(R Z6840 u28 28),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z446,Z4563,Z446,Z446⟩,⟨(R (R Z1605 u79 79) u127 127),Z5239,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u126 Z2391 126),Z6114,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,(R (R Z7018 u99 99) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z696,(R Z4828 u76 76),Z696,Z696⟩,⟨Z1826,(R Z5398 u90 90),Z1826,Z1826⟩,⟨Z2669,Z6408,Z2669,Z2669⟩,⟨Z3642,Z7326,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3876,(R (R (R Z7750 u28 28) u99 99) u108 108),(R u65 Z33 65)⟩,⟨Z1113,Z5040,Z1113,Z1113⟩,⟨(R u7 Z1987 7),Z5643,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6666,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4183 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1385,(R (R Z5133 u20 20) u84 84),Z1385,Z1385⟩,⟨(R u107 Z2228 107),Z5974,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3207 126),Z6875,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4735 u76 76) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u80 Z1652 80),(R Z5286 u114 114),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6158,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3456,(R Z7091 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),(R Z4876 u76 76),(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨Z1863,(R Z5448 u114 114),Z1863,Z1863⟩,⟨(R (R Z2741 u21 21) u61 61),Z6442,(R (R Z2741 u21 21) u61 61),(R (R Z2741 u21 21) u61 61)⟩,⟨Z3707,(R Z7491 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3983 u76 76),Z7810,(R u65 Z65 65)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R (R Z5069 u20 20) u84 84),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u56 Z2042 56),(R Z5711 u114 114),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2964 121),(R Z6721 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R Z4306 u90 90),(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R Z5165 u20 20) u84 84),(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,⟨Z2261,Z6010,Z2261,Z2261⟩,⟨Z3319,Z6898,Z3319,Z3319⟩⟩,⟨⟨Z612,(R (R (R Z4758 u20 20) u76 76) u84 84),Z612,Z612⟩,⟨Z1724,(R Z5325 u90 90),Z1724,Z1724⟩,⟨(R u57 Z2518 57),Z6226,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3534,(R Z7148 u108 108),Z3534,Z3534⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4910 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1902,Z5490,Z1902,Z1902⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6530,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3750,(R (R Z7548 u99 99) u108 108),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z141,Z4067,(R Z7845 u108 108),Z141⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5091 u20 20) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2082 u120 120),(R Z5768 u114 114),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6760 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4431,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1554,(R Z5197 u90 90),Z1554,Z1554⟩,⟨Z2332,Z6052,Z2332,Z2332⟩,⟨Z3372,Z6966,Z3372,Z3372⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z4784 u76 76) u90 90),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R Z1762 u114 114),(R (R Z5357 u90 90) u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2623,Z6358,Z2623,Z2623⟩,⟨Z3594,(R Z7241 u99 99),Z3594,Z3594⟩⟩,⟨⟨Z961,(R Z4942 u90 90),Z961,Z961⟩,⟨Z1937,Z5537,Z1937,Z1937⟩,⟨Z2863,(R Z6574 u99 99),Z2863,Z2863⟩,⟨Z3789,(R Z7612 u99 99),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,Z7725,(R u1 Z16 1)⟩,⟨Z1088,(R Z4996 u114 114),Z1088,Z1088⟩,⟨Z1966,(R Z5611 u114 114),Z1966,Z1966⟩,⟨(R (R u56 Z2902 56) u64 64),(R (R Z6638 u99 99) u108 108),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z288,(R (R Z4149 u20 20) u84 84),Z288,Z288⟩,⟨(R Z1364 u28 28),(R (R Z5117 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2157 u46 46),(R Z5853 u114 114),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z6846 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z456,Z4623,Z456,Z456⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5248,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u63 Z2404 63),(R Z6130 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3434,Z7024,Z3434,Z3434⟩⟩,⟨⟨(R u7 Z720 7),(R Z4836 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1830,(R (R Z5404 u90 90) u114 114),Z1830,Z1830⟩,⟨(R u56 Z2678 56),Z6416,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3649,(R (R Z7355 u28 28) u99 99),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R (R Z7759 u28 28) u108 108),(R u1 Z37 1)⟩,⟨Z1128,Z5052,Z1128,Z1128⟩,⟨(R u7 Z1995 7),(R Z5666 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2952 121),Z6680,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4203,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1390,(R (R Z5140 u20 20) u84 84),Z1390,Z1390⟩,⟨(R (R u107 Z2238 107) u108 108),Z5986,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R u63 Z3230 63),Z6884,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4743 u76 76),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u1 Z1666 1),Z5293,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2482,Z6168,Z2482,Z2482⟩,⟨Z3491,Z7119,Z3491,Z3491⟩⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R (R Z4883 u76 76) u114 114),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨(R (R Z1868 u99 99) u108 108),Z5460,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u85 Z2752 85),Z6500,(R u85 Z2752 85),(R u85 Z2752 85)⟩,⟨Z3713,(R Z7515 u99 99),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3999 u76 76),(R Z7822 u99 99),(R u65 Z69 65)⟩,⟨(R u71 Z1174 71),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2057,Z5730,Z2057,Z2057⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6730,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4343,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u85 Z1475 85),(R (R Z5170 u20 20) u84 84),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2267 u43 43),Z6018,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3326,Z6918,Z3326,Z3326⟩⟩,⟨⟨Z625,(R (R (R Z4763 u20 20) u76 76) u84 84),Z625,Z625⟩,⟨Z1735,(R (R Z5334 u90 90) u114 114),Z1735,Z1735⟩,⟨(R u121 Z2550 121),Z6252,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3563,Z7158,Z3563,Z3563⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R (R Z4915 u20 20) u84 84) u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1914,(R Z5497 u114 114),Z1914,Z1914⟩,⟨(R u62 Z2792 62),(R (R Z6542 u28 28) u99 99),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3758,(R Z7581 u99 99),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4083,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u57 Z1244 57),(R (R (R Z5096 u20 20) u84 84) u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2100 57),(R Z5777 u114 114),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6775 u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4447 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u63 Z1563 63),(R Z5203 u90 90),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2342,Z6068,Z2342,Z2342⟩,⟨Z3382,Z6987,Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z4789 u76 76) u90 90),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1788,(R Z5371 u90 90),Z1788,Z1788⟩,⟨Z2646,Z6370,Z2646,Z2646⟩,⟨Z3613,(R Z7252 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z968 u84 84),(R Z4950 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1948 u46 46),(R Z5545 u114 114),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2874 u120 120),Z6584,(R Z2874 u120 120),(R Z2874 u120 120)⟩,⟨Z3806,Z7621,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R (R Z7734 u28 28) u99 99),(R u65 Z21 65)⟩,⟨(R (R Z1100 u21 21) u30 30),Z5013,(R (R Z1100 u21 21) u30 30),(R (R Z1100 u21 21) u30 30)⟩,⟨Z1973,Z5627,Z1973,Z1973⟩,⟨(R u57 Z2935 57),(R Z6646 u99 99),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z292,(R (R Z4163 u20 20) u84 84),Z292,Z292⟩,⟨Z1370,(R (R Z5122 u20 20) u84 84),Z1370,Z1370⟩,⟨(R Z2162 u46 46),Z5954,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3199 126),(R Z6856 u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z464,(R Z4651 u114 114),Z464,Z464⟩,⟨(R u80 Z1638 80),Z5264,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2423 u43 43),Z6138,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3443,(R Z7032 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u80 Z798 80),(R Z4847 u76 76),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1834,Z5418,Z1834,Z1834⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6424 u99 99),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3665,Z7365,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3884,(R Z7768 u28 28),(R u1 Z41 1)⟩,⟨(R u7 Z1139 7),(R (R Z5060 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),Z5685,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2956 121),(R Z6694 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4226,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1427,(R (R Z5144 u20 20) u84 84),Z1427,Z1427⟩,⟨Z2253,Z5994,Z2253,Z2253⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6890,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z548,(R Z4749 u76 76),Z548,Z548⟩,⟨(R u65 Z1694 65),(R Z5301 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u80 Z2490 80),Z6192,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3503,(R Z7128 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4892 u76 76) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1876,Z5469,Z1876,Z1876⟩,⟨(R u85 Z2764 85),Z6510,(R u85 Z2764 85),(R u85 Z2764 85)⟩,⟨Z3729,Z7521,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z88,(R Z4030 u76 76),(R (R Z7827 u99 99) u108 108),Z88⟩,⟨(R u56 Z1197 56),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2069,(R Z5739 u114 114),Z2069,Z2069⟩,⟨Z3018,Z6740,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z361 71),Z4375,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1530 126),(R (R Z5176 u20 20) u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6026,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3337,Z6926,Z3337,Z3337⟩⟩,⟨⟨Z644,(R Z4771 u76 76),Z644,Z644⟩,⟨Z1743,(R Z5344 u90 90),Z1743,Z1743⟩,⟨Z2579,(R Z6268 u99 99),Z2579,Z2579⟩,⟨Z3569,Z7166,Z3569,Z3569⟩⟩,⟨⟨Z917,(R Z4921 u90 90),Z917,Z917⟩,⟨(R Z1921 u69 69),Z5510,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R (R Z2821 u114 114) u120 120),(R Z6550 u28 28),(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,⟨Z3763,(R (R Z7590 u28 28) u99 99),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4122 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u121 Z1276 121),(R (R Z5102 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2117 121),Z5818,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6813,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4506,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1580,(R Z5216 u114 114),Z1580,Z1580⟩,⟨Z2347,Z6080,Z2347,Z2347⟩,⟨Z3388,(R (R Z6997 u28 28) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4794 u76 76) u90 90),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1818,(R Z5377 u90 90),Z1818,Z1818⟩,⟨Z2661,Z6380,Z2661,Z2661⟩,⟨Z3617,(R Z7273 u99 99),Z3617,Z3617⟩⟩,⟨⟨(R u85 Z1054 85),Z4964,(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨Z1952,Z5564,Z1952,Z1952⟩,⟨(R u56 Z2879 56),(R Z6602 u99 99),(R u56 Z2879 56),(R u56 Z2879 56)⟩,⟨Z3826,(R Z7688 u28 28),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3831,(R Z7701 u108 108),(R u1 Z5 1)⟩,⟨(R u85 Z1067 85),Z4977,(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨Z1957,Z5593,Z1957,Z1957⟩,⟨(R u56 Z2888 56),Z6622,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4131 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5108 u20 20) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2126 121),Z5830,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3119,Z6837,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z431 65),Z4539,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5233,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u126 Z2386 126),Z6098,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,Z7011,Z3422,Z3422⟩⟩,⟨⟨(R u80 Z691 80),(R Z4811 u76 76),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1823,(R Z5393 u90 90),Z1823,Z1823⟩,⟨Z2666,Z6398,Z2666,Z2666⟩,⟨Z3633,(R Z7313 u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3873,(R (R Z7741 u28 28) u99 99),(R u65 Z27 65)⟩,⟨(R u85 Z1108 85),Z5031,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u7 Z1981 7),(R Z5638 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),(R Z6658 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4174 u20 20) u84 84),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1379,(R (R Z5130 u20 20) u84 84),Z1379,Z1379⟩,⟨(R Z2186 u108 108),Z5964,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3204 126),(R (R Z6865 u99 99) u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4702,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u80 Z1646 80),Z5273,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6149,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3452,Z7062,Z3452,Z3452⟩⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),(R (R Z4862 u76 76) u114 114),(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨Z1856,Z5435,Z1856,Z1856⟩,⟨Z2719,(R Z6434 u108 108),Z2719,Z2719⟩,⟨Z3689,(R Z7388 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z3977 u20 20) u76 76) u84 84),(R Z7800 u99 99),(R u65 Z62 65)⟩,⟨(R u71 Z1161 71),(R (R Z5066 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2024 u99 99),Z5700,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2961 121),Z6710,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4263 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5152 u20 20) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2258,(R Z6004 u99 99),Z2258,Z2258⟩,⟨(R (R Z3315 u120 120) u127 127),Z6895,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z599,(R (R (R Z4755 u20 20) u76 76) u84 84),Z599,Z599⟩,⟨Z1712,(R Z5319 u90 90),Z1712,Z1712⟩,⟨(R u57 Z2509 57),Z6214,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3530,(R Z7136 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z873,(R (R Z4907 u20 20) u84 84),Z873,Z873⟩,⟨Z1898,Z5484,Z1898,Z1898⟩,⟨(R u62 Z2780 62),(R Z6518 u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3738,(R Z7532 u99 99),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4055,Z7842,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5086 u20 20) u84 84) u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2079 u120 120),(R Z5762 u114 114),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6756,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4399 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1546 126),(R (R Z5185 u20 20) u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2325,Z6040,Z2325,Z2325⟩,⟨Z3355,(R Z6961 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z4778 u76 76) u114 114),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R Z1759 u114 114),(R Z5352 u90 90),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2613,Z6292,Z2613,Z2613⟩,⟨Z3589,Z7210,Z3589,Z3589⟩⟩,⟨⟨(R Z942 u20 20),(R Z4938 u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1928,(R Z5526 u114 114),Z1928,Z1928⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z6566 u28 28),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,⟨Z3780,(R Z7595 u28 28),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3837,(R Z7715 u99 99),(R u1 Z13 1)⟩,⟨(R u85 (R Z1074 u69 69) 85),Z4983,(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨Z1962,Z5604,Z1962,Z1962⟩,⟨(R u56 Z2897 56),(R Z6632 u99 99),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z269,(R (R Z4142 u20 20) u84 84),Z269,Z269⟩,⟨Z1341,(R (R Z5113 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2140,(R Z5841 u114 114),Z2140,Z2140⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6841 u28 28) u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z450,(R Z4567 u114 114),Z450,Z450⟩,⟨Z1606,(R Z5241 u114 114),Z1606,Z1606⟩,⟨(R u126 Z2393 126),Z6120,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3428,(R Z7019 u99 99),Z3428,Z3428⟩⟩,⟨⟨Z703,(R Z4830 u76 76),Z703,Z703⟩,⟨Z1827,(R Z5399 u90 90),Z1827,Z1827⟩,⟨(R u56 Z2671 56),(R Z6409 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3644,(R Z7346 u99 99),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3877,(R (R Z7752 u28 28) u99 99),(R (R u65 Z34 65) u69 69)⟩,⟨Z1115,(R Z5042 u114 114),Z1115,Z1115⟩,⟨(R u7 Z1990 7),Z5648,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2949 121),Z6670,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4191 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1386,(R (R Z5134 u20 20) u84 84),Z1386,Z1386⟩,⟨(R u107 Z2234 107),Z5976,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3208 126),Z6876,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z493,(R Z4737 u76 76),Z493,Z493⟩,⟨Z1654,Z5288,Z1654,Z1654⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6162,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3458,(R Z7097 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z811,(R (R Z4877 u76 76) u114 114),Z811,Z811⟩,⟨(R (R Z1865 u99 99) u108 108),Z5450,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R (R Z2743 u21 21) u61 61),Z6446,(R (R Z2743 u21 21) u61 61),(R (R Z2743 u21 21) u61 61)⟩,⟨Z3708,(R Z7494 u99 99),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3986 u76 76) u90 90),(R Z7812 u108 108),(R u65 Z66 65)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R (R Z5071 u20 20) u84 84),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u56 Z2044 56),Z5715,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2965,(R Z6724 u99 99),Z2965,Z2965⟩⟩,⟨⟨Z334,Z4314,Z334,Z334⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5166 u20 20) u84 84) u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2262,Z6012,Z2262,Z2262⟩,⟨Z3321,Z6899,Z3321,Z3321⟩⟩,⟨⟨Z615,(R (R (R Z4760 u20 20) u76 76) u84 84),Z615,Z615⟩,⟨Z1726,(R Z5328 u90 90),Z1726,Z1726⟩,⟨(R u121 Z2544 121),Z6232,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3545,(R Z7153 u99 99),Z3545,Z3545⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4911 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1903,Z5492,Z1903,Z1903⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6532,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3752,(R Z7557 u108 108),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4071,Z7848,(R Z162 u20 20)⟩,⟨Z1235,(R (R Z5092 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2083,Z5772,Z2083,Z2083⟩,⟨(R u121 Z3048 121),(R Z6769 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z387,Z4439,Z387,Z387⟩,⟨(R u63 Z1557 63),(R Z5198 u90 90),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2334,Z6058,Z2334,Z2334⟩,⟨Z3373,(R Z6982 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z4785 u76 76) u90 90),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R Z1763 u114 114),(R Z5361 u90 90),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2632,Z6360,Z2632,Z2632⟩,⟨Z3595,Z7243,Z3595,Z3595⟩⟩,⟨⟨(R Z964 u84 84),(R Z4944 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1940,Z5538,Z1940,Z1940⟩,⟨Z2864,(R Z6576 u99 99),Z2864,Z2864⟩,⟨Z3801,(R Z7613 u99 99),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R Z7727 u108 108),(R u1 Z17 1)⟩,⟨Z1092,Z5000,Z1092,Z1092⟩,⟨Z1968,Z5613,Z1968,Z1968⟩,⟨(R (R u56 Z2903 56) u64 64),(R (R Z6640 u99 99) u108 108),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z289,(R (R Z4151 u20 20) u84 84),Z289,Z289⟩,⟨(R Z1365 u28 28),(R (R Z5119 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2159 u46 46),(R Z5855 u114 114),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3195 126),(R Z6849 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z457,(R Z4627 u114 114),Z457,Z457⟩,⟨Z1633,(R Z5252 u114 114),Z1633,Z1633⟩,⟨(R u63 Z2409 63),(R Z6132 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3437,Z7026,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z722 7),(R Z4839 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1831,(R (R Z5406 u90 90) u114 114),Z1831,Z1831⟩,⟨Z2680,Z6418,Z2680,Z2680⟩,⟨Z3651,(R Z7356 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R Z7761 u28 28),(R u1 Z38 1)⟩,⟨Z1129,(R (R (R Z5057 u20 20) u84 84) u90 90),Z1129,Z1129⟩,⟨(R u7 Z1996 7),Z5670,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2953 121),Z6682,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4211,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1391,(R (R Z5141 u20 20) u84 84),Z1391,Z1391⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),Z5988,(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,⟨(R u63 Z3231 63),Z6885,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4744 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u1 Z1672 1),Z5294,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u80 Z2484 80),Z6172,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3498,Z7123,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z845 65),(R Z4887 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1869 u99 99) u108 108),Z5462,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u85 Z2755 85),Z6502,(R u85 Z2755 85),(R u85 Z2755 85)⟩,⟨Z3715,Z7517,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4010 u76 76),(R (R Z7823 u99 99) u108 108),(R u65 Z70 65)⟩,⟨(R u71 Z1175 71),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2058,(R Z5732 u114 114),Z2058,Z2058⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6734,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4355,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1476,(R (R (R Z5172 u20 20) u84 84) u114 114),Z1476,Z1476⟩,⟨Z2268,Z6020,Z2268,Z2268⟩,⟨Z3328,Z6919,Z3328,Z3328⟩⟩,⟨⟨Z631,(R (R (R Z4764 u20 20) u76 76) u84 84),Z631,Z631⟩,⟨Z1736,(R Z5338 u90 90),Z1736,Z1736⟩,⟨(R u121 Z2551 121),(R Z6256 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3564,(R Z7159 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4916 u20 20) u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1918,Z5499,Z1918,Z1918⟩,⟨(R u126 Z2806 126),(R (R Z6544 u28 28) u99 99),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3759,Z7583,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4091,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u57 Z1245 57),(R (R Z5097 u20 20) u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2102 57),Z5781,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3071,Z6795,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z415 65),Z4455,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u63 Z1566 63),(R Z5206 u90 90),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2344,(R Z6074 u99 99),Z2344,Z2344⟩,⟨Z3384,(R Z6988 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4791 u76 76) u90 90),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1789 u43 43),(R Z5374 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2652,(R Z6374 u99 99),Z2652,Z2652⟩,⟨Z3614,(R (R Z7253 u28 28) u108 108),Z3614,Z3614⟩⟩,⟨⟨Z969,Z4952,Z969,Z969⟩,⟨(R Z1949 u46 46),Z5549,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z2875 u120 120) u127 127),Z6592,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,⟨Z3808,Z7622,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R Z7736 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z1101 u21 21) u30 30),(R Z5015 u114 114),(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨Z1974,Z5628,Z1974,Z1974⟩,⟨(R u57 Z2936 57),(R Z6650 u99 99),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z293,(R (R (R Z4166 u20 20) u84 84) u114 114),Z293,Z293⟩,⟨Z1372,(R (R Z5123 u20 20) u84 84),Z1372,Z1372⟩,⟨Z2171,Z5956,Z2171,Z2171⟩,⟨(R u126 Z3200 126),Z6858,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z473,Z4659,Z473,Z473⟩,⟨Z1639,Z5266,Z1639,Z1639⟩,⟨(R u107 Z2428 107),Z6140,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3445,Z7039,Z3445,Z3445⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z4853 u76 76) u114 114),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1835,Z5419,Z1835,Z1835⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6426,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3670,(R Z7366 u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R Z7787 u108 108),(R u1 Z42 1)⟩,⟨(R u7 Z1146 7),(R (R Z5061 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2013 71),(R Z5687 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2957 121),(R Z6698 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4227,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5146 u20 20) u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2254,Z5996,Z2254,Z2254⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6891 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z550,(R (R (R Z4751 u20 20) u76 76) u84 84),Z550,Z550⟩,⟨(R u65 Z1695 65),Z5305,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u80 Z2495 80),(R Z6196 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3505,(R (R Z7130 u28 28) u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z853 65),(R Z4894 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,Z5471,Z1879,Z1879⟩,⟨Z2766,Z6512,Z2766,Z2766⟩,⟨Z3732,(R Z7525 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4035 u76 76),(R (R Z7828 u99 99) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u56 Z1202 56),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2071,(R Z5741 u114 114),Z2071,Z2071⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6741 u99 99),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4379,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u126 Z1535 126),(R (R (R Z5178 u20 20) u84 84) u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6028,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3341,Z6927,Z3341,Z3341⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4772 u76 76),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1749,(R (R Z5346 u90 90) u114 114),Z1749,Z1749⟩,⟨Z2581,Z6269,Z2581,Z2581⟩,⟨Z3570,(R Z7168 u108 108),Z3570,Z3570⟩⟩,⟨⟨Z932,Z4927,Z932,Z932⟩,⟨(R Z1922 u69 69),Z5511,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2825,(R Z6552 u28 28),Z2825,Z2825⟩,⟨Z3764,(R Z7591 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4123 u20 20) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u121 Z1277 121),(R (R Z5103 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2119 121),(R Z5823 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6814 u108 108),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4515,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1581,Z5218,Z1581,Z1581⟩,⟨(R u126 Z2377 126),Z6082,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3390,(R Z7000 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z683,(R (R Z4795 u76 76) u90 90),Z683,Z683⟩,⟨Z1819,(R Z5380 u90 90),Z1819,Z1819⟩,⟨(R Z2662 u99 99),Z6382,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3618,(R (R Z7274 u99 99) u108 108),Z3618,Z3618⟩⟩,⟨⟨(R u85 Z1056 85),Z4966,(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨Z1953,(R Z5575 u114 114),Z1953,Z1953⟩,⟨(R u56 Z2881 56),Z6610,(R u56 Z2881 56),(R u56 Z2881 56)⟩,⟨Z3827,(R (R Z7690 u28 28) u99 99),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3832,Z7707,(R u1 Z6 1)⟩,⟨(R u85 (R Z1070 u69 69) 85),Z4979,(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨Z1959,Z5594,Z1959,Z1959⟩,⟨(R u56 Z2890 56),Z6626,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨Z247,(R (R Z4138 u20 20) u84 84),Z247,Z247⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5109 u20 20) u84 84) u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2128 121),Z5833,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3120 u108 108),Z6838,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z436,Z4558,Z436,Z436⟩,⟨(R (R Z1603 u79 79) u127 127),Z5235,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u126 Z2388 126),Z6100,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3424,(R Z7016 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R u80 Z692 80),(R Z4816 u76 76),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1824,(R Z5395 u90 90),Z1824,Z1824⟩,⟨(R u56 Z2667 56),Z6400,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3635,Z7314,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,(R (R Z7744 u28 28) u108 108),(R u65 Z31 65)⟩,⟨(R u85 Z1110 85),Z5034,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u7 Z1984 7),(R Z5639 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),(R Z6660 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4181 u20 20) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1381,(R (R Z5131 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2187,Z5966,Z2187,Z2187⟩,⟨(R u126 Z3205 126),(R Z6867 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4733 u20 20) u76 76) u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u80 Z1649 80),Z5275,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2454,Z6150,Z2454,Z2454⟩,⟨Z3454,(R Z7064 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),(R Z4863 u76 76),(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨Z1857,(R Z5437 u114 114),Z1857,Z1857⟩,⟨Z2731,(R Z6436 u108 108),Z2731,Z2731⟩,⟨Z3691,Z7390,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z7801 u99 99),(R u65 Z63 65)⟩,⟨(R u71 Z1163 71),(R (R (R Z5067 u20 20) u84 84) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,Z5703,Z2030,Z2030⟩,⟨(R u121 Z2962 121),Z6712,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4271 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5153 u20 20) u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2259,Z6006,Z2259,Z2259⟩,⟨Z3317,Z6896,Z3317,Z3317⟩⟩,⟨⟨Z606,(R (R (R Z4756 u20 20) u76 76) u84 84),Z606,Z606⟩,⟨Z1718,(R (R Z5321 u90 90) u114 114),Z1718,Z1718⟩,⟨(R u57 Z2512 57),Z6216,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3531,(R Z7141 u108 108),Z3531,Z3531⟩⟩,⟨⟨Z882,(R (R Z4908 u20 20) u84 84),Z882,Z882⟩,⟨Z1899,Z5486,Z1899,Z1899⟩,⟨(R u62 Z2781 62),Z6524,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3739,Z7541,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4058 u90 90),(R Z7843 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5088 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2080 u120 120),Z5764,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3033 57),(R Z6757 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4407,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1547 u90 90),(R (R Z5188 u20 20) u84 84),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2328,Z6046,Z2328,Z2328⟩,⟨Z3357,(R Z6964 u99 99),Z3357,Z3357⟩⟩,⟨⟨Z652,(R Z4780 u76 76),Z652,Z652⟩,⟨Z1760,(R Z5353 u90 90),Z1760,Z1760⟩,⟨Z2619,Z6350,Z2619,Z2619⟩,⟨Z3591,(R Z7217 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z943,(R Z4939 u90 90),Z943,Z943⟩,⟨Z1931,Z5530,Z1931,Z1931⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z6568 u28 28),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,⟨Z3782,(R Z7596 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3840,(R Z7719 u108 108),(R u1 Z14 1)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z4985 u114 114),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1963,Z5606,Z1963,Z1963⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z6634 u99 99),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z270,(R (R Z4143 u20 20) u84 84),Z270,Z270⟩,⟨Z1358,(R (R Z5115 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2145,Z5845,Z2145,Z2145⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6843 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z452,Z4575,Z452,Z452⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5243,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2394 126),Z6126,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3430,Z7022,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4832 u76 76) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1828,(R Z5401 u90 90),Z1828,Z1828⟩,⟨(R u56 Z2672 56),(R Z6410 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3645,Z7348,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,Z3878,(R (R Z7753 u28 28) u99 99),Z35⟩,⟨Z1116,(R Z5045 u114 114),Z1116,Z1116⟩,⟨(R u7 Z1992 7),Z5661,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2950 121),Z6672,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4195,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1388,(R (R Z5136 u20 20) u84 84),Z1388,Z1388⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),Z5978,(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,⟨(R u126 Z3209 126),Z6877,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z514,(R Z4738 u76 76),Z514,Z514⟩,⟨Z1659,Z5290,Z1659,Z1659⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6164,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3488,(R Z7103 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z814 1),(R Z4879 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1866 u99 99) u108 108),Z5452,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R (R Z2744 u21 21) u61 61),Z6448,(R (R Z2744 u21 21) u61 61),(R (R Z2744 u21 21) u61 61)⟩,⟨Z3710,Z7496,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3990 u76 76),(R Z7813 u108 108),(R u65 Z67 65)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u56 Z2047 56),Z5725,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6725,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4327,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1471 u21 21) u30 30) u61 61),(R (R Z5167 u20 20) u84 84),(R (R (R Z1471 u21 21) u30 30) u61 61),(R (R (R Z1471 u21 21) u30 30) u61 61)⟩,⟨(R Z2264 u43 43),(R Z6014 u108 108),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3322,Z6900,Z3322,Z3322⟩⟩,⟨⟨Z620,(R (R (R Z4761 u20 20) u76 76) u84 84),Z620,Z620⟩,⟨Z1729,(R Z5330 u90 90),Z1729,Z1729⟩,⟨(R u121 Z2547 121),Z6240,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3546,(R (R Z7154 u99 99) u108 108),Z3546,Z3546⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4913 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1905,(R Z5494 u114 114),Z1905,Z1905⟩,⟨(R u62 Z2789 62),(R Z6534 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3755,Z7559,Z3755,Z3755⟩⟩⟩,⟨⟨⟨Z163,Z4079,(R Z7851 u108 108),Z163⟩,⟨(R u57 Z1239 57),(R (R Z5094 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),(R Z5774 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6772 u99 99),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4443,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u63 Z1560 63),(R Z5200 u90 90),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2336,Z6060,Z2336,Z2336⟩,⟨Z3375,(R Z6985 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z4786 u76 76) u90 90),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R Z1764 u114 114),(R (R Z5367 u90 90) u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2635,(R Z6362 u28 28),Z2635,Z2635⟩,⟨Z3596,(R Z7244 u108 108),Z3596,Z3596⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4946 u90 90) u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1943,Z5540,Z1943,Z1943⟩,⟨(R (R Z2872 u120 120) u127 127),Z6580,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,⟨Z3803,(R (R Z7614 u99 99) u108 108),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R Z7728 u108 108),(R u1 Z18 1)⟩,⟨Z1095,(R Z5006 u114 114),Z1095,Z1095⟩,⟨Z1971,Z5615,Z1971,Z1971⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z6642 u99 99),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z290,(R (R Z4159 u20 20) u84 84),Z290,Z290⟩,⟨Z1368,(R (R Z5120 u20 20) u84 84),Z1368,Z1368⟩,⟨Z2160,(R Z5858 u114 114),Z2160,Z2160⟩,⟨(R u126 Z3197 126),(R Z6852 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z459,Z4635,Z459,Z459⟩,⟨(R u80 Z1635 80),Z5261,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u63 Z2411 63),Z6134,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3439,(R Z7027 u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z723 7),(R Z4842 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1832,(R Z5410 u90 90),Z1832,Z1832⟩,⟨(R u56 Z2683 56),Z6420,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3661,(R Z7357 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R (R Z7764 u28 28) u108 108),(R u1 Z39 1)⟩,⟨(R u7 Z1135 7),(R (R Z5058 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),Z5680,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2954 121),Z6686,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4215,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1392,(R (R (R Z5142 u20 20) u84 84) u114 114),Z1392,Z1392⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),(R Z5990 u28 28),(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6887,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4745 u76 76) u114 114),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u1 Z1675 1),Z5296,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2488,Z6180,Z2488,Z2488⟩,⟨Z3500,(R Z7124 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4889 u76 76) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1870 u108 108),Z5465,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u85 Z2758 85),(R Z6506 u99 99),(R u85 Z2758 85),(R u85 Z2758 85)⟩,⟨Z3725,(R Z7518 u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4011 u76 76),(R Z7824 u99 99),(R u65 Z71 65)⟩,⟨Z1182,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1182,Z1182⟩,⟨Z2061,Z5736,Z2061,Z2061⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6738 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4362,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u85 Z1487 85),(R (R Z5173 u20 20) u84 84),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2295,Z6022,Z2295,Z2295⟩,⟨Z3333,Z6923,Z3333,Z3333⟩⟩,⟨⟨Z632,(R (R (R Z4766 u20 20) u76 76) u84 84),Z632,Z632⟩,⟨Z1738,(R Z5340 u90 90),Z1738,Z1738⟩,⟨(R Z2556 u114 114),Z6260,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3566,(R Z7163 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z4917 u20 20) u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z1919 u69 69),Z5504,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 Z2807 126),(R Z6548 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3760,(R Z7588 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4095,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u57 Z1248 57),(R (R Z5098 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5784,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3092 u64 64),(R Z6808 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4471,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u63 Z1571 63),Z5209,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2345,(R Z6076 u99 99),Z2345,Z2345⟩,⟨Z3385,(R (R Z6994 u28 28) u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4792 u76 76) u90 90),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1790 u43 43),(R Z5375 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2657,(R Z6376 u99 99),Z2657,Z2657⟩,⟨Z3615,(R Z7261 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u85 Z1051 85),Z4958,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R Z1950 u46 46),(R Z5560 u114 114),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6594,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3809,(R Z7623 u108 108),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R (R Z7737 u28 28) u108 108),(R u65 Z23 65)⟩,⟨(R u85 Z1103 85),Z5016,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1975,Z5630,Z1975,Z1975⟩,⟨(R u57 Z2939 57),(R Z6652 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z294 u69 69),(R (R (R Z4167 u20 20) u84 84) u114 114),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1373,(R (R Z5125 u20 20) u84 84),Z1373,Z1373⟩,⟨Z2180,Z5958,Z2180,Z2180⟩,⟨(R u126 Z3201 126),(R Z6859 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z484,Z4666,Z484,Z484⟩,⟨(R u80 Z1640 80),Z5269,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2429,(R Z6142 u99 99),Z2429,Z2429⟩,⟨Z3446,(R Z7043 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u80 Z800 80),(R Z4857 u76 76),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1836,Z5423,Z1836,Z1836⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6428,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3671,(R (R Z7379 u99 99) u108 108),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R Z7792 u108 108),(R u1 Z43 1)⟩,⟨(R u7 Z1148 7),(R (R Z5062 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),Z5691,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2958 121),(R Z6700 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4231 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5149 u20 20) u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2255,Z5998,Z2255,Z2255⟩,⟨(R u126 Z3302 126),Z6892,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z555,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),Z555,Z555⟩,⟨(R u65 Z1703 65),Z5308,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u80 Z2500 80),Z6200,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3506,(R Z7131 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R (R Z4904 u20 20) u84 84),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1893,Z5481,Z1893,Z1893⟩,⟨Z2772,Z6513,Z2772,Z2772⟩,⟨Z3733,(R Z7526 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4042 u76 76),(R Z7833 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1203 u20 20),(R (R (R (R Z5082 u20 20) u84 84) u90 90) u114 114),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2074,Z5745,Z2074,Z2074⟩,⟨(R u57 Z3020 57),Z6743,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4382,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 Z1536 126),(R (R (R Z5179 u20 20) u84 84) u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6030,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3351,(R Z6928 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z4774 u76 76),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1751,(R Z5347 u90 90),Z1751,Z1751⟩,⟨Z2582,Z6272,Z2582,Z2582⟩,⟨Z3572,Z7182,Z3572,Z3572⟩⟩,⟨⟨(R Z938 u20 20),Z4929,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1923 u69 69),Z5513,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u56 Z2826 56),(R (R Z6554 u28 28) u108 108),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3775,(R Z7592 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u121 Z1279 121),(R (R Z5104 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5824 u114 114),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3106,Z6830,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z427 65),Z4523,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1584,Z5220,Z1584,Z1584⟩,⟨(R u126 Z2380 126),Z6084,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3412,Z7003,Z3412,Z3412⟩⟩,⟨⟨Z687,(R (R Z4797 u76 76) u90 90),Z687,Z687⟩,⟨Z1820,(R Z5390 u90 90),Z1820,Z1820⟩,⟨(R Z2663 u99 99),(R Z6386 u108 108),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3619,(R Z7275 u99 99),Z3619,Z3619⟩⟩,⟨⟨(R u85 Z1058 85),Z4969,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1954,Z5577,Z1954,Z1954⟩,⟨(R u56 Z2882 56),(R Z6614 u108 108),(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3828,(R Z7692 u28 28),Z3828,Z3828⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34005 ok34005)
