import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s29168 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139647037456474) (lf 155653) (lf 155653)) (node (lf 6644129827) (lf 139650862661696) (lf 6644129827) (lf 6644129827)) (node (lf 7449731143) (lf 1130500274902138922) (lf 7449731143) (lf 7449731143)) (lf 2105565)) (node (node (lf 1400971) (lf 1144000075715657756) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 139653010145376) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832738461) (lf 1103509465611436106) (lf 14832738461) (lf 14832738461)) (lf 3162395)) (node (node (lf 29139004465171) (lf 837764095804915756) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466515) (lf 134702523580428) (lf 1466515) (lf 1466515)) (node (lf 131407277777063) (lf 5903633724897170210836) (lf 131407277777063) (lf 131407277777063)) (lf 3375445)) (node (node (lf 1279039888305635340) (lf 1144037459110920244) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4765294659) (lf 138001058578458) (lf 4765294659) (lf 4765294659)) (node (lf 811091) (lf 828759099599880230) (lf 811091) (lf 811091)) (lf 3539327))) (node (node (node (lf 1335431) (lf 1144040758250029158) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 1117004865827848268) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933972254741) (lf 1103490772168654896) (lf 48933972254741) (lf 48933972254741)) (lf 14093884496544902398014)) (node (node (lf 7527046286980775231620) (lf 139646432870440) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 137997837049864) (lf 97318390243469) (lf 97318390243469)) (node (lf 193520556818520) (lf 828744803935240200) (lf 193520556818520) (lf 193520556818520)) (lf 3227943)) (node (node (lf 1302679) (lf 9150539918246993887276) (lf 1302679) (lf 1302679)) (node (lf 1581241) (lf 1130494775867523092) (lf 1581241) (lf 1581241)) (node (lf 1621361843598311464) (lf 8560009908611962896406) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3318163)) (node (node (lf 8117414157133615939724) (lf 9150449853951027707962) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11953940561512599404548) (lf 137999447212064) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1859795) (lf 909820588183765034) (lf 1859795) (lf 1859795)) (lf 11543085067))) (node (node (node (lf 4630683653) (lf 1144000075715117084) (lf 4630683653) (lf 4630683653)) (node (lf 11745419427) (lf 9150611997831264501844) (lf 11745419427) (lf 11745419427)) (node (lf 6375923735) (lf 134704671424600) (lf 6375923735) (lf 6375923735)) (lf 3195139)) (node (node (lf 783713206245867654) (lf 1144026463994478632) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 4228243499) (lf 1130491476527284232) (lf 4228243499) (lf 4228243499)) (node (lf 7181492323) (lf 999900281473581064) (lf 7181492323) (lf 7181492323)) (lf 3375413)) (node (node (lf 14564139157) (lf 1144008871808679980) (lf 14564139157) (lf 14564139157)) (node (lf 1126003273486385306) (lf 1130488178931875862) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1941613) (lf 8560262110191096102934) (lf 1941613) (lf 1941613)) (lf 3441003)) (node (node (lf 14966595743) (lf 1008908578226700346) (lf 14966595743) (lf 14966595743)) (node (lf 15638143113) (lf 1130500274499485732) (lf 15638143113) (lf 15638143113)) (node (lf 1040503) (lf 999910180299456586) (lf 1040503) (lf 1040503)) (lf 102261695397899))) (node (node (node (lf 1368199) (lf 9371810766343270563868) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 1144040757645852762) (lf 1400875) (lf 1400875)) (node (lf 1843417) (lf 134704670638148) (lf 1843417) (lf 1843417)) (lf 3326217)) (node (node (lf 1204243) (lf 1144039658134208552) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681342992) (lf 1103500665089097736) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1099008067021611234) (lf 7305676342096147333132) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3440961)) (node (node (lf 85232590831888008332066826) (lf 13690830900) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732696719620923834398) (lf 1103490770423824406) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 140203773452463) (lf 7969741127546529169444) (lf 140203773452463) (lf 140203773452463)) (lf 3506553)) (node (node (lf 123708011454623) (lf 954868681233039424) (lf 123708011454623) (lf 123708011454623)) (node (lf 13624688778) (lf 1130500274633703462) (lf 13624688778) (lf 13624688778)) (lf 9187586568371679461560) (lf 13690830859)))) (node (node (node (node (lf 286731) (lf 15033491552) (lf 286731) (lf 286731)) (node (lf 15235063971) (lf 9150539935839179931724) (lf 15235063971) (lf 15235063971)) (node (lf 15101173905) (lf 1103490771766001706) (lf 15101173905) (lf 15101173905)) (lf 2007229)) (node (node (lf 80999653353768227677749252) (lf 954857684640038952) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 1117018059967381604) (lf 26941055082509) (lf 26941055082509)) (node (lf 8523620447) (lf 1130525566756962392) (lf 8523620447) (lf 8523620447)) (lf 3293467)) (node (node (lf 10182981046450943836164) (lf 8412580083304722071596) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1387172460461703188) (lf 1130514566540247052) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 135805726941383) (lf 8781343814799604269076) (lf 135805726941383) (lf 135805726941383)) (lf 3490133)) (node (node (lf 88521223397517) (lf 1144039658134208564) (lf 88521223397517) (lf 88521223397517)) (node (lf 5570650179) (lf 1130514567479771162) (lf 5570650179) (lf 5570650179)) (node (lf 2023669) (lf 101166210383910) (lf 2023669) (lf 2023669)) (lf 85767946993675))) (node (node (node (lf 1597579) (lf 1138794) (lf 1597579) (lf 1597579)) (node (lf 125905692565637) (lf 9372062994310682837068) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311307530389) (lf 1130522265537675312) (lf 119311307530389) (lf 119311307530389)) (lf 1153061709118619870)) (node (node (lf 647199) (lf 102261695397928) (lf 647199) (lf 647199)) (node (lf 6936768500368374268044) (lf 138000118751274) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101321437) (lf 828752500516749320) (lf 15101321437) (lf 15101321437)) (lf 3162411)) (node (node (lf 14563860629) (lf 1116987273641672748) (lf 14563860629) (lf 14563860629)) (node (lf 1531963) (lf 134702523645972) (lf 1531963) (lf 1531963)) (node (lf 16712016101) (lf 828759098526138390) (lf 16712016101) (lf 16712016101)) (lf 3514795)) (node (node (lf 2214846491) (lf 112162668904506) (lf 2214846491) (lf 2214846491)) (node (lf 6912860231) (lf 1130512368859136032) (lf 6912860231) (lf 6912860231)) (node (lf 991349) (lf 972878686393663536) (lf 991349) (lf 991349)) (lf 105557411659787))) (node (node (node (lf 11074084997) (lf 774704904928591900) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 1117009263874359380) (lf 26940786663461) (lf 26940786663461)) (node (lf 1777753) (lf 16442228798) (lf 1777753) (lf 1777753)) (lf 3285391)) (node (node (lf 3288473613) (lf 116555346772008) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 1130496974085505032) (lf 7449600047) (lf 7449600047)) (node (lf 15369789603) (lf 6272568601973985820684) (lf 15369789603) (lf 15369789603)) (lf 3506485)) (node (node (lf 972865490509791368) (lf 1035930175722176564) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12685107373) (lf 1130493676490096662) (lf 12685107373) (lf 12685107373)) (node (lf 7315693645) (lf 7453250302382673575962) (lf 7315693645) (lf 7315693645)) (lf 3285391)) (node (node (lf 999887088878043286) (lf 125356808634426) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 58829174317131) (lf 134701180813348) (lf 58829174317131) (lf 58829174317131)) (node (lf 2040055) (lf 1044957171689521246) (lf 2040055) (lf 2040055)) (lf 1116994971498381370))) (node (node (node (lf 1188959098322862084) (lf 9150503880653881835548) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90068884478223274941366282) (lf 16643981402) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 52232909840411) (lf 134706147213380) (lf 52232909840411) (lf 52232909840411)) (lf 3260685)) (node (node (lf 5570224147) (lf 139646433312808) (lf 5570224147) (lf 5570224147)) (node (lf 864788446912544912) (lf 1103512759717183496) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1099008067021611172) (lf 7453277316283856453644) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3178821)) (node (node (lf 102814874558611) (lf 116555346772020) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926223028272) (lf 1130522263792844822) (lf 175926223028272) (lf 175926223028272)) (node (lf 17047609518) (lf 7969786163542802956324) (lf 17047609518) (lf 17047609518)) (lf 3375485)) (node (node (lf 106113677893777) (lf 12885639232) (lf 106113677893777) (lf 106113677893777)) (node (lf 12249124496039062568972) (lf 137999849865254) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1007707) (lf 14227767303)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144037459110920203) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 1008918473831350348) (lf 15235113123) (lf 15235113123)) (node (lf 696403) (lf 1130525563669954602) (lf 696403) (lf 696403)) (lf 9445858999802391134396)) (node (node (lf 95118293049477) (lf 1116987273641295912) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068532859376786292772) (lf 15435907174) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 140202833862815) (lf 1130534362850115672) (lf 140202833862815) (lf 140202833862815)) (lf 3490077)) (node (node (lf 10537312389) (lf 7822338316140471222316) (lf 10537312389) (lf 10537312389)) (node (lf 12416508055) (lf 1103464382010146836) (lf 12416508055) (lf 12416508055)) (node (lf 9076870068535266394278) (lf 972878684514615316) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277145)) (node (node (lf 88521223348365) (lf 136347495776308) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235342531) (lf 1130531060154433562) (lf 15235342531) (lf 15235342531)) (node (lf 2007219) (lf 999900283486847014) (lf 2007219) (lf 2007219)) (lf 10470121500))) (node (node (node (lf 7158066364012550996100) (lf 16644137080) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 14227816532) (lf 125355399856260) (lf 125355399856260)) (node (lf 1098999269653364884) (lf 1130531061630828592) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17249067233)) (node (node (lf 1187975) (lf 105559156588584) (lf 1187975) (lf 1187975)) (node (lf 8707709974640019669132) (lf 138004682154094) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101321377) (lf 828753600028393480) (lf 15101321377) (lf 15101321377)) (lf 3309867)) (node (node (lf 12416376969) (lf 9371954890327439704108) (lf 12416376969) (lf 12416376969)) (node (lf 32439015923739) (lf 134700107071508) (lf 32439015923739) (lf 32439015923739)) (node (lf 59930564976683) (lf 8560081966206000955414) (lf 59930564976683) (lf 59930564976683)) (lf 3457381)) (node (node (lf 2080595991) (lf 116560715481146) (lf 2080595991) (lf 2080595991)) (node (lf 1777863) (lf 1130525562998865952) (lf 1777863) (lf 1777863)) (node (lf 2040053) (lf 8781541988576371720240) (lf 2040053) (lf 2040053)) (lf 425995))) (node (node (node (lf 738671712145571973) (lf 1116978477548339228) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 57727649128487) (lf 1035951066443415642) (lf 57727649128487) (lf 57727649128487)) (node (lf 66526963769429) (lf 138002265882686) (lf 66526963769429) (lf 66526963769429)) (lf 3449251)) (node (node (lf 9731940489) (lf 7114276904) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 138001058430984) (lf 11745452199) (lf 11745452199)) (node (lf 55531981545509) (lf 7453178237092054122508) (lf 55531981545509) (lf 55531981545509)) (lf 3522875)) (node (node (lf 972878685320413320) (lf 1035933474257109044) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12684992669) (lf 1103478675795738646) (lf 12684992669) (lf 12684992669)) (node (lf 15906676909) (lf 8191102054232423186464) (lf 15906676909) (lf 15906676909)) (lf 3391859)) (node (node (lf 10625612834976808796176) (lf 12483117114) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 58829979607107) (lf 1103500666968145956) (lf 58829979607107) (lf 58829979607107)) (node (lf 2039929) (lf 1071965570347876420) (lf 2039929) (lf 2039929)) (lf 105560230330375))) (node (node (node (lf 1187977) (lf 85769021243420) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 125359358771296) (lf 102815948431523) (lf 102815948431523)) (node (lf 12765696389844702937114) (lf 1103503967784779846) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3260687)) (node (node (lf 10403094675) (lf 864785690750517292) (lf 10403094675) (lf 10403094675)) (node (lf 105564995960976) (lf 1130488178260787212) (lf 105564995960976) (lf 105564995960976)) (node (lf 57731273252903) (lf 909804095509348364) (lf 57731273252903) (lf 57731273252903)) (lf 3211591)) (node (node (lf 837755303000948874) (lf 123151745499188) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 106115288670369) (lf 1130531059885998102) (lf 106115288670369) (lf 106115288670369)) (node (lf 958547) (lf 999900283352629284) (lf 958547) (lf 958547)) (lf 3473789)) (node (node (lf 15101075617) (lf 1026926275271098432) (lf 15101075617) (lf 15101075617)) (node (lf 130305886871693) (lf 1130512369261789222) (lf 130305886871693) (lf 130305886871693)) (lf 1007725) (lf 1117009265149542484)))) (node (node (node (node (lf 1335429) (lf 15436144742) (lf 1335429) (lf 1335429)) (node (lf 55528088969251) (lf 125358016593996) (lf 55528088969251) (lf 55528088969251)) (node (lf 14295916691) (lf 134702523875376) (lf 14295916691) (lf 14295916691)) (lf 69826975096895)) (node (node (lf 6346382602072256233604) (lf 6040223784) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 16643981418) (lf 97318390292645) (lf 97318390292645)) (node (lf 139653010940062) (lf 1130534363252768862) (lf 139653010940062) (lf 139653010940062)) (lf 3244321)) (node (node (lf 954848892909928580) (lf 112161729380396) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135252279705750) (lf 1130491477332590612) (lf 135252279705750) (lf 135252279705750)) (node (lf 66527500755045) (lf 8781695095570539806740) (lf 66527500755045) (lf 66527500755045)) (lf 3473755)) (node (node (lf 121506572181645) (lf 1144050653250650164) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042021443) (lf 1130494776672829472) (lf 55531042021443) (lf 55531042021443)) (node (lf 2023603) (lf 8191327237512327004198) (lf 2023603) (lf 2023603)) (lf 327691))) (node (node (node (lf 4630585349) (lf 918820090991149084) (lf 4630585349) (lf 4630585349)) (node (lf 10846892702916925472774) (lf 123159530176596) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5973270551) (lf 16443179076) (lf 5973270551) (lf 5973270551)) (lf 17248821441)) (node (node (lf 1433739) (lf 1116998268757737512) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 1103464381204840456) (lf 3288719399) (lf 3288719399)) (node (lf 9445746397716005191840) (lf 7969786148149640167432) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3522861)) (node (node (lf 12416458901) (lf 9371972904725949218860) (lf 12416458901) (lf 12416458901)) (node (lf 11585104749883086422042) (lf 1103509461987557396) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 109412288176133265261609034) (lf 972859988790198294) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3457383)) (node (node (lf 6375596055) (lf 1035930175722438714) (lf 6375596055) (lf 6375596055)) (node (lf 15637995657) (lf 1130494776941264932) (lf 15637995657) (lf 15637995657)) (node (lf 8523817079) (lf 122058139484228) (lf 8523817079) (lf 8523817079)) (lf 102263641817146))) (node (node (node (lf 319495) (lf 102265050841116) (lf 319495) (lf 319495)) (node (lf 57727112224777) (lf 125351439925338) (lf 57727112224777) (lf 57727112224777)) (node (lf 16711885013) (lf 134705744511038) (lf 16711885013) (lf 16711885013)) (lf 3211529)) (node (node (lf 1187977) (lf 15033172008) (lf 1187977) (lf 1187977)) (node (lf 35737416605737) (lf 137997836648456) (lf 35737416605737) (lf 35737416605737)) (node (lf 107598678076773038304280644) (lf 8781388846397831544844) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309887)) (node (node (lf 50031738724379) (lf 1144019866924613684) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956079) (lf 134700241240086) (lf 69823350956079) (lf 69823350956079)) (node (lf 69826438324327) (lf 8781541979780278698016) (lf 69826438324327) (lf 69826438324327)) (lf 3408249)) (node (node (lf 106113677910173) (lf 139650460008506) (lf 106113677910173) (lf 106113677910173)) (node (lf 99740291233317385788735498) (lf 1103512761596231716) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1693419988264583256) (lf 8781650089261079969866) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1116998270033264704))) (node (node (node (lf 352267) (lf 9150611967044938924060) (lf 352267) (lf 352267)) (node (lf 837765199746654346) (lf 9371981940512506298464) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 15101305037) (lf 1103512763877933126) (lf 15101305037) (lf 15101305037)) (lf 3162391)) (node (node (lf 12013756563) (lf 11543150636) (lf 12013756563) (lf 12013756563)) (node (lf 3557187619) (lf 1130496974353940492) (lf 3557187619) (lf 3557187619)) (node (lf 108203214782563847118798886) (lf 8781559983183671934988) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162443)) (node (node (lf 18143888236557) (lf 139646433181748) (lf 18143888236557) (lf 18143888236557)) (node (lf 1153027620096901280) (lf 1130494776270176282) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 974899) (lf 8781623046772594769956) (lf 974899) (lf 974899)) (lf 3383707)) (node (node (lf 2617548835) (lf 12885770304) (lf 2617548835) (lf 2617548835)) (node (lf 5302214727) (lf 1103509463195516966) (lf 5302214727) (lf 5302214727)) (lf 2056413) (lf 9329000538))))) (node (node (node (node (node (lf 286725) (lf 139646433181707) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 9372062987713613070400) (lf 11208532131) (lf 11208532131)) (node (lf 7449862223) (lf 138001058709546) (lf 7449862223) (lf 7449862223)) (lf 2105533)) (node (node (lf 1663115) (lf 136349911810076) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 9372063005305799114848) (lf 26941055131661) (lf 26941055131661)) (node (lf 1826911) (lf 1130531063375659082) (lf 1826911) (lf 1826911)) (lf 3195163)) (node (node (lf 46732801122323) (lf 102266124582956) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824099) (lf 137998105034764) (lf 12550824099) (lf 12550824099)) (node (lf 131407143526599) (lf 6493929535256949604372) (lf 131407143526599) (lf 131407143526599)) (lf 3391829)) (node (node (lf 1279038238836817932) (lf 125351439925300) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5033730115) (lf 137999044558874) (lf 5033730115) (lf 5033730115)) (node (lf 811059) (lf 7969786164642314584102) (lf 811059) (lf 811059)) (lf 136348502523915))) (node (node (node (lf 1597575) (lf 1144040757645852683) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 1144026463994724428) (lf 55528894341157) (lf 55528894341157)) (node (lf 12544308436063486623812) (lf 1130512369932877872) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 141304358887647)) (node (node (lf 385041) (lf 954865381221548072) (lf 385041) (lf 385041)) (node (lf 130304007577765) (lf 137998105485324) (lf 130304007577765) (lf 130304007577765)) (node (lf 1585320401457315872) (lf 7969714090555602108424) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3260711)) (node (node (lf 10805764245) (lf 9371900847131911159852) (lf 10805764245) (lf 10805764245)) (node (lf 16711688377) (lf 1130496974890811412) (lf 16711688377) (lf 16711688377)) (node (lf 136904835916005) (lf 828752501456273430) (lf 136904835916005) (lf 136904835916005)) (lf 3408225)) (node (node (lf 8117414155484147122316) (lf 9371810782835944980538) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953940565910645915652) (lf 134700912377888) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1859763) (lf 7969903260431649685546) (lf 1859763) (lf 1859763)) (lf 11543863340))) (node (node (node (lf 4630814725) (lf 6862963500321660567580) (lf 4630814725) (lf 4630814725)) (node (lf 15503515811) (lf 126458065109076) (lf 15503515811) (lf 15503515811)) (node (lf 7986733079) (lf 134705745166440) (lf 7986733079) (lf 7986733079)) (lf 3227907)) (node (node (lf 1187857) (lf 116554273030184) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 1103472077786349576) (lf 7449468971) (lf 7449468971)) (node (lf 6913024067) (lf 1044936277747367944) (lf 6913024067) (lf 6913024067)) (lf 3391797)) (node (node (lf 12416458889) (lf 136350985551916) (lf 12416458889) (lf 12416458889)) (node (lf 9224218816401005428890) (lf 1103469879702585366) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7315742821) (lf 8781623039076013375510) (lf 7315742821) (lf 7315742821)) (lf 3457387)) (node (node (lf 10671579287) (lf 123157785346106) (lf 10671579287) (lf 10671579287)) (node (lf 127557845958792) (lf 134702523777060) (lf 127557845958792) (lf 127557845958792)) (node (lf 974951) (lf 999917876880851032) (lf 974951) (lf 974951)) (lf 102263910383674))) (node (node (node (lf 1630343) (lf 7822338307344378200092) (lf 1630343) (lf 1630343)) (node (lf 58827026571307) (lf 868442) (lf 58827026571307) (lf 58827026571307)) (node (lf 16711950553) (lf 134705073340484) (lf 16711950553) (lf 16711950553)) (lf 3178765)) (node (node (lf 1543675923) (lf 15435874344) (lf 1543675923) (lf 1543675923)) (node (lf 11215908654132681310224) (lf 1103503963624030216) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9003074085041039229092) (lf 7453250294686092181516) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3506497)) (node (node (lf 85232590957989897477251082) (lf 1117004865827602484) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11732696719070832476190) (lf 1130512368188047382) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 17047609574) (lf 8560036937906308562980) (lf 17047609574) (lf 17047609574)) (lf 3539321)) (node (node (lf 10805813393) (lf 116561118134336) (lf 10805813393) (lf 10805813393)) (node (lf 1679437) (lf 134702523793446) (lf 1679437) (lf 1679437)) (lf 2056315) (lf 13691347020)))) (node (node (node (node (lf 286739) (lf 15033171979) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 112157300310092) (lf 11476983971) (lf 11476983971)) (node (lf 1843345) (lf 1130512369530224682) (lf 1843345) (lf 1843345)) (lf 1941725)) (node (node (lf 81000833945388945089052676) (lf 1008900880973791272) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926672416781) (lf 1144039658134257764) (lf 59926672416781) (lf 59926672416781)) (node (lf 8523604059) (lf 1103509466550960216) (lf 8523604059) (lf 8523604059)) (lf 3375389)) (node (node (lf 10537312403) (lf 864785693569187884) (lf 10537312403) (lf 10537312403)) (node (lf 1387172460461588500) (lf 1130525561656688652) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 135805726941351) (lf 7969732111551181389844) (lf 135805726941351) (lf 135805726941351)) (lf 3539285)) (node (node (lf 86322065875085) (lf 15435874356) (lf 86322065875085) (lf 86322065875085)) (node (lf 6644392003) (lf 1130522264061280282) (lf 6644392003) (lf 6644392003)) (node (lf 2056437) (lf 891813892429758502) (lf 2056437) (lf 2056437)) (lf 1008892084880637963))) (node (node (node (lf 1335443) (lf 136348770959466) (lf 1335443) (lf 1335443)) (node (lf 94569074278532) (lf 1008922871206723668) (lf 94569074278532) (lf 94569074278532)) (node (lf 1098999269854716114) (lf 1103503966308384816) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1153061709118554334)) (node (node (lf 647215) (lf 12482723880) (lf 647215) (lf 647215)) (node (lf 8707709976289488486564) (lf 138000521404464) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15101321433) (lf 7969732104954111623176) (lf 15101321433) (lf 15101321433)) (lf 3195179)) (node (node (lf 10805764233) (lf 1144008871808548908) (lf 10805764233) (lf 10805764233)) (node (lf 34638576115755) (lf 138001058529300) (lf 34638576115755) (lf 34638576115755)) (node (lf 136355080093924) (lf 792716002353086486) (lf 136355080093924) (lf 136355080093924)) (lf 3375461)) (node (node (lf 2214846487) (lf 9150503897146556252218) (lf 2214846487) (lf 2214846487)) (node (lf 12027736546106338197510) (lf 1130514567882424352) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 958565) (lf 999900284157935664) (lf 958565) (lf 958565)) (lf 6040223755))) (node (node (node (lf 10000375941) (lf 94568469331996) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 1144030862041235540) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510288981) (lf 16844881982) (lf 6510288981) (lf 6510288981)) (lf 3293443)) (node (node (lf 2214731785) (lf 14227767336) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 1103478674856214536) (lf 11879702699) (lf 11879702699)) (node (lf 15504007363) (lf 7453160222693544607756) (lf 15504007363) (lf 15504007363)) (lf 3522869)) (node (node (lf 972878685320429716) (lf 102261695397940) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12685107357) (lf 1103473178237517846) (lf 12685107357) (lf 12685107357)) (node (lf 7315693613) (lf 972878684917268506) (lf 7315693613) (lf 7315693613)) (lf 3309935)) (node (node (lf 1318945) (lf 1035930175990972474) (lf 1318945) (lf 1318945)) (node (lf 50032947060803) (lf 1103490771363348516) (lf 50032947060803) (lf 50032947060803)) (node (lf 17114783975) (lf 1071978769453793374) (lf 17114783975) (lf 17114783975)) (lf 1144016568994218042))) (node (node (node (lf 9740061023700435124228) (lf 116558702215196) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90068884532267570048622602) (lf 17046683738) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 50033349713947) (lf 138004682096708) (lf 50033349713947) (lf 50033349713947)) (lf 3162383)) (node (node (lf 3422773267) (lf 16643981352) (lf 3422773267) (lf 3422773267)) (node (lf 105564995961004) (lf 1130534357481406472) (lf 105564995961004) (lf 105564995961004)) (node (lf 1892455) (lf 8560081960708442816524) (lf 1892455) (lf 1892455)) (lf 3195205)) (node (node (lf 6862900449933387776138) (lf 14227767348) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926223028256) (lf 1103503964563554326) (lf 175926223028256) (lf 175926223028256)) (node (lf 139654017630382) (lf 8560081973902582349860) (lf 139654017630382) (lf 139654017630382)) (lf 3391869)) (node (node (lf 123705863938193) (lf 1116998268757950528) (lf 123705863938193) (lf 123705863938193)) (node (lf 14832738507) (lf 134701315031078) (lf 14832738507) (lf 14832738507)) (lf 1007675) (lf 14227767307)))) (node (node (node (node (lf 1106053) (lf 15301927012) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 123158993305676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107603027) (lf 1103509463463952426) (lf 6107603027) (lf 6107603027)) (lf 2089087)) (node (node (lf 112710479093893) (lf 1144008871808172072) (lf 112710479093893) (lf 112710479093893)) (node (lf 11068532859376786292748) (lf 136354877866086) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 17047486687) (lf 1103509466953613406) (lf 17047486687) (lf 17047486687)) (lf 3522845)) (node (node (lf 14295474325) (lf 8265060173910305767468) (lf 14295474325) (lf 14295474325)) (node (lf 16577405095) (lf 1130485979774369812) (lf 16577405095) (lf 16577405095)) (node (lf 9076843046387410583718) (lf 8781541973183208931348) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359067)) (node (node (lf 103914654638221) (lf 139646433312820) (lf 103914654638221) (lf 103914654638221)) (node (lf 14161633475) (lf 1130534358689366042) (lf 14161633475) (lf 14161633475)) (node (lf 2056439) (lf 1044936279760633894) (lf 2056439) (lf 2056439)) (lf 1116978478555529244))) (node (node (node (lf 872488965) (lf 17046757502) (lf 872488965) (lf 872488965)) (node (lf 125355869642884) (lf 1117009263874228308) (lf 125355869642884) (lf 125355869642884)) (node (lf 1098999269854716052) (lf 1103512762401538096) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 17249067201)) (node (node (lf 1302673) (lf 1008911876090232872) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488437388) (lf 1130480481410842632) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101304993) (lf 7969741112153366380552) (lf 15101304993) (lf 15101304993)) (lf 3391789)) (node (node (lf 14563860617) (lf 1026915280154820652) (lf 14563860617) (lf 14563860617)) (node (lf 11585104751532957909034) (lf 1130512368053829652) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 61030076801099) (lf 8781442895090918227990) (lf 61030076801099) (lf 61030076801099)) (lf 3506533)) (node (node (lf 4228112411) (lf 9371900854828492554298) (lf 4228112411) (lf 4228112411)) (node (lf 1908935) (lf 1103509462792863776) (lf 1908935) (lf 1908935)) (node (lf 2007269) (lf 8781623053369664536624) (lf 2007269) (lf 2007269)) (lf 1138740))) (node (node (node (lf 1105927) (lf 7527109337371195686940) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 123152416637018) (lf 57727112241161) (lf 57727112241161)) (node (lf 1549304248956297300) (lf 134704670638142) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3514795)) (node (node (lf 11879456909) (lf 737320) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 134699301715976) (lf 16040452267) (lf 16040452267)) (node (lf 59930430971973) (lf 8191048000041778364428) (lf 59930430971973) (lf 59930430971973)) (lf 3162431)) (node (node (lf 1269787) (lf 105560230330420) (lf 1269787) (lf 1269787)) (node (lf 35738356244527) (lf 1130500273559961622) (lf 35738356244527) (lf 35738356244527)) (node (lf 15906480301) (lf 7453250305681208459296) (lf 15906480301) (lf 15906480301)) (lf 3424627)) (node (node (lf 10625756950164884652048) (lf 1116994970223198266) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 99739700883462732043010058) (lf 1130525563267301412) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528440295513) (lf 1071984262045827140) (lf 66528440295513) (lf 66528440295513)) (lf 12885426187))) (node (node (node (lf 1138699) (lf 10469720092) (lf 1138699) (lf 1138699)) (node (lf 102816082649251) (lf 9150612004428334268512) (lf 102816082649251) (lf 102816082649251)) (node (lf 12765696388194831515674) (lf 1130525565549002822) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293455)) (node (node (lf 12013707411) (lf 918828887084269612) (lf 12013707411) (lf 12013707411)) (node (lf 105564995944592) (lf 1130491476795719692) (lf 105564995944592) (lf 105564995944592)) (node (lf 56631493189671) (lf 7453376395475658784780) (lf 56631493189671) (lf 56631493189671)) (lf 3227975)) (node (node (lf 837756402512576650) (lf 7114276916) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 141300197630113) (lf 1130534358420930582) (lf 141300197630113) (lf 141300197630113)) (node (lf 1007735) (lf 1044936279626416164) (lf 1007735) (lf 1007735)) (lf 3506557)) (node (node (lf 123708011454609) (lf 125357211287616) (lf 123708011454609) (lf 123708011454609)) (node (lf 14832738445) (lf 1130514568285077542) (lf 14832738445) (lf 14832738445)) (lf 208915397509228) (lf 123151745499147)))) (node (node (node (node (lf 1597573) (lf 15435874315) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 126457528238156) (lf 29140078370853) (lf 29140078370853)) (node (lf 116562394103954) (lf 138001058758704) (lf 116562394103954) (lf 116562394103954)) (lf 69826438225983)) (node (node (lf 7526974222789667537028) (lf 123151745187880) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292621) (lf 17046683754) (lf 97318390292621) (lf 97318390292621)) (node (lf 17047478430) (lf 1071984262515638376) (lf 17047478430) (lf 17047478430)) (lf 3277089)) (node (node (lf 1237015) (lf 9150503889449974857772) (lf 1237015) (lf 1237015)) (node (lf 1107986675349635222) (lf 1103472078591655956) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 57731273498665) (lf 720658408315027478) (lf 57731273498665) (lf 57731273498665)) (lf 3490139)) (node (node (lf 6936696433977169445004) (lf 864793389076840506) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 55531042086981) (lf 1130496975696117792) (lf 55531042086981) (lf 55531042086981)) (node (lf 2056419) (lf 7453277332776530870314) (lf 2056419) (lf 2056419)) (lf 1138728))) (node (node (node (lf 1409392645) (lf 85767947091996) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 9150593983432754987092) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6376022087) (lf 134703463465030) (lf 6376022087) (lf 6376022087)) (lf 1157564758855778496)) (node (node (lf 1302663) (lf 954875276826345512) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 1130485978969063432) (lf 4228259887) (lf 4228259887)) (node (lf 1859683) (lf 8560081958509419560968) (lf 1859683) (lf 1859683)) (lf 3178801)) (node (node (lf 14563942549) (lf 126455380754476) (lf 14563942549) (lf 14563942549)) (node (lf 102816351084699) (lf 1130531059751780372) (lf 102816351084699) (lf 102816351084699)) (node (lf 109412288176133265261609002) (lf 1044917583901868054) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3211625)) (node (node (lf 6375858207) (lf 102261695660090) (lf 6375858207) (lf 6375858207)) (node (lf 1908953) (lf 1130496975964553252) (lf 1908953) (lf 1908953)) (node (lf 8121147495) (lf 972886383511928902) (lf 8121147495) (lf 8121147495)) (lf 102260621656075))) (node (node (node (lf 581639) (lf 9150422815860589019164) (lf 581639) (lf 581639)) (node (lf 57727649128457) (lf 15301640282) (lf 57727649128457) (lf 57727649128457)) (node (lf 1777877) (lf 138004279394366) (lf 1777877) (lf 1777877)) (lf 3227913)) (node (node (lf 11879587985) (lf 1117015860944044072) (lf 11879587985) (lf 11879587985)) (node (lf 35737416572945) (lf 1103490769484300296) (lf 35737416572945) (lf 35737416572945)) (node (lf 107598678076773038304280612) (lf 828753600296828940) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3350935)) (node (node (lf 50031738740763) (lf 954875276826345524) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956063) (lf 137998776123414) (lf 69823350956063) (lf 69823350956063)) (node (lf 61030076833871) (lf 8781623044573571514400) (lf 61030076833871) (lf 61030076833871)) (lf 3424633)) (node (node (lf 123705863954589) (lf 9372062984415078187066) (lf 123705863954589) (lf 123705863954589)) (node (lf 112163810721930) (lf 1130534359360454692) (lf 112163810721930) (lf 112163810721930)) (node (lf 1693419988130267224) (lf 8781695125257353756746) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 1144019867529101376))) (node (node (node (lf 614411) (lf 1035913683316555804) (lf 614411) (lf 614411)) (node (lf 837764100167843978) (lf 15033253984) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15101304989) (lf 1130534361642156102) (lf 15101304989) (lf 15101304989)) (lf 3227927)) (node (node (lf 14161240211) (lf 1116987273641361452) (lf 14161240211) (lf 14161240211)) (node (lf 3557187603) (lf 1103478675124649996) (lf 3557187603) (lf 3557187603)) (node (lf 108203214755541699262988326) (lf 8781623033578455236620) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3195211)) (node (node (lf 15944730714125) (lf 123152416636980) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620096835744) (lf 1130496975293464602) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1007715) (lf 8781650068370359042084) (lf 1007715) (lf 1007715)) (lf 3408255)) (node (node (lf 2885984291) (lf 1116998268758081600) (lf 2885984291) (lf 2885984291)) (node (lf 6375989323) (lf 1130531060959739942) (lf 6375989323) (lf 6375989323)) (lf 2056381) (lf 737291))))) (node (node (node (node (node (lf 548869) (lf 139647305891930) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 954875278302806092) (lf 11476967587) (lf 11476967587)) (node (lf 1843405) (lf 138000118300714) (lf 1843405) (lf 1843405)) (lf 2007277)) (node (node (lf 1155085) (lf 139648446742556) (lf 1155085) (lf 1155085)) (node (lf 59926672416811) (lf 126459138850916) (lf 59926672416811) (lf 59926672416811)) (node (lf 6510338139) (lf 1130534361910591562) (lf 6510338139) (lf 6510338139)) (lf 3244315)) (node (node (lf 46732801187861) (lf 9150422824656682041388) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824083) (lf 134699570200588) (lf 12550824083) (lf 12550824083)) (node (lf 131407143526567) (lf 675621312126959636) (lf 131407143526567) (lf 131407143526567)) (lf 3424597)) (node (node (lf 1279039888305586188) (lf 15301640244) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5033746499) (lf 137999044608026) (lf 5033746499) (lf 5033746499)) (node (lf 679987) (lf 8560081975002093977638) (lf 679987) (lf 679987)) (lf 85765396856843))) (node (node (node (lf 1204363) (lf 1106026) (lf 1204363) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 136353133035596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12544308436063486623764) (lf 1130514568956166192) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 9445881521099734106334)) (node (node (lf 253963) (lf 102260621656104) (lf 253963) (lf 253963)) (node (lf 130304007577741) (lf 137999716098084) (lf 130304007577741) (lf 130304007577741)) (node (lf 193520556818464) (lf 6125057697579801018376) (lf 193520556818464) (lf 193520556818464)) (lf 3309863)) (node (node (lf 10134659209) (lf 94565114265644) (lf 10134659209) (lf 10134659209)) (node (lf 2039993) (lf 1103478675661520916) (lf 2039993) (lf 2039993)) (node (lf 15638257893) (lf 828753600967917590) (lf 15638257893) (lf 15638257893)) (lf 3440993)) (node (node (lf 8117414157133615890572) (lf 918836584605384762) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630279) (lf 137999447261216) (lf 1630279) (lf 1630279)) (node (lf 1728691) (lf 8781623050071129653290) (lf 1728691) (lf 1728691)) (lf 1116987274916986924))) (node (node (node (lf 9463472261) (lf 7822194192156302082076) (lf 9463472261) (lf 9463472261)) (node (lf 15503581351) (lf 9150621005030519259220) (lf 15503581351) (lf 15503581351)) (node (lf 12618104422856315781190) (lf 134706147819630) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 3252619)) (node (node (lf 1140957193) (lf 1008922871206674472) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 1103473177297993736) (lf 4228243495) (lf 4228243495)) (node (lf 15504023779) (lf 1071957875511640072) (lf 15504023779) (lf 15504023779)) (lf 3424565)) (node (node (lf 14564139169) (lf 139649520484396) (lf 14564139169) (lf 14564139169)) (node (lf 1126002723126591642) (lf 1130491477466808342) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7315742797) (lf 828753601236353050) (lf 7315742797) (lf 7315742797)) (lf 3506539)) (node (node (lf 14966579355) (lf 9371954898024021098554) (lf 14966579355) (lf 14966579355)) (node (lf 1663051) (lf 138001058660388) (lf 1663051) (lf 1663051)) (node (lf 17114800375) (lf 1044953873154637912) (lf 17114800375) (lf 17114800375)) (lf 12482723851))) (node (node (node (lf 1122313) (lf 918820093004709916) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 136347495776346) (lf 58827831877675) (lf 58827831877675)) (node (lf 2040025) (lf 138003608223812) (lf 2040025) (lf 2040025)) (lf 3195149)) (node (node (lf 1812111379) (lf 1144040757645852712) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 1130525561388253192) (lf 106114751783085) (lf 106114751783085)) (node (lf 1099005867797004452) (lf 8191120057635816423436) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3522881)) (node (node (lf 85232590957989897410068490) (lf 116554273030196) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 1130514567211335702) (lf 1581121) (lf 1581121)) (node (lf 139654017630382) (lf 8560054952304818077732) (lf 139654017630382) (lf 139654017630382)) (lf 3187075)) (node (node (lf 12953329821) (lf 9150539929242110165056) (lf 12953329821) (lf 12953329821)) (node (lf 42336231399437) (lf 138001058676774) (lf 42336231399437) (lf 42336231399437)) (lf 1040507) (lf 1117004867103031372)))) (node (node (node (node (lf 548883) (lf 15033524320) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 13690945612) (lf 12013854883) (lf 12013854883)) (node (lf 15034056848) (lf 1130514568553513002) (lf 15034056848) (lf 15034056848)) (lf 1941693)) (node (node (lf 81000834017446539126980612) (lf 94565113888808) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 136354743648356) (lf 59926403915789) (lf 59926403915789)) (node (lf 69825364451407) (lf 1044953869060997208) (lf 69825364451407) (lf 69825364451407)) (lf 3391773)) (node (node (lf 14295408787) (lf 105564659515436) (lf 14295408787) (lf 14295408787)) (node (lf 12416606375) (lf 1103509461450686476) (lf 12416606375) (lf 12416606375)) (node (lf 131407143297191) (lf 828753600833699860) (lf 131407143297191) (lf 131407143297191)) (lf 3424599)) (node (node (lf 103914386186381) (lf 1117019159478976564) (lf 103914386186381) (lf 103914386186381)) (node (lf 13624729795) (lf 1130525562596212762) (lf 13624729795) (lf 13624729795)) (node (lf 2007267) (lf 909828290939273254) (lf 2007267) (lf 2007267)) (lf 10469212167))) (node (node (node (lf 1597587) (lf 16644104312) (lf 1597587) (lf 1597587)) (node (lf 125355869642914) (lf 1026937269984641108) (lf 125355869642914) (lf 125355869642914)) (node (lf 9003002018649834406036) (lf 1130525564072607792) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1148555360443678942)) (node (node (lf 81605370723245044590002182) (lf 1116994970222805032) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707655931444491223180) (lf 16845283390) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123710025179297) (lf 8560027915313891016712) (lf 123710025179297) (lf 123710025179297)) (lf 3244331)) (node (node (lf 12416458903) (lf 1008900881645305900) (lf 12416458903) (lf 12416458903)) (node (lf 34638576115739) (lf 134700107022356) (lf 34638576115739) (lf 34638576115739)) (node (lf 61030211084363) (lf 7305703369191469744150) (lf 61030211084363) (lf 61030211084363)) (lf 3391845)) (node (node (lf 4228128799) (lf 954865381624414266) (lf 4228128799) (lf 4228128799)) (node (lf 15503777987) (lf 1103500666699710496) (lf 15503777987) (lf 15503777987)) (node (lf 958549) (lf 1044936280431722544) (lf 958549) (lf 958549)) (lf 125351036878859))) (node (node (node (lf 11074117765) (lf 85769020932124) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 136353669906516) (lf 57727112241189) (lf 57727112241189)) (node (lf 8120901717) (lf 134703462531134) (lf 8120901717) (lf 8120901717)) (lf 3318163)) (node (node (lf 3288473609) (lf 1117009263874179112) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 1130500272620437512) (lf 11879702695) (lf 11879702695)) (node (lf 15504007331) (lf 6272586616372495335436) (lf 15504007331) (lf 15504007331)) (lf 3359035)) (node (node (lf 972878684649324680) (lf 12482723892) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953559213) (lf 1130494776001740822) (lf 12953559213) (lf 12953559213)) (node (lf 7315497005) (lf 7969732118148251156512) (lf 7315497005) (lf 7315497005)) (lf 3482023)) (node (node (lf 53330676293661) (lf 126456320278586) (lf 53330676293661) (lf 53330676293661)) (node (lf 58829979623499) (lf 1130512369127571492) (lf 58829979623499) (lf 58829979623499)) (node (lf 2089207) (lf 1071965570347876414) (lf 2089207) (lf 2089207)) (lf 1144016569262653498))) (node (node (node (lf 1188972292462395396) (lf 1026906483659063324) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 90068884532267569981440010) (lf 1144050653250650202) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12765696389844703002698) (lf 1130514570432561222) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3211535)) (node (node (lf 5570256915) (lf 17046683688) (lf 5570256915) (lf 5570256915)) (node (lf 97318457409680) (lf 1130484879725854732) (lf 97318457409680) (lf 97318457409680)) (node (lf 61029942616135) (lf 8781442889593360089100) (lf 61029942616135) (lf 61029942616135)) (lf 3227973)) (node (node (lf 711654513434574986) (lf 1117009263874179124) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 175926222913568) (lf 1130525562327777302) (lf 175926222913568) (lf 175926222913568)) (node (lf 139654017630382) (lf 8781442902787499622436) (lf 139654017630382) (lf 139654017630382)) (lf 3416479)) (node (node (lf 123708011454621) (lf 1144019866924826688) (lf 123708011454621) (lf 123708011454621)) (node (lf 15906480331) (lf 137999849914406) (lf 15906480331) (lf 15906480331)) (lf 2089211) (lf 14228217940)))) (node (node (node (node (lf 1138821) (lf 15301640203) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 9150593979034708475980) (lf 1351717) (lf 1351717)) (node (lf 745555) (lf 1130531061228175402) (lf 745555) (lf 745555)) (lf 69826975227999)) (node (node (lf 112711552835717) (lf 105557411659816) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068532857727317475340) (lf 139653412798566) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15034212510) (lf 1130531064717836382) (lf 15034212510) (lf 15034212510)) (lf 3178785)) (node (node (lf 14295408773) (lf 8412634126500250615852) (lf 14295408773) (lf 14295408773)) (node (lf 101167016493206) (lf 1130488178797658132) (lf 101167016493206) (lf 101167016493206)) (node (lf 9076870067985174806694) (lf 8781559987581718446100) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391835)) (node (node (lf 121506840682637) (lf 16643981364) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235375299) (lf 1130493677161185312) (lf 15235375299) (lf 15235375299)) (node (lf 2023651) (lf 1071957877524906022) (lf 2023651) (lf 2023651)) (lf 1116978478823964700))) (node (node (node (lf 1409359877) (lf 17046683659) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 8412724220483030745172) (lf 1368103) (lf 1368103)) (node (lf 6376071239) (lf 1130534360165761072) (lf 6376071239) (lf 6376071239)) (lf 17249018081)) (node (node (lf 1433745) (lf 105560230330408) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 1103463281693196296) (lf 1433647) (lf 1433647)) (node (lf 15101272225) (lf 8560036922513145774088) (lf 15101272225) (lf 15101272225)) (lf 3457325)) (node (node (lf 14564139159) (lf 125355869110316) (lf 14564139159) (lf 14564139159)) (node (lf 11585104751532957909018) (lf 1130514567077117972) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 61030076604459) (lf 999900282413105174) (lf 61030076604459) (lf 61030076604459)) (lf 3408231)) (node (node (lf 6375596059) (lf 1008908577555562554) (lf 6375596059) (lf 6375596059)) (node (lf 1630345) (lf 1130534359092019232) (lf 1630345) (lf 1630345)) (node (lf 2007253) (lf 108863999754302) (lf 2007253) (lf 2007253)) (lf 136348502523956))) (node (node (node (lf 73735) (lf 837755298638151708) (lf 73735) (lf 73735)) (node (lf 26940786647049) (lf 15033172058) (lf 26940786647049) (lf 26940786647049)) (node (lf 15101272277) (lf 138003205521470) (lf 15101272277) (lf 15101272277)) (lf 3383707)) (node (node (lf 1187981) (lf 139646433181736) (lf 1187981) (lf 1187981)) (node (lf 16040452263) (lf 137997836599304) (lf 16040452263) (lf 16040452263)) (node (lf 57731139018789) (lf 8781343810401557757964) (lf 57731139018789) (lf 57731139018789)) (lf 3244351)) (node (node (lf 32437539397651) (lf 12885426228) (lf 32437539397651) (lf 32437539397651)) (node (lf 35738356244511) (lf 134702523662358) (lf 35738356244511) (lf 35738356244511)) (node (lf 130307430383788) (lf 972878685319921696) (lf 130307430383788) (lf 130307430383788)) (lf 3252619)) (node (node (lf 10625756967207516225552) (lf 1144016568390074426) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 99740291179273090748661770) (lf 1103509463061299236) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13872496543863466164312) (lf 8191327255104513048646) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 12886040640))) (node (node (node (lf 106507) (lf 1144000075715526684) (lf 106507) (lf 106507)) (node (lf 6862972516324592599178) (lf 1035951066711900256) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 104576584825607806998102042) (lf 1103509465343000646) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3195157)) (node (node (lf 14161191059) (lf 1008900880973856812) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 1130493675819008012) (lf 1466419) (lf 1466419)) (node (lf 61029808136231) (lf 8781541968785162420236) (lf 61029808136231) (lf 61029808136231)) (lf 3293511)) (node (node (lf 1286173) (lf 737332) (lf 1286173) (lf 1286173)) (node (lf 869298094524989600) (lf 1130491477735243802) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 974947) (lf 972867685371592740) (lf 974947) (lf 974947)) (lf 3539325)) (node (node (lf 8265006124671624773776) (lf 9150611986836148224064) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15906480269) (lf 1103500667102363686) (lf 15906480269) (lf 15906480269)) (lf 2105595) (lf 125351037190155)))) (node (node (node (node (lf 1138823) (lf 15436177510) (lf 1138823) (lf 1138823)) (node (lf 55528357437477) (lf 9150621000632472748108) (lf 55528357437477) (lf 55528357437477)) (node (lf 1744981) (lf 138000520953904) (lf 1744981) (lf 1744981)) (lf 14093884496544902529118)) (node (node (lf 7527046280383705464964) (lf 426024) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 1144050653250650218) (lf 95119232770189) (lf 95119232770189)) (node (lf 1843297) (lf 1103512766159634536) (lf 1843297) (lf 1843297)) (lf 3227941)) (node (node (lf 1252017190627065862) (lf 954857686116761644) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 135252279607446) (lf 1130493676355878932) (lf 135252279607446) (lf 135252279607446)) (node (lf 66527500754985) (lf 7969714098252183502870) (lf 66527500754985) (lf 66527500754985)) (lf 3539291)) (node (node (lf 8117288054694580748428) (lf 864793390150582330) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 55531042021381) (lf 1103478676466827296) (lf 55531042021381) (lf 55531042021381)) (node (lf 2056403) (lf 8560081977201117233194) (lf 2056403) (lf 2056403)) (lf 94567328989228))) (node (node (node (lf 2483134469) (lf 85769020833820) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794660253702) (lf 9371954912317672259668) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 6376022039) (lf 134703731900490) (lf 6376022039) (lf 6376022039)) (lf 3162371)) (node (node (lf 1433735) (lf 13690830888) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 1130488177992351752) (lf 7449485359) (lf 7449485359)) (node (lf 6913040483) (lf 891813890416492552) (lf 6913040483) (lf 6913040483)) (lf 3244337)) (node (node (lf 12416360585) (lf 11543593004) (lf 12416360585) (lf 12416360585)) (node (lf 1126003273486450858) (lf 1103512760522489876) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 109412288167125515646877738) (lf 1044917583901917206) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3359083)) (node (node (lf 10805829787) (lf 12482986042) (lf 10805829787) (lf 10805829787)) (node (lf 1777801) (lf 1103478676735262756) (lf 1777801) (lf 1777801)) (node (lf 991351) (lf 999907981276201030) (lf 991351) (lf 991351)) (lf 102263910252602))) (node (node (node (lf 1122439) (lf 864776897476165660) (lf 1122439) (lf 1122439)) (node (lf 10920940892388331929636) (lf 126450951569498) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 16711885013) (lf 138004682096702) (lf 16711885013) (lf 16711885013)) (lf 3260681)) (node (node (lf 1319057) (lf 15301640232) (lf 1319057) (lf 1319057)) (node (lf 91880723694654925561987088) (lf 1130512367248523272) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 107598678076771388835266596) (lf 7453232280287582666764) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375425)) (node (node (lf 50031738707987) (lf 112156226453556) (lf 50031738707987) (lf 50031738707987)) (node (lf 11732417495893935505438) (lf 134700241289238) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 69826438324303) (lf 6494001601647080685604) (lf 69826438324303) (lf 69826438324303)) (lf 3449251)) (node (node (lf 12953329823) (lf 112163071557696) (lf 12953329823) (lf 12953329823)) (node (lf 13691871370) (lf 1130496976098770982) (lf 13691871370) (lf 13691871370)) (node (lf 9445854497302812360920) (lf 8781650096957661364312) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 1144019866924613643))) (node (node (node (lf 1155211) (lf 126454307012636) (lf 1155211) (lf 1155211)) (node (lf 837765199679471754) (lf 1144037459111002208) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14832804045) (lf 1130522267282505802) (lf 14832804045) (lf 14832804045)) (lf 3277079)) (node (node (lf 7748434236364146507923) (lf 1144008871808237612) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1532083) (lf 792710508485935116) (lf 1532083) (lf 1532083)) (node (lf 128108608643239) (lf 8781650055176219508748) (lf 128108608643239) (lf 128108608643239)) (lf 3457357)) (node (node (lf 18143888187405) (lf 15033172020) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027619828400288) (lf 1130500273828397082) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1007699) (lf 8781695104366632828964) (lf 1007699) (lf 1007699)) (lf 3441023)) (node (node (lf 2886000675) (lf 1144019866924957760) (lf 2886000675) (lf 2886000675)) (node (lf 7449731147) (lf 1130534359494672422) (lf 7449731147) (lf 7449731147)) (lf 2105589) (lf 1138778))))) (node (node (node (node (node (lf 155659) (lf 1026943867054456843) (lf 155659) (lf 155659)) (node (lf 12013838499) (lf 116561923440716) (lf 12013838499) (lf 12013838499)) (node (lf 1679505) (lf 138000118349866) (lf 1679505) (lf 1679505)) (lf 2007261)) (node (node (lf 42334217805837) (lf 864785690750451752) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 15301689444) (lf 24741897609229) (lf 24741897609229)) (node (lf 69825498701915) (lf 1103503968992739416) (lf 69825498701915) (lf 69825498701915)) (lf 3277083)) (node (node (lf 46732801122309) (lf 864785692495446060) (lf 46732801122309) (lf 46732801122309)) (node (lf 1387172460461703204) (lf 1130512367516958732) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 127008828350631) (lf 8559964871516177481748) (lf 127008828350631) (lf 127008828350631)) (lf 3473749)) (node (node (lf 88521223397525) (lf 1117018059967332404) (lf 88521223397525) (lf 88521223397525)) (node (lf 5570617411) (lf 1130512368456482842) (lf 5570617411) (lf 5570617411)) (node (lf 111830139851395718072385586) (lf 101166210334758) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 837755296490422283))) (node (node (node (lf 1335435) (lf 868363) (lf 1335435) (lf 1335435)) (node (lf 125905692565667) (lf 139651667968076) (lf 125905692565667) (lf 125905692565667)) (node (lf 12544308434414017740820) (lf 1103500667773452336) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1153061709118619886)) (node (node (lf 385035) (lf 1008908577555300392) (lf 385035) (lf 385035)) (node (lf 130303739076749) (lf 137999850315814) (lf 130303739076749) (lf 130303739076749)) (node (lf 193520556769312) (lf 6493992579054663139336) (lf 193520556769312) (lf 193520556769312)) (lf 3457321)) (node (node (lf 12416376981) (lf 11543461932) (lf 12416376981) (lf 12416376981)) (node (lf 16711688377) (lf 1130500273425743892) (lf 16711688377) (lf 16711688377)) (node (lf 16712016103) (lf 8191102048734865047574) (lf 16712016103) (lf 16712016103)) (lf 3490145)) (node (node (lf 1302559) (lf 918836585679126586) (lf 1302559) (lf 1302559)) (node (lf 6912794691) (lf 1103490771094913056) (lf 6912794691) (lf 6912794691)) (node (lf 9224480056518695862450) (lf 891813893100847152) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 102258474123275))) (node (node (node (lf 10000343173) (lf 8486276978811053899804) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 14227947604) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12618104422856315781142) (lf 138004682702958) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 3260675)) (node (node (lf 2214731789) (lf 1026937269984591912) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 1130494775062216712) (lf 7449468967) (lf 7449468967)) (node (lf 15369789635) (lf 7453151215494289850380) (lf 15369789635) (lf 15369789635)) (lf 3473717)) (node (node (lf 14564139145) (lf 9372062976718496792620) (lf 14564139145) (lf 14564139145)) (node (lf 12953559227) (lf 1103472078725873686) (lf 12953559227) (lf 12953559227)) (node (lf 7315742765) (lf 828755800259641370) (lf 7315742765) (lf 7315742765)) (lf 3539307)) (node (node (lf 14966579351) (lf 1026922976736215098) (lf 14966579351) (lf 14966579351)) (node (lf 50033081294923) (lf 137999715647524) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712130791) (lf 1071975470918910040) (lf 16712130791) (lf 16712130791)) (lf 12483387450))) (node (node (node (lf 9740061023700435124228) (lf 112160655638556) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90067113590792198824411146) (lf 139646433312858) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232909905995) (lf 134705744511044) (lf 52232909905995) (lf 52232909905995)) (lf 3244301)) (node (node (lf 1812127763) (lf 868392) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766673) (lf 1103509461182251016) (lf 106114751766673) (lf 106114751766673)) (node (lf 1099008066820260004) (lf 8560054939110678544396) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3547567)) (node (node (lf 102815008792731) (lf 1008922871206674484) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356162593) (lf 1103500666028621846) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040902830) (lf 828759099465662500) (lf 16040902830) (lf 16040902830)) (lf 3219847)) (node (node (lf 15100813469) (lf 9371900858127027437632) (lf 15100813469) (lf 15100813469)) (node (lf 1495254455082893324) (lf 134701314981926) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 1007723) (lf 1008922873824018516)))) (node (node (node (node (lf 548899) (lf 1117015861950873696) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 1117004865827717196) (lf 15235080355) (lf 15235080355)) (node (lf 1728595) (lf 1130522265135022122) (lf 1728595) (lf 1728595)) (lf 1810621)) (node (node (lf 81000834017453136398098442) (lf 11543085096) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11068262641749675245580) (lf 139653278580836) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 105785658228184424664121374) (lf 1103512765085892696) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3440925)) (node (node (lf 117108525670547) (lf 9371810775139363586092) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416606359) (lf 1130534357749841932) (lf 12416606359) (lf 12416606359)) (node (lf 9076870068535266394310) (lf 8191102047635353419796) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490135)) (node (node (lf 121506572230797) (lf 868404) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161600707) (lf 1103509462390210586) (lf 14161600707) (lf 14161600707)) (node (lf 2007251) (lf 972878685722574886) (lf 2007251) (lf 2007251)) (lf 10469212171))) (node (node (node (lf 1597603) (lf 16643981323) (lf 1597603) (lf 1597603)) (node (lf 1026915284114751620) (lf 116555346821204) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1098997070630109332) (lf 1103509463866605616) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 17249067257)) (node (node (lf 1187979) (lf 954868679756480552) (lf 1187979) (lf 1187979)) (node (lf 8707709976289488486540) (lf 138003608412254) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 17248821471) (lf 6494001586253917896712) (lf 17248821471) (lf 17248821471)) (lf 3260715)) (node (node (lf 14563942551) (lf 123156845821996) (lf 14563942551) (lf 14563942551)) (node (lf 34638576050203) (lf 137998641905684) (lf 34638576050203) (lf 34638576050203)) (node (lf 61030211084331) (lf 7969786155846221561878) (lf 61030211084331) (lf 61030211084331)) (lf 3424613)) (node (node (lf 6375612447) (lf 954865382698156090) (lf 6375612447) (lf 6375612447)) (node (lf 126457193447558) (lf 1130522264463933472) (lf 126457193447558) (lf 126457193447558)) (node (lf 958517) (lf 1071957878195994672) (lf 958517) (lf 958517)) (lf 1105972))) (node (node (node (lf 11074183301) (lf 10469408796) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663433) (lf 139652204838996) (lf 26940786663433) (lf 26940786663433)) (node (lf 8120967257) (lf 138001997414462) (lf 8120967257) (lf 8120967257)) (lf 3416479)) (node (node (lf 3288604689) (lf 1144030862041055272) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 134702523547656) (lf 16040468655) (lf 16040468655)) (node (lf 1876069) (lf 693631312589963276) (lf 1876069) (lf 1876069)) (lf 3391803)) (node (node (lf 972878685320429704) (lf 1144016568389681204) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953559197) (lf 1130496975025029142) (lf 12953559197) (lf 12953559197)) (node (lf 15906676941) (lf 828753601639006240) (lf 15906676941) (lf 15906676941)) (lf 3359091)) (node (node (lf 53330676293649) (lf 9371981919621785370682) (lf 53330676293649) (lf 53330676293649)) (node (lf 58829979639883) (lf 1130514568150859812) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023655) (lf 1071975465952673854) (lf 2023655) (lf 2023655)) (lf 105559156588555))) (node (node (node (lf 1122437) (lf 1035913683048022044) (lf 1122437) (lf 1122437)) (node (lf 102816082665643) (lf 1026943867457142880) (lf 102816082665643) (lf 102816082665643)) (node (lf 12765696389844703002650) (lf 1103500669249847366) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3244303)) (node (node (lf 10134659219) (lf 1144050653250650152) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 1130485979237498892) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 61029942616103) (lf 972878683977744396) (lf 61029942616103) (lf 61029942616103)) (lf 3162439)) (node (node (lf 837756402579759242) (lf 1144030862041055284) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 106115557105825) (lf 1103509462121775126) (lf 106115557105825) (lf 106115557105825)) (node (lf 958563) (lf 891813892295540772) (lf 958563) (lf 958563)) (lf 3441021)) (node (node (lf 12953329809) (lf 9150593972437638709312) (lf 12953329809) (lf 12953329809)) (node (lf 13758980237) (lf 1103490771497566246) (lf 13758980237) (lf 13758980237)) (lf 2056379) (lf 1117009264881107028)))) (node (node (node (node (lf 1204357) (lf 15301959780) (lf 1204357) (lf 1204357)) (node (lf 29139809902627) (lf 1026932872340865100) (lf 29139809902627) (lf 29139809902627)) (node (lf 14295916739) (lf 1130534359763107882) (lf 14295916739) (lf 14295916739)) (lf 69826975227967)) (node (node (lf 112711552966797) (lf 116553870114856) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068532859376786243596) (lf 9372063008604333998182) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 139653010940062) (lf 1071978764957499486) (lf 139653010940062) (lf 139653010940062)) (lf 3211553)) (node (node (lf 117108525670533) (lf 918828889097732140) (lf 117108525670533) (lf 117108525670533)) (node (lf 135252279705766) (lf 1103469879568367636) (lf 135252279705766) (lf 135252279705766)) (node (lf 1908841) (lf 8781650059574266019860) (lf 1908841) (lf 1908841)) (lf 3440987)) (node (node (lf 103914386137229) (lf 17046683700) (lf 103914386137229) (lf 103914386137229)) (node (lf 1017928978064261315) (lf 1103473178908606496) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 2023635) (lf 999890383050096678) (lf 2023635) (lf 2023635)) (lf 1105960))) (node (node (node (lf 2483101701) (lf 1144050653854679160) (lf 2483101701) (lf 2483101701)) (node (lf 56627600613411) (lf 8486511196778003169364) (lf 56627600613411) (lf 56627600613411)) (node (lf 6376071191) (lf 16845832254) (lf 6376071191) (lf 6376071191)) (lf 17249018049)) (node (node (lf 1302667) (lf 12885426216) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 1130484879457419272) (lf 3288719403) (lf 3288719403)) (node (lf 17248821409) (lf 828759097586614280) (lf 17248821409) (lf 17248821409)) (lf 3506477)) (node (node (lf 10805747849) (lf 9150611975841031946284) (lf 10805747849) (lf 10805747849)) (node (lf 11585104751532957843482) (lf 1130525562193559572) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 58830516477995) (lf 82467935993878) (lf 58830516477995) (lf 58830516477995)) (lf 3424615)) (node (node (lf 4228112407) (lf 1026922976333479994) (lf 4228112407) (lf 4228112407)) (node (lf 14564253833) (lf 1103473179177041956) (lf 14564253833) (lf 14564253833)) (node (lf 2023543) (lf 118759604551742) (lf 2023543) (lf 2023543)) (lf 136348770959412))) (node (node (node (lf 188423) (lf 837755299711893532) (lf 188423) (lf 188423)) (node (lf 57727649128485) (lf 1117015860944044122) (lf 57727649128485) (lf 57727649128485)) (node (lf 15101272277) (lf 138003608223806) (lf 15101272277) (lf 15101272277)) (lf 3178761)) (node (node (lf 11879456905) (lf 123152416636968) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 134699301765128) (lf 1450033) (lf 1450033)) (node (lf 59930162274341) (lf 8560027917512914272268) (lf 59930162274341) (lf 59930162274341)) (lf 3277119)) (node (node (lf 50029725442067) (lf 1116998268757737524) (lf 50029725442067) (lf 50029725442067)) (node (lf 69823350956091) (lf 138001058545686) (lf 69823350956091) (lf 69823350956091)) (node (lf 1957999) (lf 8191246169420499304480) (lf 1957999) (lf 1957999)) (lf 3375481)) (node (node (lf 10805829789) (lf 136351925076026) (lf 10805829789) (lf 10805829789)) (node (lf 99740291233317385855918090) (lf 1071946879120293924) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1693419988264583272) (lf 8781623065464292442182) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1116998269764829248))) (node (node (node (lf 221195) (lf 125354795368476) (lf 221195) (lf 221195)) (node (lf 783720904639398026) (lf 126458870415456) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15101305045) (lf 1130531063107223622) (lf 15101305045) (lf 15101305045)) (lf 3227925)) (node (node (lf 10403111059) (lf 94565113954348) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 1130494775330652172) (lf 3959857203) (lf 3959857203)) (node (lf 108203214782563847118798918) (lf 8191264172823892541452) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342663)) (node (node (lf 18143888236565) (lf 136347495645236) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027620096901296) (lf 1130493676758532122) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 974931) (lf 8781541981979301953572) (lf 974931) (lf 974931)) (lf 3359103)) (node (node (lf 1335331) (lf 126456722931776) (lf 1335331) (lf 1335331)) (node (lf 1062970472097464460) (lf 1130525563401519142) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2056429) (lf 126452897726554)))) (node (node (node (node (lf 1204359) (lf 1117019160485757030) (lf 1204359) (lf 1204359)) (node (lf 29139809902597) (lf 13691076684) (lf 29139809902597) (lf 29139809902597)) (node (lf 48933972369477) (lf 134701986119728) (lf 48933972369477) (lf 48933972369477)) (lf 14093884496544902529086)) (node (node (lf 7527046286980976582794) (lf 136347495333928) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739125901) (lf 139654620758136) (lf 130303739125901) (lf 130303739125901)) (node (lf 53332690018337) (lf 1130534363923857512) (lf 53332690018337) (lf 53332690018337)) (lf 3162407)) (node (node (lf 1237139) (lf 116559775957036) (lf 1237139) (lf 1237139)) (node (lf 135251876954262) (lf 1103473178103300116) (lf 135251876954262) (lf 135251876954262)) (node (lf 66527500738601) (lf 8191075027137100775446) (lf 66527500738601) (lf 66527500738601)) (lf 3277151)) (node (node (lf 8117414157133615939732) (lf 105565599039546) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11953868503918561476612) (lf 1130500274231050272) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 2056371) (lf 972878685991010346) (lf 2056371) (lf 2056371)) (lf 11543830572))) (node (node (node (lf 4630618117) (lf 10469310492) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 125358553464916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7986733127) (lf 138002266783818) (lf 7986733127) (lf 7986733127)) (lf 3187075)) (node (node (lf 1433759) (lf 1117004865827602472) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 1103469878763061256) (lf 3154468903) (lf 3154468903)) (node (lf 7181475939) (lf 972878683709308936) (lf 7181475939) (lf 7181475939)) (lf 3309873)) (node (node (lf 14563844233) (lf 1116987273641803820) (lf 14563844233) (lf 14563844233)) (node (lf 1126003273486450842) (lf 1130534358286712852) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 109412288176132714901618730) (lf 8781541974282720559126) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3391851)) (node (node (lf 10805829783) (lf 1144016568389943354) (lf 10805829783) (lf 10805829783)) (node (lf 1908873) (lf 792723702625468452) (lf 1908873) (lf 1908873)) (node (lf 8523800679) (lf 1071965575314260038) (lf 8523800679) (lf 8523800679)) (lf 1026922976333217803))) (node (node (node (lf 1237127) (lf 105563585773596) (lf 1237127) (lf 1237127)) (node (lf 10920940888539839889416) (lf 15435874394) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 16711950553) (lf 134703462531140) (lf 16711950553) (lf 16711950553)) (lf 3293449)) (node (node (lf 1450129) (lf 1117018059967332392) (lf 1450129) (lf 1450129)) (node (lf 11215841098488869093392) (lf 1130514566271811592) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 130307766132901) (lf 828755799320117260) (lf 130307766132901) (lf 130307766132901)) (lf 3408193)) (node (node (lf 85231410240267290920763402) (lf 112157300195380) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96114251527134608856825886) (lf 137998776172566) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 13503584176538181550126) (lf 828753601907441700) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3473785)) (node (node (lf 15100813471) (lf 9150503900445091135552) (lf 15100813471) (lf 15100813471)) (node (lf 112163810721930) (lf 1103478676869480486) (lf 112163810721930) (lf 112163810721930)) (lf 9445854497302812229816) (lf 112159515033676))) (node (node (node (lf 1269899) (lf 10469851164) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 136354475212896) (lf 1417261) (lf 1417261)) (node (lf 14832803997) (lf 1130525565817438282) (lf 14832803997) (lf 14832803997)) (lf 3293463)) (node (node (lf 1220629) (lf 7084387488397454164012) (lf 1220629) (lf 1220629)) (node (lf 1466531) (lf 1130500272888872972) (lf 1466531) (lf 1466531)) (node (lf 131407277777095) (lf 8781695091172493295628) (lf 131407277777095) (lf 131407277777095)) (lf 3490125)) (node (node (lf 1279039888305635348) (lf 1117015860944044084) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1597507) (lf 134702523695130) (lf 1597507) (lf 1597507)) (node (lf 1007667) (lf 828755801064947750) (lf 1007667) (lf 1007667)) (lf 3506559)) (node (node (lf 3422904355) (lf 136352327729216) (lf 3422904355) (lf 3422904355)) (node (lf 6375989319) (lf 1103478677137915946) (lf 6375989319) (lf 6375989319)) (lf 2105581) (lf 136348770959450))))))
set_option maxRecDepth 524288 in
private def p29168 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x124a325c6b100221c843254f678bae3d962f987590eda1daa7b1c74d0d4d3d862fd85f5024e3d7e09183789ebb15a45b946538ca61c22717ce2f09453d6e1248bc69eb316e42eb4f578ef61c563b687149eab122c4b94f538eba1d6a7a8cb8304662d6a7a7c70f0e521dfa381c76d0e053d362d782f706113d2e1f08c509e9309f46024c958bde383c4dd89d31382271c4e584870a3232527a3c5ed0bde24044a0835712153d162cf8593063d3d0e19a8f4186d21b7636e86cc9e7f09b435687550d423cf676c8f3b89d6158a79cc5c10912188279bc2f7060d3cd67828c509e6731441fe8c5c9e6301fc2f7827b04f200ac05f8e5a9e5f09841b88e991dfa2bfc1438bc08c9f193c2f94233838608ca795c07f0bde3caa796c07f0bde00cc01a8b03165e3cae078818b02e11dde3bc87771ca919d633a87670cb13ca65bd8535171138267048abc9e1f0ffc1fd8f0e9e4f09545dc4e69840608aa58cc0b3016e39a2576cb191e4e2bb40bb8af09e4f05f40bc8b1496332c645ba817b15e53c2e2d78f0a9e4b17b42b445658bda1592785c2f71e153bfe77f8b4103522d1278cc11d01ce038c58a46a98eca1aa277ecf191dfa2be2791cc0d1c56302a74ec059057a3a72790c3dd1e0a0f8c019808a9e3f1d543504f1d823a2d3a78dc0cd01922aca78cc28905062eea78bc6991e2b1d5432d4f1395be38ac56e4efb80b2093c77d4f1180ae0472787cbf31c562fc2786c5ed0882126c5fb4f0b860e083c19a4f098ef21b32783c4ef09ea31da782c0831c560f741f78b069e07033c0668ac09e0316bc1838e530bad3bfe0d581b116e93bf61408af49df700d40334ef98d860c1a77bcbf309ea31b277ac7670cc939be73782de9de739f457b4ef196f22e2427a8e2b170d37fe2c385f31bfe1d3a777c6550c413bb606a8eeb809a0262774c7670d553b9e0d48179015a022c772c66b0eca198a771c125033d1bd62fd85f9008a011c0d1464d87fa1004636463f8d3e1a9431f864d0cae1bd475846458c8a3b8633780ac9dbf02b4335866f0c7e191432b86f31d633ac40354edd8eaa1bca76dc05900b62fc276cc1fd047539f603e8e7c9daf11046114ed58bda126a769c02b04f93b4674c8b9e9d9f0ff42008ecd984a38ac6114ecb8a6a0e1423483d8846701fc1194ec99c5631ca763c67b02393b162f684031bc63042761cb871c562e22760c8e704ca22aa75fc0670002047275ec08301813ade75b80ac9d7719240564eb98eaa19ea75bc67b0eaa19ba324c6490ce13ad61da850e9d6702b433982e10d7f193435f4eb1800a0eaa757c53516c93ab603b807916f53aae026822a9d53088447c4ea780ae00dc0658ea580ce39b60568e6d0cad1a1e3a486869d4717bc105827c9d4307ec03c83ef18d63214021838300213a7e1b281d09d3b02b433786450d4239d2324c6490cfa047274dc0ad0cde191435082389d073a0c34f4e9983123a3274bc7650d3d3a563b386829d27081413e46ef8eca1bba748c7670cd93a3e0e880ad1cda1a52746c5ef1d1701fc0b74e6b9cd605e403e8b0e9d1318fc32b80668d4719f43a486a29d0f04740338e858cf23a0e3b286569d031a5c73fc7670ce939f61f783dc9cf7020c1f04e798ef61cfe3b6873e9ce31a94056864d0ce508ce2f78e70845b08b400c82329cef01fc7384e7583fa08e2739c49b193139c607b81729cdf02b435d8e6d8eca19aa735c17502ee05e459f8b0f1cd3012c04c4e6787fe0fec732cc7b1c563212731cdeb0ba9398600d802f045519563bb86550ed31da42f94e5f8bee166c2c584e09cbb17e42ce858b0855396e2f78e5980fe05ca6f6c5b91bd9391e2da847d0855083e72386cc841b083410785a68ca7194c3b04e5782b205fa72ac5b91c9538f671e86cc9ca71d64728c76d0d8539362f984a51c9a1daa727c5c90b6218dc19185de8dbb195436e4e4d8eda1c8a725c5e50c411946362836b0ca21b82724c7771c8f1de43604e45861208262f982090d8917662d485d88ea71d4c2c347058eba1c12389c7130ef21a2a721c5ed0b8a189a380c7011c831de43894e3f8e2638f63bc87569c771a3c71cc75d0d89084610882d304ed38de1a786109c6b0b4413b4e338baa38c62508e2f8eb61d743924e2d8b661384305842a871b0e341ed4e2b81060e341f043438bde0d241a14e298bde0d0a713c0b3092938960e384948da71d94369450780c6169c28383ae9c4717b43198e21869a184270fc7490cf938762f9872f04131d743b74207840e08242d34e1b92860d244eb4e19838212522e3c5c70bc1385e24384a49c2b02c405d81f49c2716c42e285de9c2302fc0fa4e0f8bda17bc4ea4e0d81b60dc41784e0b859e15aa1edc08307b512de25b84b30c2112be25784a90c21382656f846915c9378e0e084b1092d193e3b786510d8a1dac32787591bc5381e24083510c21381624086109c0717a41e6854508da38062f987131bff1de43b44dfd85a609e213ac20b04e937ee2d485d709b637e63ac872d8eda1cb26fbc2911beb17cc35a874d0ee1163e2ce858f0aa637ce23c86109be317a41e6847281f703d407d819e9bdf102c0604ded8bae187c6f5c7571bd31de43bb4de781f605b26f2c44f089a28e220cc417083200c26f1c5d90af20c1a6f0c54711cd377e2f48485082a11b22eac5a90ba9) (ReplayFast.packedGroup 6 0x17b47ae8f81834e02cc05f861b06c23dfe1b282f09efb02fc2f685010ad93dee119859f0b2608d418f4ebf81963c0c5cf4e8780aa19fc39086a50472002c0018e868cff015432f867f1d7d3de62018e669eef2eac7158ba89eeb2e6c5528b949edf069c05b80550bde04740e880e11edd3dce7ac8aee9ee30fec1ff8b651c562d8a7b7c17502e13a7e0d380b3017e17ec2fb82b1172a3a7c1744e938d5e3ae43424e91802202b47488640978317bc5e08c0101023a4a7b5cf6b17252a961028aa49ed70cbc60b4f6987c23092344c1b300ee1a22376c7550dd91bde1658bdc8db71b6c37b4f5980fa17bc14d82788db30b3c2b4468986ba057c36c87210d113b9677280ac9eab013414e8f43840a08aa77cc66d015939a6600832f1839397e04086c4963b3dac1b64aa58bde020414c827a93e33c5c0e8484d809e39a2367c32f02bd1b0e02a80c5011201a4333cf150ccd1abe073811c8cf31054242846e8c4315a461a425d817e1aba0b7c2e10cf23d0c0b789fd1cbe08c20b7c2e10c4209740b786cf13e216a42f785170d9a1d643b686c3131e3cdc4e846cf846601fc2fd859f0b2617dc0de8e99109a0c62366c5a91eb119e60b782e100fe19e40de8e5b1d3200ac36746798c420b841198b4902de01fc02a85fb0b3e164c2fb8b95019606ac18f86c505623cac58e803501c6047433c86a78eca195c034416f84ba188417088e71eaa1b343538f6d06423cc45dd8aa50466167c2c985ef063e2f1c7a3816f1782096c16c8f59133a254c3ac832b0eda3be20b7c07f0bf617e42f782cd05d202cc069816f178b396c07881a48d4f0b8411986211eaa3cc403f859f0b2617bc0de816f1d3207940f1831f178e3d1c77e86a717811b367aa8621178a0b844f8807f0bde06f40b7825d11ce178c19281e513f6274c36689909eab0b844fe822b1e8708cc2cf859304060c7a7a0c2d906d927f603f85fb0bf217bc00b804f009a05c40b981bd03491d6e16c89f884bb0b8412e81bd1d3217b4310823300fe167c2c9875b12820c642fd859f0b2617dc426c31f0d8a0abc06d837110991d6e0de8e5b002e00ac74c82330b3e164c13f8f3104563bf45e080db06320c7c19086a7859a0ba2310c2e100fe239c2f682150c4209740de8e5b1d3200ac367899304362502310c6210b52239c12c825505c217bc7ac875b0eba1b844fe86a71eda0c844a589531e5f0d5c1b449fd91ce096431085a91eb21d6c3ae86e104aa0854170823300fe072c0de8f431cb63a6401586cf1e6227f410d836d12a63cbc1b88c0093fb0b8403f8215037a3a6472d802b0d9e17bc47382331e86178c47b89010d9a0c84485462191ce095410a82e1046601fc2f185ed0bde27c40e581bd1cb63a640158f430c42086c3678941120224fc366832312151b3e2fd85f70bde0acc15882cb04f918862f185ed0bde264c4c8894b1eaa0c8c4a9836d06ae1b7c372876d0dce1b3c3c083350af218824f8c2e113e23db4192899093e309741708f6d064a0c8447385e30bde27ec4e986cd86ae3d02353c8e704b216bc1708f6d04ba3d643ad875d0dc2088412a82150642162c2cd85f70bde1a9c1b4835709ce271a362c5ef1ed11a9e2c5859b0bee139c4f8425d85c201947b68325064208cc47385ed0bde27544fe8993153a16bc17b825d0d4e0c2418380ff04aa09640a4836d08921b942ed86e70ec51a9e12e85e311ce0b840328f6d0bda17bc4ea832113fa264c1928a9d1e820bdc2d782330bf617dc36586c10d8a1b9c3bc875d0ec61b34370833906da098416b825b05b2176c7a38449055e3cac0a4425d8bc6239c1708f6d0bda17bc4ea832113fa264c1928a9d1e8208cc2cf8593063e08d417b85af0b16166c2fb83671ede0c1c363874d0d4e097428b851f09c22a2a7b7c5e311ce0b840328f6d0bda17bc4ea832113fa264c1928a9d1e8208cc2cf8593063e0bdc2fd85f7042a096410d8f471ede1de4366833904c20aac15880d310993dbe2d786c10eae0c242ed80ff089205227a0c2f71e160cd412a8f409edb08cc7a1c59f0b260c6278cc56917693a8e3bd8b8b8eda1b3a58ac055019606ac0e8811d11033ae434c46af81660bc2170c2e1162a1abc5c58abc8d5f239c1708b1511022df412d8b811722050409386af16812e2e09e8b80910322042cf859317160c8418c4b8b91020b847b08b1493c3036c178488185c22c542cf859301be213418b81271e89217606982a105d11abe5c5843907662e1a170c0ff17020c84170812d02862d0455e8057006a2e0c7a281b71e3219e43b286570d5e2df406d884d859a0bc2357c0cd00d10b865ba82e1035a2e0a170c2e116fa17ec2fc80ff033e2e04190884d15da3bac5bb80d300fa2e0c42e8311059a2d0475182e900ae3c645bd8ead04fe19f416081fb0e921aba42ecb8111ce2de47a2824b02622af2357c6af04d121362f185ed0bde213442e888110ae0bdc1ab8f4285c317ec2fc80ff033e2dd45c0832105c23db442e42e196ea17e407f8b810642162c2ce82e1085a27847b6c36717053bfe1df8b9093c327844a942e181fe2bb45ba80cf1702239c09a814716823bfc55e80571e320954127867916ee2de43b2804d04061aec5c1822b05760d9c13f82e093c304144f04eeb80fa034c1508eea9ed73d4c3704f6984160b4413e46b1893a)) (q (ReplayFast.packedGroup 6 0x2dc02a80ad0cda19bc3b387550d561bcc136853518fe38ac1f08c7306fe3e8a553c263171a01dc0d380bf016e01542f7827d005e08141f08bd318fe092c01b83fd1d490b8e7ae89fd037e069c02a85fb0bda17d42018aa706f63b1c1718077015a19bc3aa86f31f4a2f045cc8be917e62f8430d8f9c978302fc7d48e9b049e092c5e04fa98bea17ec0df837b017e02dc2f685ef03ee07e4796827d1782186c5cd8c0d1f3b0d9c23489ec9d37100c0d3805500ee3a6a171c5f50bf627f40df837b0806098c0d385ed16f22e0c5ba8b7d0c36093c1b387dd05c53b1e4fe81bf154e100c13181a700f23e745bc8b8316ea2df4127836705c52a9e2018f5d04c6069c05b8055154e05bc5bc8ec71d5a2dec79480ad0a6a38ac1f0866f1de22e1c1bf87551eeb1bcc1d54ec784c6069c05f80551eb22a945788b7700ea00cc1258ea495eb3a243354aa788063d744fe81bf034e015403b80ad0cd61d9432b8f9d154e2e647c88f74954f100c7ae81a700aa01dc056866f0eaa1bcc7ce8fa50ce21d2438f866b0eca195c33189fd037e098c05f80b70bde2a9c7d48fab0c362bd42348c0d04f23d6413f8ec716113eae03b80bf016e17bc60282791eb209fc7638b0295eb3d744fe81bf034e123c24f8af51816303e1d88c0e95eb098c05f85fb0bf217b47ac8aa5034221d40bc8f9115e93ea62fd85f90bda2fa45f98bdd0c3611a47ac81a115ee05e443a4aa788063d740d3805500ee02b433787550de63e747d2866d0ece1bec2cd85930bc617b42f783a50a2a3ea45538be917e6186c234838507b226fc53084c10a5a0cb421f843b1bfd3ea620181a700aa01dc056866f0eaa1a8433587650cc602fc05b85ef09ea3e9c13e82791eb22a940fb827f0476092c7638af49f4f17b46028c0d0c3611a45304fa5817e02dc02a85ef078a0f84017837f04fa2f747d18f229f3b100c7ae81a700aa01dc05686710e921b5c33787550de619b43b386fb0d5619ac3b2866313fa06fc05b8f9d1c560f741f083e306fe39f47d28bed1f4e2c1c0bc8f2097db01dc5f68af7007205e40454fa780aa3e8a7d2c05517322ea47d1c4f507553e7603b8403034e178c2f685ef1ee62fa47968aad18a211a45afc535137609a453383d707b20cc430a8b5e9ee7186c197836296af17bc5ab8ba09ee314d44dd4f5d93fa06fc7d08263017e17bc06580cd018a2dd45d08bb1176a2e7c5798f591cfa2e6c5abcbab065e14d423489ba93fb3e844fe8263034e02fc05b80550bde2d045a68b6d00ee3e747b88b57169e09f401782051692092c7c08b73058e3d7473880cd018a3dcc5a94f5d817613ac27a83af16c539c6738823a96af27f405f85ed1eba27f45a682bf1f422db47b88263168217b45ab8b6508d214d4533861b16b52d7e2a68389071637fa5abcf9d04c62d0403b81a7016e015471583e116c60dfc27a8b5f00720eac37886f30ece1d54320866f002202b407280cb16262d1409c8b569f43167c2c98f9f838e0c7a7cec0bf016e17bc0fb81fd04fa2d3a7bbc3fd08023dda7cdc0bf0ad13e6629a8c0485c70b1c02a80cd015a19ac3b286bb05c53e5e0e08ba08ea31db43a885869f2b09fc1334f93971a07045ba4f9180aa092c01b80669f1f0cbc1ae4f81817e3c927b7cf150d793d2607380770d2e057a796c0bf016e17bc0fb81fd1e911a5e2f686830ece1a5c358c6b103a53b1e0198ec69e33032c12782b91d0d3b1e0bc80889d6f305c5528bda96e315b461a49fd82363d12131c59f0b2608cc18f80bf0bda397c7b789fd1f02098a4fec07900ea01ec57c86a79cfa3032131ce5f16e206f40d3805504c630145cd80cb13fa02b433786a70eaa000476349fd9cbe02fc2f682c90ad2305a353c1bd1cbe2e6c06586a684c727f45b881a700aa098c0008f2d023a0b0475b426393fa3dbc5b881a7017e02ec05b80550bde098c0b8802b01c2047433e87490ce202b416082c3048e31742868ebf8882313a4fec0c513f9098e0de806504c63afc1318e9f034e015435380ac9d3f0b0415b8c1c84c7069c05f80550bda098c4fe86a7015a0b04161856918b91a9e02a86a70cd527f60a9816f037a02fc2f680cb15e639f478c8baa84c705d472f815302de06f40d38055010a0314361827f04c60a1c056866b0eca1a5474f820313fa08aa7b7ce5f16e206f40e281a7016602fc05b80550bde315c5d88c11019601e41608f8f015a19ac33787650eaa198c34a867b1ede04741b2836701c200040718c2d02e22cdc17481751e5609fc0448b0a9f1f071405f85ed1f1a31fc7158c73080215a464c4f8d817e17b41fc83fd18e632647c5c50d0ad93e2629a8c7e964300cc01a8af71e562c827c3c0551f0b00e40344f81880615a47334f7b8592305a78cc5351e313ac61b382e298ef14347be8bcd04b231da5b8c233038a2db47b88b5b1ef62d3472f8b4f058206f45a280cb034e015403c80ad0ce21d2436b866f0eaa1bcc33587650cae2dc47588b730c360d841b38f8116a53e0e27582469d6302fc02a85ed0ada14342758eb116c52dc611981c516da3dc45ad8f7b169a397c5a782c1037a2d1406581a700aa01e405686710e921b5c7c18b5306ce096c1b08b710c363df45b94f83846607145b68f7116b63dec5a68e5f169e0b040de8b450196069c02a8079015a19c43a486d7017e) (ReplayFast.packedGroup 6 0x6fc7bec2011ee711045ad4eb382ea08643108f8102ba098c1718e5f1d5a069c02a8c0518ba2e84161817702f202b45978b030cda3bac58c8767178e09fc32086ab1d653b163108f8105c602fc05d80b71f1e3b0676083e097770f8c1ee4b49973605dc59143d9969e2bbc5a48b1906bb07ec7ca421984c60b8c72f8ead0c42069c02a8f811dbe02b433787550cf619b43b386fb0d06178c2f685ef1d8a3e3c1ae8c17155230341c28f7317363df410c8f7b1822186c23483d9137e0584299852d065a03b421f8dfe84330e1433687670df6190433587650dd2195c310815d04c60b8c72f8ead016602dc02a817502ee3bac5918bbb009600dc04d8c0707c60f4c1d0806b02ae0864008435d9f023b147c7832f04c60b8c72f8ead0c42069c02a8edf015a19c43a486d702ba02cc05f8e5f1dbe3dfc1ae4fad816602fc1764f9d86ca0ba27c9c5ed0bde26fc234844116c93e3e1718e5f04c63e2e0b78f859e522e4a7c1c53507b13dee13182e31cbe2dec0d380551ef53df61718e5f1736098c5bd81a700aa17ec2fc8af9034205e443a8c111ef7071c7bbc6af169d21d62f6861b08d221d27b9c1bf03823dae5a78f698882304276fc2c11ef53b163108f8104c60b8c72f8ead034e02fc05d80b700aa0f8476f8c1705923b1276fc62104c60b8c72f8ead034e02fc05d805505823b160568ec18cde1d54379837f005e015475fcf8307552aae7c28b848c433e041d282e31cbe098c0d3840107fe19345c98c17193239f462e81c1038e2c3c1978bb516e605e47a4444387c23032100cf9718ad05760ae8c1d02ba02fc2f682011d9e1882100c2e31cbe057460082c104c62df41978aab1d5a069c05f80550bc617b42f780ad0cda1d9c34186ab0df6110c6118e2b184a0f444d18c350a6a27544dd826d04d60f5430b846b03ff08040ff8b718a9a37fa4d1c5ed1f150f46160832f001a003c0b283d104d9110e13182e31cbe3ab40ae8c010582069c02a80ad0cde1d5437980b7088630c44d183ab06fe0e147b449a3817e17b427584ed16e1110e33887490dae19bc3aa867b04c605745be82e3034e01547be8c35088630b40e386af16a5110e72f8c0105823dca1b0c61b06c5057605f85ed0ad20572142c0551dbd05760ae826305c6397c75681a700aa178c2f68f5d1d7e0a141718e5f1eba05741318ead034e01542fd85ed0bea17bc2218e67015a0d843378b7517360dec3aa832f1346267437985351f39399e1fe8f7686c307040ae82e31cbe3d74142844304c63ab40d38055015a19c43a486d706c2186c7c98f8f18210d8613182e31cbe3ab47ae81a700aa02b433887490dae0a141b0444384c60b8c72f8ead034e01545da8f6b0382326473380ad0ce21d2436b835c850b0b8c72f8f5d02ba098c75681a700aa3b041428b93176a3dac0df81c116e632640738e67015a19b43b3868302ca11a46428e2b088231ea142c05504c60b8c0ae8e5f1eba3b0475681a7050a110c29a8f77015a19bc3aa86f31f3a3b145ba8f93171206fc7158b4108822e1a7cecf77016e015430d85591f5a07045d58e2b07c23e745d44fad816e015463f8e2b07c231cc7cec37f07553dde7bb84031f393b16197826305c6397c75681a700aa383e0568aa38ce21d2436b836288873ab40d385e317362dec5548ec5037e07040568b4f182219b43b38683087a1104791443d81ce11a4299852d02ca0cb4221843d1bfd0a1675685ed05c20a145cd81bf03822d3c608861b0882299c2348f22850b069c05980b7065e383c30b861b050a2a8c35587670cda02b47bb8f9d8802070474d4f359c5631fa551c5ef04d60b6445442858bde26ec2f183fd08d602b433687670d061aac37d826d04d6003c005820103fe09fc141828507aa057c6ff83e302ea027c5514ec19cbe3ab40d385e30bda3afe7cb8ba117062ab462e8c0518ae06fc7638b5b015a039c33687670d061aac37d8ebf0a6a11a41ec838914ce003c0b2838b0c2a09a419882851bfd3afe6288e2b1d7d3ace1718e5f180a098c75680b700aa00dc0fd801104d20dfc58ac5351e9505762fa85fb03960b8c2f680bf0ad20dec72f82630bde3acc7608a0113d2267c4fc8265182e2dec602861b02ba056460881c7162a2d3a760ce5f0bde0d9c16c8ec118093ace1718e5f0bda02fc2b48f5d0bea17ec0e5837b04c6069c02a85f90bee3acc1b38f35170602140bc81a1055e212a759cead0bda17bc7598a01133e27e42ae8f6b18b93cd61b38c5d1f3a0ff42008f349f3b0d9c1318b8305c6397c75681a700aa02b43378f9d0eaa2d6c33d86ae8c9b193463d83f919093eae62b81c716b53ea633580ac9f4b39f46284fa186ce0cbc47f4f9d862230da7aece9f05763012171c0bf0bda15a41714ec387f60ffc7614ec9986213fc6114ec787f60ffc6288bc19c56313a171c2e313fb27f416382c917d127f65fe82c518b90b8e7ae89fd037e3e8413181a7017e02dc02a85ef05c62ff45c98bb518ba32647338077015a19ac3b286571782305c13e82051f222f6a5e0c263172601dc0d380551cce02b433687670d561a0c05980b7065e07f4133827f1cd6057c0b1800108d232141ee83e31dce2a9e73e8b0e85c73d747d0826305c62fdc62b8b8d154e30441978bc107fa100474dcec918fd2f065538c1103fa098c5c68077034e))) (q (q (ReplayFast.packedGroup 6 0xd7662b8b0308d23e92198c9c51cfa2bba135cc1115f211a435341c982aa032c0628af31cfa2eac0e48383174907260aa80cb018a2bcc73e8bab05c6397c5cd8f81176a14d40668b9f0146098c7568ba116ae0cbc5d881c7168a039c0ae8b9504060a84755415d80aa00dc0fd864b04d905561718263017e05540ae8b871c56268c7c7415d82aa098c1718e5f1d5a069c05f805504d605740df81c116262cdc056866d0ece1a0c35586fb06ba268c1ae8e2b0bc617b41b081c9155e039c0b2832f06622ab462b8c510a6a3e0c1eb8a67001e0e241c5861516e209a20e4cb73039231721b0c5e30bda2aa46028f23169e304460b861b087a299a1aecb631816313c0e4c0e7065e05920aec26b02aa098c1718e5f1d5a069c05f80550bda17bc0e481c716263e040ae86431c560d741b086830ece19b405686971e660cbc4df89bb1e9215745da436182c2058c073832f16b50d7605f82e302aa2c4c1318e5f1d5a069c02a8b070d9e02b20aecf810392071c135815504c60b8c72f8ead034e01541b0815d06ba38ac34b8f3301ce0cbc749816486bb2ea4762864c82bb0d847c080bf05c605540e48b13038e09ac0ae82631cbe3ab40d380b300aa02b4335866d0eca1d9c32b86830d561bec1ec835d1c562abc0738165065e31447c18005800a01a2557cb5b16ca0f447c1435d989e0cbc1ae43619f0202fc171815503922c4c0e38e5f160e3a9a0e4c2e3039202fc0aa8b1283933e04171815d02aa2cdc13582631cbe3ab40d38055015a19c43a4871f0cda1d9c37d86ab0d063ab40d381c906c2058c0b0800d0cb60cbc6278c5d1c563e0c628465b8ce21d2438f8c0518162e6c6088c170c36123c24f8c0e86c3069c05980b702ea0d841ec865b189e2e84715817702f231445978b030a6a012c1eb83e30135196e2f685ef065e0d744df89bb1c56185e30d8f8887b32ed462e8e6b065e09fc0b2800b04cd0d862f68c0517362d246088c170c36123c0e68f6113d909ae0aa826305c6397c75681a7017e01541ec81c11d662c4c3108b37015a19b433887670e921a0c35586fb0dae3e0432d8e2b0d620cbc0ff836118fd07fe19785e30bda17bc29a846908d60f444ea826b04da0f54557861703fd27165b6846916c91ac664c84691cc9196e72f8621065e31ec1b08c7287b3055417181a7017e27140e383d916261ac458c86431c56268c799832f0d2e3d2432d469796e60ff45b24643838e055413182e31cbe3ab40d38ba90d2e190a58cce5f1816268c5834b1396260b041618c4f13463172589ce5f180a302c4d18ede8d630f644e281c702aa098c1718e5f1d5a069c05f8055015a19b43b386830d56190c71589a30d9e1ac40af800b01ce09b47578b728d6327141ec86cf0cd61d9434a81a70bda0cbc3588ba08d9f19bc3aa867b1ef5190e5b18c0b189e039c36743d987b23e04321865b9cce2ed2321c2e31cbe055458380ab02b205d40ae82631d5a02cc02a817702f2190c1fe8f05166a2c247758b19179e09fc01b81fb04ce1ab43aa865b00d1190e0bc80ab02ae05642f78e651cd62c3c1e783c704fe0a844d3826b17b63a8435687550c852c1e79183fd182d0f664e281c705c6397c63b83d90d5f3b7c7d743d9938a071c63b815902ea05540ae826305c6397c75681a7016602dc02a80ad0cda19bc3b387550d061aac37d867b1d4e0d7471583d9176a3e5c5d583d10a6a0f5413583e3010e09fc04f8af287b305640ba81c702ba098c1718e5f1d5a069c02a817702f21abc5898aef1dd60f621aec175175205dc0bc8b33160e3bac58c835d17993a9e13182e31cbe3ab40d38055015a19bc3aa867b1eed31de0ba815502ba098c1718e5f1d5a069c05f85ed0ada268c5d48b631816313c0bc82c1160e3bac63b8ea71799271613189c503913b160bc8f04938b0b8c0aa8b371cbe18841318ead034e0154759832f058202b44e2866d0ece1a0c3558f8102be002c133826d04fe3b146398c991c563e22762c26305c6397c75681a700aa02b433887490dae05540ae80b3017e11a4732861b1f3a0d7a59bc0bf1e4a3de46398f8d1e6927160ba82e31cbe05543108eb305820cbc1318ead034e0154056866d0ce21d9c3a486ab0dae3e044e28c7319322ec4715817702f231fc59b8b0b0a6a2c6413f826a938b3acc160832f08d2399430d835f138a2ea47158b56938b17e42f685f50bde05dc0e689c5097204d40948b2a9d67313c62b8e2b08d23142310cf2308d230420aac26305c6397c75681a700aa3e04310815517262dec76282c30159086629a8c5082ab05542f789bd02aa3b2c10c81a71d663df47cb8f4916b53df67be8ecb1f293ace7be81571d653df6765821903963df20aac155043218847c0826305c6397c75681a700aa3dfc7d88ecb0432098c1718e5f1d5a069c33687670d0605840738b5a9eff055410c86211f02098c1718e5f1d5a069c02a8f7f1f6302b47d7cc05058631727cac26303913dfe10c81a70bda19ac3b286951efe1ac47cb4f7f8cde1d5433d81a700aa1abc765862105c602fc05d80b716da11a47608b649d9708643108f8104c60b8c72f8ead034e015408d8fab180a317416180ad0cda1d9c37d8f7f1d9631427bfc26305c6397c7568621034e015410c8f8118ba301416180ad017e02ec05b8ec082ab08640aa8eb30396) (ReplayFast.packedGroup 6 0x9ae0da8077065e09ac16686a704d60b3421e426b84d60554041806101860302135c26b087b10f47bc82c100aa02b433587650cc630d40418aa707bf0a0c5dd86728717023c10c815b07160f7c246855f818a0d72246c15b0432023c1c583df01060f841bf82b51ef206d403b8055015a19bc3aa86f302b6317402a8eb31f462fa21efc2b50b2638ac2cd85151ef206d403b80550bda17bc19783df015a03147828aa70c36273c27a8ef287bf0ad40da86710e921b5c2458362871708640aa838b04c61a9a1c5c08f02b60e2c62e82c3043238ac0418f79036a01dc0aa8055015a19ac33787650eaa198c1ef848d1cfa0f741f083e300460dfc060861501ba13d45f68b98891b31745f8864b18450f7e135821884c7020c131438b82b6086404781b500ee17b42f7832f091a0e2c0628aa687170b047bc8055015a19ac3b286570d6209ae041815504c7037c1c583e0811f023c1318e5f1809098e0ad808f18ba3de40da807704d6098c15a82cb1d662fa460e84f5019a093c142426384d6086404185ef04c509ae602808f8432020c0ad8f79036a01dc02a85fb0bee0f7c15a83dd07c20f8c017801b06fe023c72f82cd180e300401c80cd04d602b4042866b055e1d9433186e9011a0e8477e84cf045d023e10c808307be0f8401782b50bde157c165827b011e1a9e73e8642811f09fc0ad82191ef206d403b80550bda17bc056866b0eca195c358861b1cfa276403b8055015a19ac3b2866301060f741f18159011e3c8457b84f50d4d1ac602a8bfd186a31ac1278621807201aa2afc15b182e157c062826a87bf0864041815b1ef206d403b80550d5a0f7c0308e5f0c423b7c76080ac8d5b020c0aa85ef01860314135827d004203021efc15b13fa08640418f79036a01dc02a85ef015a19ac3b2866307be098c2af4673806602322afc61b02b63de403b81b513fa015405686730e421d2c3108bdd09ea157a1efc08300ee17bc60b827904fa09fc017820507be2f6c1f183ef006e0234587421988d2314423486ad181a086415a815b190a3de40da807700aa0cbc30d86b1059a30940668e0e8d63056c2348c850d5a303410c82b51ef206d403b80550d6202b40658bab0f97167c2c986cf863e04b418b46b18c360cbc0da8aa28d5b056c7bc8077036a086415a805508d20b2c61280cd01721b145f98c8518a2186c35384ef1dee0ecc64146a7815a19cc390874b0abd08660ad8469190a05543538c51181a17b42f7832f0c361f343e580c101be0862322cc850b36164c2f685ef0c891a9e0ad8469190a3de40da8077088603340628c251eb22c22325c24f1d39191628a8ef7139d123630d89d8888701542f780810d8a09f45f98205058e2f3c056824b006e2bd221ec61b0bda17bc4ec415b80ee01540ad843d08860cc46088c65007239f458580c51e4a0ad416782d5185a2fdc14181fd049e099c0358f150d59110e21e815b00ee01542f68c7f1e4a0ad416782d505a630b45fb8c57182203340fe824f0366110c1e78f3e888701542f68388887b3c9416982d5059e0ad405c8469036a056c03b84431c5639f41f0837f091a190c02a85ed0ac613ac3228bf1087a308a322c05507fe191430a4643819a031457f461580aa3dd2246c469036a01dc02a826b18023c8c5ee80c500660ffc1278ea488870b4c16a82cf056a01546068c2517e6033421ec24f03fa17b42f7856309d639c424689d887133cec738415d8bde020413e802102b908666128c0d0bf617d42fb85ef01ba03545d5837b16120abc1418fa082bb17ec2fb85ef010209e413e80c1040a0e22000c00100d1056e0ae815902b601dc02a82191e4a0ad416782d306ba30147638c1d018a00cc1418ee501110e2e01180c0843311a42f7832f0432008400e8023017a09f4221415d98ae17b4197815d182108662f6832f04320574310438981aa0aca198c5ef05c70204169826384fa00bc1f04219865e11a40ac815b00ee055402a83ff043203740e48c0d04d6020c1ee80c5006603041f1808b056a3b9210cc3ff08d201dc02a85ed039230345cd826b01060f74065803307c63b9c0ecc2b50ad107262f6815d85a615a20aac5ed017e098c0aa80c502ba2bc473e85691f1d05760aa80c5017e17bc0e481c102ba3c140ec8f2505c6086462b8c7f19320cbc7b8421985c607640aa80c502ba3c142f685ef066226ec4df83890c3608621c4c5ed03b217bc19889bf017e3c940e481bf16e610dc2448c91096a26d2198c2e3039206fc1978b5b066210dc62a433182ba0b8c19783b1189d0b8e171815d039207040df8e5f18162d3c6088437181d07660aa80c502ba3c140e481c1037e0cc40ec8c7f071210dc63e438982ba05540628f0503b20ec463641d982ba07240e080bf05c63c943588e5f0c423acc19781bf0b3e164c2f784690a6a31cc1d88c8903be27042278319064a274a0aec1c9038206fc0aa80c505c6397c2f685ef1f0205747b5838b065e26ec4df83d90a6a186c0ec838916d90f6664c844116e50e2e7b98c5682bb3e040e481c1037e055406280cd05c6397c135833106ba0cbc1c481d908d20574616438988820d8673e8b0a83b3321463f861b1f2505761718e5f02aa03140e481c104d60d7419781bf0662039c7c080a304c63ab405f838508d23264585853502ba2f4c77581d910b9)) (q (ReplayFast.packedGroup 6 0x35404f426783b2059421d807700aa000400281631cbe3d74056866d0ece1bec33587650cc6023c1338c5d0c2e31440418e7d07be2c0a133c6d703b108e619786ae83b305940b18e5f011e05542f68c17180a300c400816302aa397c2f6831109363daa0b2c2c702c710ec03b805502c627f4056866b0eca195c000816517d2093c3108c4a82cb058c047816517fa055c55341658876058c4fe8001049e01dc02a80ad0cd61d9432b823900d5058e21d81d9000a3a7c000808f00ee01542f780ad0cda1d9c34186ab0e962fa419787bd02ca058c005817504ce09fc141828115ee3bb45dc474b8cde1d5435080550bda093c79e41d9800207240ec8c0503661d2a000c0050002307461a808f02ae26d46164001800a30740d981c900023002554ced5185920064da88008473000c11c4aa7936a2fda11cc07700aa02b433787550d42093c11c49b58bda26d2551c35d0ac51b5e19786d693a70e942c9859b0a2a17b460e8be1186a30b4440c61b09ea2982000c07700aa001474f80ad0cda1d9c341866b0eca195c130808f1cd200023a5c0770bda2f741278f3b13811b5e04786af8bde26f2299cc2d08822d4a296c5ed14d6298c2ac8a5e84d730741368c34800b023c0aa85ed000a018472f82cd04d614b4792853318ba037c06088050aba1fe2299cf79110114b616683a504c60d84326426b84d610ee0d9874b0dae06d2135c26b000a0b3472f8061011e0554792843f13a610ec196443f98ba037c1318aa3018110ee2f7843a865b17b460b8c050c36037c40280c084db17b42f7832f0c3626fa135c005059a397c047807702aa015479286af015a19b43b386fb065a09ac03b8055000a397c1668f250d5e02b4030808f02aa17bc136843b865e1ef41e8432d980a3174131861718a109b600282cd1cbe023c0aa85e30bda17bc1368aa90c36098c4df8a67087e10ec606832d0a6614b46ff4aa381da31424e9ce5f1103023c0aa85ed1003126c38fc5ef18e6304464c8e2b065e3dc463f426b8cda1d9c37d80051cbe05542f6849b011e01dc64c8c1104d6185c63f46f79102075230bc3851f0506d60d981b518ad0f4606f80c0800b023c00283d106c23ccc0758bc087a300140aa85ed07a2110e24d8c5687a3001406f8aad17d2023c03b815500aa178c2f685ef036a0d844fe8c5d015a19b43b386ab0df603ac62780631c56314407680c1059630140fe8b5e81db02047cc87f881d731745f4859b0b260e940754005811e05542f68005093603b213dc5ed02aa125c326808304f503b61b08f79193210041fe8f35138900160ab800481d714540764005811e05542f685ef06c200145fb8bfd0c36037c4df8801100a030419786f6800b06cc03b805506c227f405686710e921c7c33687670df619ac3b28657011e17b42f780eb074a38ac1e88005065e26ec30b89be800b38ac1d28063036601dc0aa848f000a3c8c1658442891f304406f89ce800b06cc047861b091e037c24e808f00ee00141e983e3081921d60bc887487a306cc03b8055015a19b43b386fb0d561a0c04785ef04da399406f832f03fa0f441e987bd02c6099c1f1808702ea09fc04f8b0e81d727f4047859b0b2614544e280eb01db13d452f40eb8cda1d9c35586830366023c03b85e30bda17bc64c8ab104da0cbc0fe89bb137e059413389b90c3203b4075854709e637fa4e7c081059603021eec08307b900060008164938b17b463989b518f5270602a80ad0cd61d9432b806b000639c24dac61b14d5268e5ee81f715ed001602a800490bb2c0c0fb8c048f9b17b43e641d98bda07623e6cde317411d2e0d48ba08db3034c35346d78bda378a358c8e311ce156447646ad8bde2732353c061059a0302325c5ed1bc62e7a30ac5ed1bc62e6c0fb8af28abf305c0fb8b0e891b0cbc21ec53513a10f2e16a89a287170d9c4ce43618bda1b62163c5ed058d0d7602a84eb1ce2093c1298ec8858f0b542b44285810617b40aa849704f710141ee408f82ae023a136c66b0eca195c60b80810d8a2ff47c88eb684330fe40e48c0c82b70aec1628be082af17b40aa849a811f056c04781570432315c135c26d00ee06cc197826a84db03141b0426b99320b0c7158c73080209ac2f685ef13b215644e8426b80aa02b433787550de60eac1c08c648433056c0478c9902ae38ac6398401010601dc60886c517ee0b1c27a826b18ae06cc10c426b811e30440ab80cd0d5a0b2c616421981061b145fb8e2b18e60864142824f185908660aa82cb04c5055e0ad808f193231fc0ab80cd018a30b45858c5703ee304429a832f0bde27420ffcbf71932166c2c985ef18e6145427a89ca83ef0b2c7ac4157811e31fc62b815b011e32641fe807700aa06cc16480ad0cda1d9c34186ab0df6055c72f81ff1821055e0ad808f19320ff403b81b300aa0b24056866d0ece1aac5fb8157182214d419781fd04d9055e0478bf702b632641fe80770366015416480ad02ae30b41278081059202b433787550d4217bc737827f04f607dc11c4157810219b43b386410cd61d94331808f00ee01542f782cb1eb209e413e8b0b04fe07dc019867301120f2c0ab8010811f056c10c808f071609ac2af808f02b608641c5826b18ba0b0c0418f79036a01dc02a80ad0cd61d94331843d183a0f7c1ae443d84320e2c0aa82cd04c5) (ReplayFast.packedGroup 6 0x8cc76f80550bda01ec00f80ad07f60ff4739401f800205bc72f80550cde1d5433d801f0a6a3c7200fc66b0eca195c02a8b3f006a01a2006c00102aa17b4247808f000a00344fe835d071208cc00f86171d99007e00289fd011e0d74000816f02ae098400f815d07f60ff41e78162803f3cc413f807b0bde01fc0aa817301c23a340ba838904660154056866b0cde1d943aa86630cae19ec135801f1642022457b8067053a3c9a00fc07b003d09ae02a811d16a5055e1eb815704d50d76000815517262df45c48b7900f60ff42af80cd00aa02b433587650cae093c066800100aa019c01c8b84801b00140068e5f02ae0d721ecc36703a10d7621f8233000205bc1ae827b1ed214d41ec427b84f62dca1aecb65088231fa131cc25180214d461a400d800a023c196800c803f09fc12780551cdd00361d285930b3614540008b9316f213d40008b7d049e17b40ab8b8d0c362392002c2c70c2a05542f6849b011e098c006807f02aa0e242f78173003e3c94169802d02b601540028be117ba2fc45908bf700f20ebc78784ff015a2fec335825b1d1100160478263001a01fc1198155071217bc0b9801f1e4a0b4c016815b000a093c2338621075e0d747438b648c433a1c5b1435d83fa01e402a84eb06ba3b641fd86a516da1c8433f4005811e3094611807b000a0eba233ce87169d0016600800503fa0d72006c15b000205542f68b8916f2126c00081c916f607f403d8b7d019a17b40068b8d1d862a8a1bfc4671bfd098e163826304661854047838902b63c94169837f184a185e5f98b65049e3a1a30ac00102aa157e2f6848f893600321c4c15501960334768864286ff0e141fc807b02b605541198055015a19ac336866f0eca1d9c3aa86570c821a841bf83891e1a2d321c4c5ef00fe05540b980f101c201540fe8011006a2c9c1278e7486ff17bc03f815502e603c46008b231df62f72131c00117120b1c047800116fa05542f6849b00022de41278f2505a62dec0fe83f900f60aec06680550bda00341c441d99d3e3d74600408f800205bc0aa85ef06c207645c18c5d00fe05cc0168b1503b2023c1658c0483b30d840aa837f1cbe0b340ec826286ff00040aa85ef06fe123c0418e2b0a670f845c3802d02e5123e1b0859f0b260f7c24743d78bde01fc0aa817301c208cc000816f00aa01ec1fe8535169e047433e87490ce202b406580c517363a6457c426b800200342f7807f02aa05cc070823300aa305c64c83d700f23de433e87490ce209ac056448f800205542f68b9316f210fc5528ed516ee2e34125861b11d90dfe0aa85ed0936164c1b0859b074a14544fe800102aa01542f6800d091e0f1404183e1005a0dfc72d8b93171a3bc4200861b0756208c37987550cde02b40628e7d15e1123e2c983610b3e0f7c247426b81960314135448f8b26166c1d28515000205542f68b9316f22e3421f80df0c3613d404082cb104203020ecc5fb0bf217bc0ec443f80023e2a131c00102de05545c982631e510f7e119831e87af015408e8b72865b08cc7a24285836e2dcc5b2827b8a6a2d3a135cbb51d322c3a133c2c517b9076603f8e8d02e6007c07880c101a6036c0d241658dde195a047c00102aa17bc5c18c0500fe3b4c0b9400d836e06ec5b682331719000600080cd0196023c006816503b2192c1358c2c83b3023c006826702aa07641668061087d099e0aa808f000207640b280c30bde0cbc3de86a683b305940478001018a00340ec8b0318ba2fa473e8c510a6a08e446882530766316a11ccbe918ba166c2c98515189e13d452e41d982ca09840478001001a032c2f685ef065e26ec0ec83a51c5608e413685350e3e378c5d5423983b217bc0478165065e00345fe88a5001a094c1d98c9e83b317bc0478165065e00342cd85930a2a26e4006808f0bde26ec2f689bf0ab200040658bb50b3e164c623812d063d05960478001019a003406585ed03b2190c3258c1d186a300403e8c2d0d8a186c5f089d31846059446a41d982aa023c00080c5001a032c30a885d03b2018472f82cd065a30420ecc001018a268c0658615001a157c0aa808f018617b407689c500c6123c30d880501820b2c46a825307663052076c59b0b2617b41d284f50a2a1fdc530861b091d003600080cd0186023c0aa85ef06c200343218c1d00fa0cbc3dc80c105aa2f840768c23114a059600080cd04a60ecc61840ed86c2000406680cb173e192c60d812d0a65001661283fb185900060008005011e17ec2f685f50bde03b40b28f7902ba076419789bb137e157464c8de306f62ed410cc3671335076600081651ef23ccc62b8e2b04f50596163800102aa17b40b28ec7088505960aa8ed503b217bc04780ed065e05945fb824f1149076600081651e1e093c076832f0bde023c4524165800a00040aa81651d9a0fec5544165800200141fc83ff184a0a1461640ed80020014047815501da3de40ae816308020ff476a8e9a82c717ec2f685f518ba305c64c80810d8a378c5fe837b176a093c1b388b082bb3b3c61a40ed800207240768f2307f6055c60840ed87fe08641428c10801b3004169815c80030004002808f00ee015421d81631cbe3d74056866d0ece1a0c35586fb02ca0764133823918ba313c7158c5101da14d47c183d7001a003c1f1816104d205d413f82831606)))) (q (q (q (ReplayFast.packedGroup 6 0x5bc57540ed8256050c18c40d7837e0302023c04718a2001472f8c05058e317429a800115aa17ec2fc85ef13a2298c0ac8c3702ba21fa023c5f50bf6035c1bd80051cbe17bc0238c25175630341b381a6808f17d42fd80d706f600140aa83b5000a035c2fa85fb06f605540b180ed065e011c0b9807d02aa0cbc02380d91cbe17ec2c5859b0b2617b42fb83bf077a143c27081b504020aac04e8405092508061018230836b164c2fa858b0bba0cbc2fc81b509723254131853506ce2ed20b9c5fb1cbe17dc157832f0b16166c2f783bf09c205cc21e85fb0bee0abc2f78c35176a3bf47d04173840608ba076c5f50bf60dec72f81d9182e0ed472f8c0117360d9c0b98c11019e0ff40d98ead0bda302c02d80ad0cd61d9434a80ed092505ce2f6846902e5058e1638004808f17e42fb85ef008e011437a8aed07ee215442b83cd10a5055672f8001159a0b1c0aa40d7800a00040b180d715a9058e002800102c6035c56f4163843200140b180d781ae0b34100416380022bac0008e5f02c5086600282cd1e49080617885fb0bea01ae1908378800b001403581c9970200040a18abc800b00142cf8593063e071c76a415b810237f2002c00500d62e0c5bc815b16fa2dd40678b8900f606b402c8b8d1d8602b433587650d763ac40008abd04a23bfa035c06b039230dc0fbc00102862b520e4c06b000a314403b8ba10352072479981f7183a2e840678be900b20ae462e85f50bf60dec2f782010102086413c827d04fe08147ad8e6e843302fc76a4201819e016415c80ad0cda1d9c3558c0503fa14d4134875b11cd07de628800115aa315c23483bf18ba166c2c985110a5907265f481f7039107fe169856c83ef17b47cd8ed483932e840d4807718ae0fec0e48c1d019e016415c80ad0cde1d543508c0500022b5460e82b900b217b42b184eb1db209441df8c5a837311ac6ff416f8002058e2f7848d159101ae3e5816f0b3e164c7cf8005000201ac0b141b58bde266c4ce84690a6a32620d3c32f133d05be00285ed02de126c03540ed893a0752035c5f50bf600141bd806b01da00042f68aeb15823824572836702e7186c4f6416f8002058e0768acc82ab00042f78aeb15922b0429a832f071501ae0e485ed1f361f2c2f6849b0bea17ec002837b01da01aa075c131063d01ae00085ef15922b345608e09065e0862002c59f0b2617bc00280b7017e069c0358b8317122de403d8059058a3e040478b93154a07dc13c83fd16ee2bc413f803d01d6007c0638b75037e0c7a075c3e5170901ae035800115aa0ed4075406b8b3e164c18f8155000201ac56f41558b3e164c18f815501d600140df81c7076a00042fd85f915d638245728ac104da2b240fb81a110ea2aca0aacf81000903ae03b8005034e3b6c1b0864d13fa03ac6288be918ba313c796838502aa2d6c07381630a6a301442e8aa5178e00f400886410ece19b40568441018e08020b1c59317d20d8462e8c4f09ea000456a859b0a2a17ec2fc85ef0472272c234815918ae21ec61b81c102bb04f40cf415597d20d8462e8c4f09ea164c2cd85150bf617e408d81bf1f562e8423482390a6a301442e81f702f2068443740eb8b26167c18f800506c2167c2c981c701d605520abc0d7018100162f7800501020b2c13e802107a105562c9859b0a2a00042f68ac715d62b74704888115c903b67a2859f0b2603ae0988316803f3b940464005800a0d840478ed5036900162cf8593000a0c7a006c61906560dfa002c00506c2023c00f83b50019007e006812b0b26166c28a800d0bf617e42f7801f18a22fa46278c5d01d613d429a89cb02b23b8c43d401f8bda0cbc00f8c850c8a186c0ae401f8bda126c19785ed0bde007c29a89d50c3607fa00fc5930b36145463d8c9908d20efc00f408f9f0a0b82035c131187d007e2f7832f04da26e45fe84f1193d003600085ef15aa2b7c575832f0a6a26ec76a8e08800b0004564812b181a0d8460b83fd17ba01640008ac901ae2dec0028ead0bf617e42cd85930bda2e6c00680ad018e2be403e8045077e0ed42888f071f4e304424b84051dc6026a006c5ed0936305c1fe8bdd180a304423480ed0cb5001600282c1057e2fa2002c2671809000600081550bde00145c1807f02e600b47a58001000a05bc0068be91cbe301429a82c718b9003600080051ea200340dc81ab0f9a315a006c08f000a30740008b830bde01fc0aa817301e22cbc1c48efb0cae1d9433582b900f601542f680ad07f6110a002c08f000205542f68005001a397c0ec82c7091e38ac041800102aa17bc299808302aa17bc00f806b02e600b41f0406b800205542f68b410882126c5c6401f800201541198b7d1d5a2e4c0668401015a19ac3b286571555003600081550bda123c047815b000a38ac1e28001001a3b345c38bf1019a08cc1278620801b023c002859f0b260f7c0ad800d078a000402a8b9316fa2de47788401019a093c4e0863f001208ea006c00102aa01542f683311cf600b472d8b8516fa2de45bd8039019a093c03586570eca1a7c79e4005800205bc002800d1cbe10fc1198285000a003472f843f0bde01fc0aa817301c2023c1c482331dbe01542f6801f16ca303403c8157015a3de40aec49b18fd055e02a8648803f00140068e5f087e17bc03f815502e603c4070808f0712) (ReplayFast.packedGroup 6 0xe4066825b00cd1a4623d81a48d1b00e41d5816500d11a0e022809a8d030b3c2b3467f838603dc0b545098aa60fda0fbc367035a07da281c0df05d90e4601b8066871f140c28485a686e70e441c785a6855b1a8c7884195832a0ab41b7c37306de1842156c193096e0bcc04b840c854b0a9415646438c861c5c236467d80d219ee333808a85d30b3c17440d780be035a33cc0df05e119de25881f48ce711f430843f385ee0cca008ce1f0021066606a819907e6026a112c4d5044919c621081088cdf10844f142ad87ea0272154c2ad0c1a0aa204cc0d5013119b6273861706d519ae3178e12863b13942ef84a0862b0c542cc831c803f01d400f46658bca3bba32dc0c71dcd18fe02d863e8c9b01d4361464b8bca37b20b7c1ab02dd192603183d08c8f06ac78c464580ea19ca29fc5eb1e15019e02a806680db0154036406980aa01a229ec5e70a7d14ee2f3853c8a73179c29d44dd8bce14e223ac5e908e911c62f4847088db17a423643d58b5613720afc07702bd023603a808c84d301e4134416180ee05821d5c05b0755022603a8088847f01ec1ea405980b208fa11dc059047508f602c823c87a701ec1e9408b80ea022a184c5af06110c2e2d7830a884f16b421344258b5a1092183c5af060d175e2d485d68c3b179430e43338bd60cca239c5e908e511be2f4846e867317ac19c43378bd60cda19ac5eb0669176e2d485da884716b4211461f8bca187a26cc5ab09b1136e2d584da8c871d743a946418eba1cda31ec75d0e1918b63ae872e89c71db4271462b8eda1aca314c76d0d19189e3aa869c8c4b1d5433b46218eca3ea2235c76508d518663b286f88c2f1b9c37246158dce1b422f9c6e70d95178e37386b88bc31b9c34945df8e521c9a2eec7290e35171e394870e8b171ca438445878e521bfa2b6c7290d2115963a687428abf1d3439c45378e9a1bf2299c74d0e6112363bc848c8a631de439e452d8e921c4227fc7490d3513a63b386ea89cf1dd42f944e58ee617ca271c76b0be513863b885f2891f1dbc2f9448d8e9e161a008c647002111ae31e801083ef032c02a81f683b306a40ec44678b5e3cda221c5e90cf110fe2f28f3884230204108443d810238d2219c5b10b8d028603e80a0813b01f404e44318b66138a123c061048d09f6040827c84ef020413b4275810209d2217c5ed0c5910b62f6862a885717b4313433f8bde0cfa1f0c5ed0c490f7e2f6862887af16c42ee43cf8b6a10b204dc07d0135026603e8098813f01f404f43cb8b6613821d7c5b309d10e5e2d984e4871716cc27343898b6a10ca1bfc5b5085d0df62da842a86eb16d4218435d8b6217821a2c5b10bbd0d062f78344867b17bc1a043318bde0cf2196c07f1bcd05b603f816c82d701fc0b5417180fe05c2000c0011e250cae0008aea85c3000456e42c780022b62142c001159909ee0008ac884f30004563426d80022b02135c0011565099e0008abc84c7000456a42398c621842119c54f0c210866263839683ef27c403341d980ee03940bb815e83931d3435a419d87ea12da0cdc19d0c1e066a0dac2bb019e0d9c16e41a7896238620c3c063075d05ce75c86d482ab070424c411d8c02183c1bb40ad86fa180c1ba400d8eca1a02002c005001a3db2047c07501920a2401e8088801b05540028001001a050c56f8ad500f606f4746818702ea3a6411980010bda2b3455d8f1b15662adc15d8057036e00ec04780890cca1d9c33680ad07f6378c572408f800209fc1418f3115910036000800d15aa051c62a800502a63d440008ad5076a10e4627400d800a08cc000800d15be2d940a38c7d011e071421b8c7e811f31f41198b65086e3b5463f400d82aa023c72f81d90bea17ec1bd8005001a04f40a38173034e07140e4811d175e10dc5d8411d836e397c00681b5019e0d9c08e41c987f63e3208ec05700f601fc2f7811d02e205d474741b5985210dc616411d80ae01ec070811d0cfa1d2433880ad019e0ed476b8c2c834f00140aa85f50bf60dec72f81d9001a05cc03f85f91d1a069406881b5034e2ebc21b8ed5176106d603080c105aa0ed432641a7800a3a340ba81551cbe07640b981b700ae01ec0d380cf06ce3a3a0d3c155185210dc554417380f6055472f81d90bea17ec1bd800504662d145a98367034e05cc1fc869707962d8a0d3ce5f00b61f445b183cb04f5003603d823300022b347818abb1582015c0db8367001a2adc07181a7038a2b941fd8eba834f00041198abb00ae01ec2f68e8d02ea074434d87490ce202b41fd849b15c900360008ac9159a2a842fd85e30bda17dc2f78f2b01e22acc1578e5b05063d1c48381c5121e23fc2988537001a2b920b9c233168a2d4c0d680cf06ce02b433587650d2a07540e88b69093e05d45b681c51d1905be071811c82ab0014119859f0b26055418c41638562057606982f082ab023c16680df06420bc2076c00115a1023e1968004808f08846fd4005800a397c0238b89011e0f2c5c383f9070a03b40e48e5f1d5a2e0c5ba81ad07962e1c02d8b7b05822df406780ad0cde1d5437983670bea17ec1bd82d500c205541018ebe82ab2df416a8e5f16f617ec2fb8b7705560a04443856504ae14045c840ed808e001472f8361011d011e0768c3701da07dc02340ed808e167c2c980ed000a397c163800115be)) (q (ReplayFast.packedGroup 6 0x16ac5d84bdd839a05fa5edc20b05a209f25e9c3b30a2a14aa5e7c5c507bd2f360e689fe97832f0443f4bc7837a07d25e0c54310ed2eee2a18a709763179c2a18bb0977310945dac58506112ec625f870e975f17942dc86b897573d942ed4ba9904a150c409494b8bd6179c4a54ba58bca179c4c94ba1889e1ae25cfc9850a86263a36ac5a90da91a5e302869696ef032c0e9408d8a862dda01ec03d01191d7606a875c8d3700ec34d4475882a11d2326c0330c99192e2d4864a938b11dc4e24b4d838a05b23bac03b16990f562a183d48cef03543ba41c1838219da152c0d5054905be02b816e97370d1c19f41718bde05c45ccc02d172b39ec00244fd8c662b1a106c4fd04191e762a6879c972707141964199809606625c8c62f1c8509d61688274971b16042394b8980ee01e436246bb904e1aec3d846d785a6030235dc5af0d76179c2a087a109c201d403c81c9052a086c3cc46bb8bce15042a888150dae1aea5c3c22305292e1617e83169707146c10e854b0e612e0601580170461003e066800e96fb169418d463f9d0a01a204fc0d5013d0afe14081b4801f003c31f41fd83fa0afa5bdc63107bd2de6027811896ef0e6c1ea4b7596ea2a1c2a48a1e96eb15142a18a1896e711dc1e74a978b8616f42e08a9696e3173c262850e8d070344341422f840a08ba5b6c4cd00612da62dc8e630c3910f6105843c96cb07941a7863306f108362ca858d0b3616841068b63859a091a5afc54909b11f9e226844f0fcd2d6e24081a496af104c21147238e061c8c2534b538c3a37ac2ec4b4f8956125237ac22b0715171e2de84450b8e1bd25a6c17d018e022a5a4c5a106e90236144808c968b0d2c0b64b418be60c2a59fc5bd0bb12cde2eb8e5306112cd63b586cc966739ec2844aeb8b9a2baa4eac9d51e992cbe2bc8308964f12fc2a184da964713142184aed95da32d23c9c793039a1f5a32dc0770cb52c86728830a963311f41ba4b158b721872589c3571ca92c3e1c283d296171d644f6ce51060d1de64f685da82cb1c0c3bc400f801e000c0b24b09807201a41d08b0789d21962581c5511c452bfe2a8861095f31044211468d87021a3257bc249049632e257ac9b9060d2bce7b782de95e30c942328af11b86018c6de805f087234d2578c0bb15e218bc24c4af181760d142e2849895df36f427a8dca8f03185c3c04aed849232ea3a1c3510e852bae030805f05fa0c7a572c06300c22b7e262851295bb093c6d34ad980c2017c18a46978c121a5a31fc63f04752b5617e8ad186920cfa566c47f06f902ae1d580ab04752b2600d8023005200bc20c837e958f17342154ac18696381255ec3950b4d0afe15f8058957703c472c4ab78aca1c62389c3470e9106063898180956717bc1a38610956318e47104aaf830e0f0a440c4bf09b115de2bb857911012ab62e68874955716e42ea4a5d898a2972554c48708d92a9e1a88553012e0aba552c5af13452a8e03e807f03ca066a550c4630689297629283ca93e31edc08287949163151445847658eca128a008c01102dd1f7e2a687de85270b5c14949ed8eb239447a649d58be61d8c2ec479d8a8a1e724e9c07d002a020401382310561272e03e8081055e0aa42a88852938b11541be49c189b626e629986c6920f0d3c03e807f120d26d63cd851f102d268e1048466933b1d644cdce5108cd243e25f84da920f11ec0f681a08fbf151c3ef48ff879a11b246ac413084922c625f8265114b0f3429d4881884a0c2443dc5f30e1521d631983de8d2f1a5c158486f89c214cc26c485d855e02e405782f090a70054013823090470994410c6d70a71201641485470f451f362f987cc90030bdc7224667890e11ba322c03300d2199c32247f780fa01fc23d81e70341194e32984248fa302e405782ec8de71bcc247471b8e36108a3e6c7630bad1f2e6888d4b02f633ba3dec2d10416091a3dcc2cd0eed0a362d78e5109c60a3418547798e46128a3bbc203048d1dd638f835101351dce059840c8ee3037c20640d381a60a6c04e476f81b60704060476d85960bb23b5c7770ead1d9e6fc85d687ab12fc1ea46879eae11ba11fc46907a506c629a823e82bf1a1c334808a81cf06c4073815e8ecb177c2724671808219c233ac42100d219d4084475d87ea10323adc0f91cb11d562e785a68ea70adc0fd828104d11d3e20084ed07551d3629c874b84c20cc2179c0d301390bae17980b505d51b8671c86e08e930bf419847438902025c0d2473d88c212e239cc995113a147c4c2473783e20de2398c4bd09b51cbe208844b08491ca62ef877e8e4f1c341be472181aa103238fc0d501391c6e2c584e48e23150c35d4475891611d2387c4e10aca14ea386c5a107951be622686f908491c260f683788dff15b427246fd8e46128237dc48708e11be62c586f58ec21762379c70508491bae2dc85d88dcf1324263803083d70d2430841db83d6076c0604183820a060a372c44d0d711b5e2b284e08dab1a3c2f08f530da3139c2b985d88d973d942ea46c585ee0ce2361c20504ed1aee03d80790d551ae67b285d88d6b01dc03a81cd03011ace22186af8e2e3d4c2ec46ab897e14ea352c41308e51a8e03d83fd0c411a8600b822a8d3f013c118467781ba19da0b2c3ab02ca019a34ec1c101ba030234dc17d01111a5e2d982308d27) (ReplayFast.packedGroup 6 0x179c52947558b6613143aa46af879a1aba533c5e714cd284636885f3060e15fc2bc86b88ccf104c3334913942215142a38912942328442a6892c9e33098404282949e0f3b642714ee3948e151c48f4a2f8bd2179c51740938902153c00d80931df53b1e16c83688e37104438d401d80fe007478c4aeb888628c24c9cf0706611bd603f833e84e7153c7678ec70dea2bac240854f06963bec4c9807d012616641398330932712042a78efb1e5201f40498ee31e1d09ce4c980bd04e63c3a794c34b0b4a3c3420d4ec78a9e3b1c37ac02f0036131c37a4ec7955218ec240854f1d8e3bea793c5a909c53c960a98b9a92e717a42f389729e47122424289789e43287c4b08975131e3b944cb4f1d913a14744c54f1b8b522eaa763c3211d8d257e2a6895e9e330cfc19e80811e0d2e6e2418b9a9e2701fc040833c9e1f0d2c78380311e1b05a419f4d4b8b9a3bbc198812d1a953c2e22189289e0f0c0c18280309e0b01fc03e81a29e0713241094eff9a9a0d9c6b44e458b5e39125cdcb9b10e93bf62f485e714c91b463b186d09df739ec1fb4ef7892a302a779c2cb04ed3bc6169842a9ddf0bf42e68e6f063d3a062f782fd18161734108c3310422169a084c1091d02074a773c5a518160cc41698ee69ddb1da47208df09dcf16942cb83df066217fc4c94ee5879a1602771c5b30bde0c0c26485a69dbf2a6c2a389449d6711fc7594c4b890a312c6ef4a1f943e15142a389188e9b13042ac874c9db3298c2a389269daf2a642a389429dab3b542a2854712353b5649f854d14413b4e7428a689da3287c2a28a0c9d9f11fc0898ecd88b60e220f4c1e906f539a6734846e9d9711241c44ec984360c1a497c547125d3b1e50b87130312264c16580ac9d8b122c58a4ec38a9e2972554c5b30a9e2b022c0c5e70ed2390427085650df62aa40a985810a76098419e4ec18912113c5b44ebf84ee0cc275cc20704553ade0a9847298b7105462d4eb388ba3a22533c5e50bd2299a758c15312653abe23284329c7b17a471e4ead8dbe0db20b2c44b02c93aae2628ea78a2e0e5a742c34b05fa1724198843d1d093a862a7838a9d3f352c3894e9d85120c2a50fca1f0a9a24f274dc63d0e2d34463178d109d33054c50b4e93950e152c49e4e8f8d9a27b66fd87590b0627b257ac57915e93a362ee854909c93a2608983889d0f16bc34785e11c72139c2bf83089d0b0c945c24e79844608844454e75890e390a739c135071139c61118221112139be21e83309cd716a435c46cb8b521b2a484c543121127064e0830a9cd3054c19f4e678b6217bc17e85c90b4d264e4c982769ccb0c845c24d358b5e138a555ce311555220617e83408ecf150c3b38880996b0b5c69a4c03996a39e472148878446088444349938992300a327c5ad14ce264c4a08a9d14fa17a42a5822308a2193a70fc5f31c3d398e2a48e5f87361c6a560c5ef1581396e2a384e49ca7054c1308e289c8715642df861c9c7b104c38d4e35843a37ea710ce391c3f15e418346f388a21bca709c22318e524262a389089c1f16242c6850e9c130bd471446ab84c21aaa702c221112537fe244861c9bfb113c51a49b993720c2a6f6c5e50b7231ea6f5c51f119d379e2ef848909411c6e2d6871a9a9710f45c24d3583960db24c6c9990ab226324a8c95112b134462e283e0997701340504abd83e212e22c3c42107a90fa61cd85450b5a13942478bb10b0e18b41f4828701190e4e1c98abc96832d042734cb984460c2a48ac543122932d6260855909b923ce2a3854511e5285e1a3893385fa0cfa48bc9330a96152448b49339266153450b49158a8e151448a4c9988a232560828c249923013404d4c8988a230962bb8c2492a315644a84c859ca617525cdc5991735320e04282b298ff08844644c7d8b9a0f7a5dacbb5084d31ee2d786b8981f15146074165891205943974c778a86138a639c5e7097e150c636ce1d09b531ae1c98e7a98cb11f41be84171cf507ae2f781ea98bb394c2ed4c5b891611b2332c5c109161992394c7290941315e2d485ab130d2f3e3178bce98ab20cc244880898a316a42d787b4974316f45d04c4f805a39ea5fdc0bf17f5312e38a86fc8d8b054c3624407880e0302623c5b10c6a184258ecb1d0bb11aae2a186aa987f075c0604c3781fe054c0d14395872a39ea611c5e7098216ec3a88c2298171734217420f841e0fca5c6c5eb100316bc400473386ae1b3471e83f28e1f109c2c587328ae33d3472986cc8adf1c3c2b785710a762adc239470f8ed21c3c7208b8c97f709f40178e7a8d5f16e422886af18151df65fd877c986b1474465461f9c92187a618c319185b070c614c0f702d930962ec8bb98eb239443818bb896172c2c2ed4bed8bca2fb2611c7590bad30763ac85da965f138c24787591c722cbc2eb4c1b839a0612193c32706f1305e2ac8a76982b15645214c118ab2262a607c4c10e1d303659087589817104c554470188261a94380842290e304144384b35890e2cd2603c6e106d9011e28f8046980310446004c05803608c237cc4110df11dae3b585d8980708141c54723889604140e687230e5d300608286f98b7a1be25fec22907152fee7a986cc97ef220c0828a4c97e716a42d6896c97e306f40604bed89c61d64366470f8bce1c3a5f4c321062914fe1ab853e97c3))) (q (q (ReplayFast.packedGroup 6 0x150c04583e9088e02342c385b9008e1acc44585430bce16ac111848f1c7218b4235464f8116193c2dc85430bce3cea359c0471189193e04583e9088e02342c3c5430bce16ac51e8931091e38e43168586888f02344bd808d11ea111c32785b90372226a331c48b0ab9193e767808d07d22602223c08d1d0a25fa1f0cf4f088d0f4e2c2846e811b02341e9834b07c11606209855d8eb21c5473441b9897e150c0dc45218b721daa1f0c93302a60e62046c3d3011a16e42f28975089e0f84492854318f50f86227854b1e7502360468a6b08fe0d2c77785cd022639cc79943d589060f821e9ced311ee054c74285e9121e16ac792439d8b9a3cca1ccc44f0d6506e628f8e34811b022c2d483e91d0a299c046864f0a86139c27085f30a6606e444a8996837324ac2c38978811b16a44918a4b12de37ac709408b9d0a09cc5468e8514fe3a144a181b912163a1448785ab07d21b44290808b14ca1da47208e990ccd022e742890f0a421b441a58175065212fc3898261087a0e64046808a8733285c0a9871304c225dc33387190aca14e44c685cf1cc9022e11185ab09c214cc1ea839d07321da42988e4109ce17cc2f184bf176214e45c382910aba03240458663001a18641e984870cce39340ec830a8a4316ac36889990446139c2f181e50e260c8413080ad05ae0a420dcce85121e16ac1f486d1069614844a3893f125212fc0dc85808a430bf4742890f0b560fa4368890b0ed239041a58521153a299475886668a430d2c742890b121e0fa454f808d0b561b443b485310e9a13842998e4109ce178c0ba8ea702a6199c4bb89eb0446384c1ea839d0e96088c7688b8705221484064808b1dea1cea046c5ab1dca02341118976921f152c2a1893e92173a14526490984e629c21f4c90904e60fa451f85a914b23a4c79b490987d209cc478ce851519161e2d5854b044632e42c38a10910f054c1308e090ed21774298846f110e14e244ac4510b5628442718e3d09aa3072443c4830aae10ba1f4cf2907d11d9613085570a710fa61f482730eca221c5298e931cf216ac79e8e21091d221e1f48a390eca16ac4bd85e70a863cda3b2ce8514fd0fa61398e9315d616ac1f484510eca28441118e5b1e6d1d9657583e908a216ac742827312e61ce45d543e9910e2bac22583e888d70f54210830a87d316ac7428efd06960fa427285dd1d0a09cc1a582fd0b9a24cc7778d4b1e66054c09a8f0b045a0bac1118eff1ae90fa677e85ab11f625dc22589911c1212141f4858b0bba1d9479889630e5e072c0a9848108d5221e13988870a962424485488795d627ec742827308a20d2c0ba82fd0b9a3bbc6a58f33026a0c440938131045a0bac44a88871ac232ac6a68d0b1aea35a401a824f03ed22564788953112a1ce42de821d121d27ee2d58e85069627ec2f3854309ca17744998153088627aa575c27306963a4c517893302a616ac575490f8baa37e44874f3d9bca3cee2d586b89ca7394c6f84f3997e61b020f4c1e90181245e20a891708dd0fa62f383e89e670bf47378b848d0f170420a848b0d0e392a796c3cd18b53c361a58f0c982f305c5404e0584463812790c153033d381670288fc9da3088c16c829083731da472085c1088606e40a982f5067d0fa61e683e89d273a4c2a3854312693a6e25f85389d030c941a24e5b8bd2179c4924e298bd2179c5314a598bd2179c52c4aeb89ca17745754b57824e04b40cf49179d36111a383c3931cf51c0655b84dc8d570f341cd8b570e021c1c0a985650d5638a238dc39b0e35245648a8916830f0dcc0c34c738b5631ca046c5e70b5a387404642118bde0842704c5e71cb51ace2de86b2975f16a45d74bf39c8211ba505c5e90bce282a139ce8504e528ee2418bce9457153c1e54969864a0d724b2c02b005e106a4afc4e30ef61872368c5e50bce2a72235c0ff033d09ce1398ecf08d62fcc479895f12ee3b3c368896492bf3b3c235895f12da09cc4b1897f17e6104c4c884851c05257e139846b1d9e2fcc515895f12e63b3c4b48e8111e6256c1e684e50bba377a1f0c55707c125a67678e8112d128ae139846b1d9e2fcc4af834b1e41257e767896711e61b464b98f3688d709cc2358a6912be1b442d78e8092bf1b442d78efd1daa13942ee8a7f1e5a054c47bc2fd1d4d1b467678efd0b5e3b5427285dd1476292450483cd1bbd11ae139846b1da223dc51584511da216bc1a5895f0e92098436885f314c6179c3b4848f0d7214c47a985750af2176c29c83070a2e155c10a8ac70bfe0eba4afced108a216bc533848f1ea638e47048f330af216ec53084c512bd3cce5338c7a9c1316bc7688bae94573b3c51848f794a63b3c51585af1e6d11ae1398e0911ed0e8623586e9074138267998e0892bf176c4af83069dcf13141cb4e818bd20d2c2d9893302a6287c27285dd1e62120c7738e809e67287c7994e0994f6244c20985e90b5e0d2c27285dd14263ac46f84c0f8982303c24682611c113cde2de86e49e6b120c1ef4ea786960cfa47bcea71d9e23dc799c5e90b5e0d2c49981531e4b13942ee84429d4f3b3c51c4e3188da3c94239495f842a3a9a488ce310bb123de47b854d0a8a247247bca050a8e2442479c8f312be23da798c41308dd3cb633386a514520f3454e4f2b882637c2794c713087a17347324a538bd2) (ReplayFast.packedGroup 6 0x19f62a288bc837b09bc023416b837a05aa33ac0551d4918fe01a80e502ee032c0b08a4900d1061e1868313030d18f61f2867c893f127c0d78b7681ef03dc5a6461d806a19d2279c38108420e7a212c0d507de026c00d83da87c3342c36f43a988ca19aa1adcf4d06b321ec39742f9819a019a0b7c5bd13a902ee2a88a5c80a7032c0b780350c7d00462e480110fce00445f48597101202ec0298792839f39247a640bb97d200440e78e150b9a202405d806300be311c24c8d1f0872355a0e7c0110b2e014a074c78112a5014e2248acd101d00462e684250fb62bc440485b70022352c3f78411088a18f439284a0802310943ed872908b61f6c578842517d21f5c05d84990022173c40f83a900c2017c6938729106e1ed43c188090fde365c1ac835b062a05140a08d511a1e073c0818bb080231f6c5788425106e1ed462888091a961fbc20885e50f0616dc02985cf103e0e9c27a84f30c3a0f843bd877f0e061d442ef872f01d20be425181070021352e21287db08b61ca605d849915e220dc39488088fb7172421288090b9a311a3ebc8090fae2bc42e284890fb5109621288090b6e2442685cb8b19712fa6030805f17d131560ac8442884b173462a40e981d2038c21247e78b2e02c422487e71c8e103265cc2f7066932de06581d118af3c5c034472980c601846cc8dd50e5216dc30e84f50b9e207a623c489106d30fe70e8b5e984717ac17b848c983b17ac2714c0f996213d465e46538ca61752603c7590e062be25f9c55116920e2a407c7e70fde112c40748d7812e235a26ec54309b92f162a18e9a807b032401e469b818e1a6a51ec551147926fe2f289be954316bc62b45078b9218d41928aa086e70dcc2834bb180ae3aea5d5c6390e6d065606a81948007019c001823a85170a2c5d5428d980e3d32145c5f105160a347564bab89c6123c36f8e391d3a0db2173c2e705ca03025d0c45509712e1e2e58561085510b6340842c9707175c71f846e96e704147a64b6d9cae38ec7a64b5388560b4c316833d01f205b257ac45716e51dbe167876e957b115c55e4aeb868e0de255bc1cd09452a7654c854514492a2615982b105ca09f253ec0b50ad1299603e808307ed00761a5801c81a3034404e4a57898e0f2a525c5a30b2a0c62524ce950cb1142e28585a6948b173c2894a3d8992089c2184a33837a3962510c4890639187e1ab861f08cd287617b89c0843f087c23346e184361b824a7c5eb129d26fe2f485eb137d283e20b83748af315e472549fb86ae3b1a4f5cd9f1b520a0c67749c186ae0cd24d9c611178a0682350c5a3079500ae01586a093330f6c29ac4c7071509a629a8268932300bc5ca498d88ae0e224c1c5a1071525ee245848914ad1946328830692f332fc6d4824f1b1d25be18b8135063d254e1ab836a8dc33b1c370846692a336dc6e1861b1b8d083e132820e927f173c18085a69263086c233430185fe0c02495c5a918450c06180803092530b5412349258b722d4a19bc3571c963a8c19b492392a2254a490ccc31b5a093c6c9490f834a068c0eb8e58921726cc233896e9213169418b433386ae0cca47bc1c7062903d607980f50b4d23d60f18c3e8dcb1b946c08253196d235e24085088efb0c9418b420f88ce0d5c107476b933a1b32372c25104b632c2355c5a90dc9022e3be8b148047011c011844911ae022a0dcc2231381022e74980230ed60bf42d5834b011623d40dc844d148d06e653386aa8117008c04581b9089a247a0dcc44d0b7a06e4465408b9d2623d43b585e705fa0d2c534808b153d23d60118449008e18d42e48e808ed70d2c17e86f5008e18c43a48ac703920b4c3b5408b8b56022a478c519131522561118e8e910f098444a40238046221c02388d788f63a2244ac3c50a751dae3b58272910f008c22b804689bb12fc26e476b804209da35cc0470c7207b41a5806a80473a4c01185ab0b7a38a435c473b8b9e144238dc5e50bce292a359c51f116d008e17e8022888f250c11189948047008c74284468d572a740458a648d132fcc3b443e18b820f8430e4447953e1b4448785ab0696022c53441c98696059c19f4023804624541a581c90b8a1a2420a876b0b8a3bf42e585b70b560d2c38d84470d5628742708533170622fa223ca09148a0f34223876902a6303a0e4c02306961acc0e4873b0ed7248449f86ab12351cee3598023039210542f489150b560d2c38d84bf1266221c3a4471b9492397c51046b3804624540e48efd14661c6c50741c98696011c23d85ef0aaa311a011c5cd00463a142f4890f0b561da47208415008e18c475381531e6a11ba011c0230b56011c1a58e85121e3bf45328a331252382427082230822162c0e4842503ce03fc3a48f190d21008e01185c51329008e4ca834b008e18c42d886f51e1a0cfc011821108551a262e28a688047059c318834b0b2e106c01182730c5b3bc4198427388120302045c48b0115011e0238909008e3a14139862d1512113c1398e85008e18b454485bd130629647498c7a8c5b09cc749862d0bce193e2d48ba08c5b09cc02388f08b0f0b2407286888997137455b847088d711fc1ba44478bce3bb21f4caf509b5011e7678046811b132c5b6408b882a13942ee8e68808f111c0468047125a088c2a5808b07d229f42dc8e8f0a3e235a023c64f097e)) (q (ReplayFast.packedGroup 6 0x38f671a80469c7711747404e358aa62b02719c9a3071538be7178b3e9beb0c946fa4e218f7a0cc2109c2430425387623c82389c2b05643444e13882623542378dfb81fe3c826fcc55303d52bfe2d98afe957b11dc55e4df58a4e3aba6f5ca930ab22a624f3c4c10ab213e2430c9e7020a21826cec0871bea0a5a6ccc21b043a26124dcc02b16f11cc64dc8730946b35fc1978d868a6716a47b343d387a621d226dc5af09c2139c29985f3146a136a6b9c99d0dd535ae08f831e9acb268c288477b889e2cfa21fc357087d1dbe0d581d287a718cc1bc83770ede10aa19ace550ef62e2c38a83d3066906c61fe81b0956718e45594d638b960f7a583c25909aa01b458383a29abb127c78b89068c3b039430e423f87f608fa26cc48f0af61362685c0f102d933ae025809a96d3145428985570a2e2da20b0c97b1505057e01f80c702f2057c0b04ce98dce0e5a673c12105fa0c625afc39b16bd335e2bd8dfa998f0d440cf414d809e01240a64b45968a0cc24bfc97f19d6335c1408ce6998717fc3068376995f28342a48a5a94a312245284ca994aa12245354ca794ee121c54a4ca5838a12525b5c2fd0eb52d6e2cb85a506311c2631c834f0e112d1e2a8838a95db16542cb8e2c8cc710543314aa382161d0a211c4110736108a4dac6010bfe02641fb49a38b46165418b4799819e1e624bfc97f1b3a0a1c6b5497f85120a0c6b241b1870606c215bc03704aa019c32f86bf056d1e6615e8ee08ceb0c440a843d1859e0f42256c4ad1c31142e3cc867484ef09f456882768a0b1414285496795a210f41a045038596140a17cc24f05f124860668068920f032c0344269858609a2281c2990a051a9e0248231098a1fba16fc0df0d4d036e06d80d6856f0adc14082de82af01740ab48db835a0aec310423d9d0608f2463cde511d520761a58b5a8f8f179c3e3480d919e0d5c451480586920cc23eac36715a51f1e2f485eb13751f0e5e88b4708722f2a3a7c3810e9d08062d982008c8b031432247a380960462129c5b10b6a1e8c129844b089e25b2129c7a30b62094c4b347a38b6616c43d18967089a29cc11088da8f4716cc2d885b50896113c4664791918e113446f4701887210d45b546f396c2342c6374253889a25fa126c24d1ae6364c1258cc2849b1bcc129824d19511bce6af82591961077e0ef84b88dcb1b9449042ef95da1bcc6ae82ef15da1bcc6ae8ca68de72bb412b8259049a32ba177c251194900966cc89b50ffa17a46cc85a9017202bc041807d01021c0440e88050faa0f8c3f688290f46104c1e680250f86358c3c88ce30f661f1c1448d9b05de2a8c48380ff0de620323e3c81d0e021f543fe8829079a00943e388050bd236642d489a2804b1e8c3f6808300fa009400a8ce90f6604643c88087198d33a61a587f7008d1f563f18ec30fa9207605d87d59b321e6c28e881c8e0333a438087d512321ff403f8ecf0f22285c3e147018e0233a628b85510e1a37aa380cdf9022603fc6cc836512321ff42f485a9017202bc041807d01021c0417787b30fc620a43d18791079a021c2478ce919c638e4140830a9bf3116c3ce8df907111aae2de86aa9c13021c08281848f871e8c6b187c30fc524662a789189c0f09943e1c08300fa020403f808719c633341e681590f851c3638689c49bf3182c6f5c0af081a246623e8a648fbf11ec11c479d88ee2632380c7df0f3a2462236c3cd0a8a1c042364cc7820a331a6eac3470de936de2a98e069abb094c12d82591ab936b620a846e9b53145c4b44d9f810201fc17e83429b33145c41889698b9211944b44d97810201fc4404d8582f2074a6bac0b70931358e3d1882904ca1f1a6abc2f105512d2623e8b491d4135462f3854509c532b628f8cac83d30d440f442398bda08e26a6c1e502261d0a6a5c34906f52ff62a88bfc85f713241138ea082030bec08083089a1f16cc68748f191e22612693c12f0631347e3538510919b290411088cc9a1f0a841164a358b060c1a4b3c5b30b6a28d4462822112cd07a617381e8996f152c65b423b83f20ae411d49f18766319a3f8c0ff0c0e18242d885b51e0a27c43f844f3808213ca685c439086e31c25c9c5cf063d132e2a283cd0995084619d8b930421317607f8f4d0892317265bc22307d1028602580a0995b08841f44c518aa210c2623c1c5067d2bb66238aed1959311e623824f049635aa623cd6304aa361234fc2030d3d22562dc854b1129301e2438b14821316f42428e3281c7038c0d5810897db11ec0b640d1808a03425bbc04d0e3d23fe20a88fe969b153c1d74af18c12181c0cf49098b2e2422566c2d304f929265248d731b5a09246c94a499492095c1268d809493359c1288d5e93db11f41c4489f8b5a138a41bc519106e23aa448c8df113e088c4484987843608744c3451993da237428c88e293db147428f8a8490f7012475c4837951a146c549481f80660222133c1ab196d05c60b88266870b0e141fc83aa901f00cc034480980f201dc66646f783561bdc78847ef809208c411587e78aa20f2a14dceeb0536084a291c4c50a4610c2106c20d0f720e2a1f4c7e70aea0fa23f3c9ed0bad1f6e24284a28faf077405647b58642079405647938b522fb2390c3ef0e411e0e31a845f07ad1e062268c070dd51ca62348d44801f0ae4007472591ce) (ReplayFast.packedGroup 6 0x24fe3a18cb513c90bc61a882f0885f0b54217416382c60aaa1b9c11308ae1bda008c01106e51b5e00886d68d630044358472780221c9a47ac0111de120ce0088d8487a700441e9482d802233a2046c011011920960088ebc87a300441e841e9802207a240cc011127d1b9e00886e6902700444c942e780220b9a3d7c0111e1d1e7e00888f48603004418044078022101a3cbc011139d076e00881da8d3b004434e40c18022030239dc0111bdd00c600880308833004420c46ff82a61bfa329c4851c5d09ce00882728afb154c711436986d2098416b8aa6896f172c43a42ed86a2025c46b81a3078a3ada014c0bf01660bb401442f18aa6025c15842ef8b7a14ca118c4831c2902f6121873a81630e041cf40638ae615f432940619b76363c27a8dc680232fa4008405f8bd214ca02ec5b508ee08e2010c5b30aa212da009c19f0cee066a008c7970042004c56c80110462204c19280bd0162018402e82f10a560bba008c813017a1e7c2e6801108c215ac3d78797103220cc28e805f0ab2209202fc06300be022c4c08435086e34fa3d7cad9064a20b23cfcad9064a20b440988190f5e1e5c74187591ca2018402f8b63060e3b2410a879f063e15442d1838a9027173c409852515c9204e56c83250f2e1ebc5d48813195a20b25b1c06100be0bd418f4b138bd2123a500c44f1c5d27961a880970aa60aca4cec549097a30fa4c0c06300be375c2208d4292e309546594727868e3c4c1e944598f7a2e121ebc52908b20f5c2ff86010e4d25162e48e3a8def11fc1c446f18b2a165c22c8e2c8d6301fc5f843139e4626044b8425f882a3852070c3bf01c108d603a807b19a10386070813d0626046c1018efc840305643434187928a0b6450040e18626046c10180e10782051c77e40e184063b4c49480e1048e173421780bf1da103867698049040608c40c385290a2e03840328200830f038418986f104063b4c0248247046202e408d821500ba061a100cdeb152e085411a825f0bad061e75889691dfa0c343f785a10dce0dfc07e8153133903861df86b10de2080c76989290092091c11880b916c60c4c08d820100ba25a477e81430fde16842cd86e706fe061c07086f7087236c237bc4391a2637346e88d5908420d9c06789e5089e1bda358c6f104063b4c49487bd0092091c11880bf01722d8c189811b0402085402e83bf1d6225a477e8143061a1fbc2d0859b0dce0dfc0c380e101fa054c4ce8db31b9e36946eb8d5b036e01e4067836717621bdc1ff849d0932377212fc75f1ec6097c35846f184060c4c08d8321077e3bf2353c2d9128519be03c807500f6338a1d1c5d10d650dce20c83748627080c1df83130d4e080c024805d048e047c11880b90dce1fba189c3bf04060c4c09e8efc86270efc769896904062d8c77e81430642051c3f785a106fe19bc1b983131a0634141b38d0086e7348469d83671a610c4e03283bf1da6080c5b18969009208c477e8321028e1fbc2d0837f1252050c337830d0b360c4c267820106e60e8c37884211a6e346a378cd3916250e8e5218c3514990dce6978d2b084201041b98d2d1a660e0437884e9074519be6a08d3d0cde341a6a0c9f71d8e27fa337c9f7116e27fc28e866f1a8126766f58a971dfe26742ac898f13f214fc4e8499d932e293c47689d90a3a11344ce4eff93ee2a544e6853f13153bf652587ee9da70efc7694ef19b0a0dfa768ced109293bbe210804107453bb63188b869dcb079c23d8cc69da7080c3534d339a6634b43a78d2a9d63080c3de80491d6208aa768c49b0c6210aa763c51d116d34e61b38d3890c7218c35588689d7721fc2a288668d6727cc35989fe9d630d243a44eaf96f20e2a3b2c60d0bfe15043a4876508553ab6026823093b717942f589da9d4b379453f844b14993a8e5388489151d3a765408a9f132e326452746238c46126274dc5af020a2d025a2cb4506812bce60b8a7a8daf020436b4693819a096c57986929303122c4c0499d933a1752339c5b50ce538161a3833091fb3814450821d044223f274cc4010d1937ae6f58a9e99c301e403a8ce08dff1bfc5ee4b33812e2cca74ace470b423a821f0c15307c13a3e22d89ec990b32147a64b2f8b522cba744c3df0bbe120c55b4e8588a2235219ac35706693a0e2dd851d0bad2c8e2928b229d03291c2a28a069cf3095c7974e77898a2d1a1f0c3e106d50aa603e82a89ce715144b04e6993a215144d44e65805a006c08c4e5f8b7a2cda68ec12d0971328e0ac8f391e990cd60ac83349627328c0988d1c93832c4c7518a1c8af30d5c2bc89c090030414400401f8192007a69bc3671a6d395e72b898e9cb72164082894c9caf215c08289ae858b150c4fc42c1858a0b046bf4bcd94fe2f3444141cf839e2c4a72ac2150a7d37fe0bb895294db21dc4c28a3f192a2a324bdc97b14d9361608681150061279e0d48d848b7f16fc4f3463f835218fa6aec0391ab92c3e2e08dfe8047133c0114abd87f22c3a407c63915790ba606f82e88db301f436c47d7818a203a014c3210fad0076014801c952f174454b480980ea2022725c1c31ced39262f685930b36158c2898e2b000915be2f4856e95130d345444a118b5e284200ec015003925de2d485af12ed36160638d849763091c15a8bb0903f0a0c40f4e3f85a61b0a5bec59716f9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22741898215118a28442a08a970bb21d64728830705ea005c18980e1011a145c1e5859501d514fe012851700de047c4164313811a145c1d785410cea231429f808d0a2e0ebc2a08675118a239c2f38312802f19d404680170892231428b8b1d124a2aba58ec397075e168466840178cea023400b8b1d16ca145c22d88230c1615447668e61146d2d9658e808d0cea005c28b845b138e39845574b1d811a145c00b8a7d872e0ebc2d0860b1143116c1be47af8a2e228200bcb1d042a19d404680250a2e005c28e898b148632544a4887d008e28f411489250f5d271e28b8551045222864e383ca802f023428b8675002e29f41e58b1d042a15044504b1d811a145c33a801715bf0e5c53ec5a30b2a131c4b78aae91d3179c4744925805a006c73085510a41239612382cd055514fe28e8baf15290c4e5d78e6b0b76239200bc6750f7a005c18689250f721ddc4918675042a0c841898805154e25241a0ca7d11950c4e10a86750626085433a83410662054c29f431392920c4a492c675011a145c49240178cea1ef40468517124a1ee41018247016a02fc00b840c929314744e6898b1ae62a52189c8a1039f378444740178a2e02342a786751456292c26384bb0d4216a44e38aaf002e08a454b812f015a299c5a285d91cd61d5c7718edf1db20c4c20981cf1846270a29fca970bb21d644a48ee31dbe14fc28e893b9522151c49d453f8a7e0d2c53ec8d9113a326441f453f8a7e122448849498b52138c5088ba4924b2d341cb84c9048e248e05a840c888b113422243ad8a2e13141cb85cf004a01bc0708adf075a0c0407548a194222ebc45048b39d560232426c8b3011919d604684c50a2e1f9c28b808d098a3b0c20680b514fa037406c8d0316e20ec41cb884d0cea0522459c4c5114f145c1e5489b821e11aa290c0250a2e1b9c1e54313952e17643ab8de9131e0c4c49285211c86248c1ab89488a7f22cc44d853f114d2be622d8822918b113422788c4948b132412389a2946f050409e8aae918b28dc28e88c482430c840908314938f0094525811f0dcd129e0e684a692cf324415748238a2e295c01283cb0b42132447a47278bce1aaa248c5cd09220f7a332c3570cc9147e2f589c689a7048c18a40eb81d60c5a222c44f11890cd604a8efa84bf11f41be847d082e20cc1c4423185563ab415741cf8b72121c488408d8ba220dc0e7808d04be18e428f832103e22bac20288ab117a234c2f58549082a08c4465844d1cc508c60f8863906422bac45585eb0e1220fc2d48231101d097e2e881cf0d66023439c84610a3e009412f883f1802232c23b88d3082a0e8c476848b066a22ac17e8c3112ce150c47343a39dda146212fc51f15f2113459f87590e06134a046c5d1106e29140e7851f11b22d94465844f02ea173c2d480251a0e0e8c190872711da1794244808d04be22ac1c7c2fd1639023619085b50b9e009428b8115021a023441182ff048602f42228b691c92103c1c74823804a045422d84191c8e0df43b8811c84bf3a3c45e88d30a92097a393c3210b9e2fa427e8727069a155c455888f11ce3a4c2f584bf1045341e0e6865311a52d962e88c990e7129160e7851f11b220fc0e785d1148a1ce258ac32116c9291622785bd0bb21d64381851f148a2be676788ca948b113c269caf909a6135450844458b72173c5228511074a155c2228f4f1629340620a8ca2839f17440e7883683eb15346ce41cf83ea009428b8d13064207c46808d071a2607d431c832103e22bac4e481cf10ee2a3c0f88639080a286452d8415091617942d48e150a9a24d41a683789a2707d46898eed004a146423b847914b628fc2f48b750d55344e0e78877151e27cc0fa8a6d14b6122c19a89c905fa10542308c3112ce10145ba49678bca16a4344815312cd29b62e88a3f089a29b2683cbe90c1e146623086310a31340612289c1015930c617e84770b9e2e1418f8121185a0cfc301849b1a3927062e782cf1ac9073e2e88837004a07d40e785619dda15820e7c1f50e12237454789f303ea11ec0f3898514b6122c0e789c905fa0d2c2ae8ecf147d15762458415089a157459f41cf86ae073c4e086e101fe054c663893493ab39e46b9470986421c222b0c63108f6118428cc1df0e7507d6538898511ba07d42de844f0a321dec4e4875905ee2754728830701fe3b2410a8935186227cc28c89c90bd607943a1856098631dec3b18617139217ac49f856196ea193a28cc2fd1d4e054c1cc8a5a88e7158406041f594e221dc0fa832113e607342278e2f090a296a0fac5190b9e11cc17e81f5163b30c450b41f590ee27cc0e68d010a32173c46e847308b6339c2de844f163a355412d81f500e232fa682c5e50bce2a2a4e3c5e7138d340e2e785690a2111ce2398a709a0321dc51f8c99130911ce43b89c908e6296a674ca3f14e217442288a6c99a3182c1be4cb586a232ce04b848103410bb624082ec99430abc1038eac990b0bf40e381c512ce0c7a61fcc2d063d08461a385cd155a13f4108871283bf12440ef4653889e194a239c159073106060c08472986b13f419083d101592fc607f8eca97d3173419083d29763159c215472b8e5614c45e24ba9816a38423b2c5cd0ec92d8e6948d2304aa3282572c0ff19092b662d78e00939f0dcc023499381fe24fa4c0c4490ded) (ReplayFast.packedGroup 6 0x320a3ffc90114491e5641587950f921e943f28e070ffd056e0ad842a92cf29c42a48a12925315d4494495f817e3afa387c39b0e1e2d7a472c8e5128525265278c15148d24ee49d8a8c91d317944af453f8a7e23a249dc54914490f3e22e83cf0c020d12495c635068924a62d58c6c921b37ac6e544d389a602b2480c39b149914fe29f848514c123a629f8a7891cb152c546416182c212144bd48db8a862372467c47d07ed13c623b8ab089db13b427784f11b7d13b66c584ed1b2923164628af71956093c6b448c59b0625c46b046bd9abe336c1438d7e8007033415c82dd0d7a3c5478f80028ce7153c33948c191822a042458ca89183121465445c79232171a45acb49123211f42a78a0f1df6013400882fb013122ce2de844f0d9522be50e8dff1e99043648c8b491d42043408a86e6914f229c5f944d98bae1d647a9872d09b12176040807d10b922a65a482fb114f08a400842ed89760e2a158c8d501fe0bb2037c08100fa0ac2028c06f00a1228e2a388f890671d642d48d5112c10c0e1a486f5060620ca450c91905f6097a44dc5e70b5231da181c303112f09c4402411790161ad43c7410f822e043c37348938a8e2432443c411125518f6062863c90f716bc6a841df8c62077a426c5af1845207e062881e901b15cc4064109889e0422378c5290de1124631884909083131c515423580ee08d241cc4171631208e2d78c1c851716bc14548218bce208226cc5ab09b1206601b8b06902702fc5a9463d807e18f2406c5f119ad1fbe06788da801f093c00747cb8bd62a923cfc2f1110e235a218c54f0861018e00b8f1b00c628ba0edc1db033d1c6e226871a8ee717fc30182aa85e7209c388881485430a84179473781fe3a3a216c42d06f51c9e2f288e88e47113c46c46d592fa11444b54343865a0d0a350c15101de053a1c4c04f071119d620c88a08cab17ac2f388a88bb311346fe45c78b42226c373453f8916294228ec8390a8a20f2180c547151502361a388128037259c15540178a7e006c046851708b6208c30585511d9a398400b8a370cea2aba00bc01b011a116c00b88230c1600942a783a30601106e2f585e712010eb65b5831e86830d4457f431b8f7a2392180c5cd0bfe0f7c3b9849480931d6459f401b8a7e005c2e685ed011a16cc28b85d91e3a006c024863108560c042a88a3d0d4214844948d6a860300ac730822b0836081a024c53f0bb23c7400d8215002e17340468517118a01242a886a10a420c041d68a11023e0c7c3de87b906362a9c1a0851d14ee290c391887c860300942e340498bb214fc78e801b002e173401285171cc208ac180820312de03ac557401b842a023428b801b0452012455786550da91bae2558b7a8dab11245084655927614740e7465185ce07cc1a6837a8c3f39cc4c745d9811a131429f8017004a145c1e585410bfe182c3068551170e0e8c36187491bca14fc10a8a11129616f473545d38f3e06922e3c34d17d114fe459808d002e145c2e68397075e168c2ff840b176210ac29f82d515bd103e3bb831e881717345d8842b05aa0c7a1d6c8b70a3a27da18dc3170a3a1c9218bca910a8a286a189c655161d0c3e0128517072e0ebc2d084c70992182c4198374841f11ec31c8e36829b0bf43a640d78aa22ac205ec961131e0f344ba4017811a145c00b80d7017a1e7422a89c5163a2bb42d28417155e0384092813d063502f604680d7002e131423b80250a2e29742ff8ecd138a04542d28419017a17647cd813909361cf206bc01701ae14740a68a43152a14744c5844d167e32543b1887d0c2e1c244fb89d5139a0bf41a5855d14bd05364268541029a25ac5d286aa829b023442685510bee150400b88b3042a00ac730830f029a278c5278a47123e083c4d882fd0815053610a844d1421035e0a680d7002e023428b8461062e0c4c2ca84c7155e03840754313875a150418943ad914e023218bc08d0a2e2d34473867d06271ebc189430f8c1a17fc1908736829b035c00b808d0a2e168c17f86a10aa20e5c3f78e6108c22aba06bc8b3011a21342a88e610c1a182c2ff85f70a82085426280170b66009428b8461075a0f0c1d280d7060220647a1822b081e090c05e85d90aae0c845c98331025a1c9c37584b90906171c2e9831681af005c04688b3109a0eb42308551005639842fb8541042a013c06b814d061e102e20d8754862f1134467861f11450c3e19082f505fa0c3c0a487270dd6072c328414d81ae22cc027808d109a145c1d6801708c20f0c1d285510c1617fc2fb85411d860c5c3aa840f029a005c25c84830b8d0c5e1878149029b1c9c0e581e70da9035e459804f011a213428b83ad002e11842a88ec316ee102c2a08215098a173c012814d02a2035c0e581e703e209144e08511170a056c33f831705ea1f2c39386eb0ca3113440686508f9732fc67789eb0f961932416cc95107d1ebe22688ca8e4f2e9435588968dab2ebc36a88c1119e224c70488408dd722d439388ae86270c4c44e45d98b9e090c18b43139bda23b200bc313002e02342ec845b027a208c3058ecc8bb3005c2ec8313011a19d607080490b66145c22d87af138e2bb472e860b10f63b340928b7c8bb3023428b8a7d06270c4c10a8675118a176428e8949152a262c52182fd0dd6325443e834b14be329c2c045d98cea)) (q (ReplayFast.packedGroup 6 0x262437c45d1c9d219e04c88ce90cb01f403f834f0902068a431c17708852186608898e8547154c15181688dd7173437542a981020aa225bcc4f1cb107a6319834f039218b40f4442d83da18e41a784b7085920ce0178c04902f3d346fd8cb88e7708b402f464f978229ec64c8a4689af088441e44a3909e25d44b5897d08a23a14243866702ee128a0b4c01b09ae05a400b85bd14b214ca2d1c7590ec639445c58617115d0c6e245831a884f0e6c21344d780c6135c50588f689af018c26b886700c6017c00d89dd12ce273465744d789ae11dc031801700362dd439d8a0b1e362fc437844d780c6005c2e884d70b4621942f3854310c5168e2d18cad0de2041445d45a38a86300450244d792b6263c2f385430d55036e082830b09ae2ed2031c06301b60bf42a48017102e32b437880ff0f3a20cc2d18ad102a6193c1cc88d08b47152400b8cb7195a168a419c549002e294c17748178a921cee00b810b931e179c177406380c6005c2a48cb7195a036c40b84d90736222439d88c90bce042a39dc2fd100a09bc6cb84910e75018e2a4801700c6136240bc0170a92299c17740db8a92005c06d410b802e042a406c39b09b316a426c85750ae621ba236c46d13091bc659785730afe2cda266c4771741084e26682128cab105c72343d78de20f5a321c5e90c85076e23d81da8ca302bc32845d39e0a174a108c211142d057e0d4815e856f033415b405f802e017a085c4451e35017e085801b00be20344e3871b0caa0bba406c01b101a2dd4656810b00be0d343d98be8901b042c02f834d0036205c5f4471b869a367c5f4446d8a92258202fc01b08da245402f8cad196e223a02fc91501f61c6c2de805e8e37087447c45a3911622342f388b280bf017c44c446d8216006c20d88dd003624544c289c90f96086c49a441b868e3c4c5f4431b882a11b2085c01708360c6c08585a3195a23b22d1c549144d106e18d801b151d0c6e2dc85e50a6605a600d8b7482c7152469a410b932e006c2e88739131e20cc36640fb901a24a42994063873625aa00dca51003501461a587488037018c02883510aa2006c085405180c63b3c0b1805100c6005c2ed8f53008e03ec50f841b1e36284410d865482c701446f241119c4e1b5a07dc8f312963c6a028c06308f601442f686310682005c50f84910c62131c06dc7c705dd0146031837300c6036c1a8855100361fdc02840db81f6005c54b85d70eb2287c06d40fb80c6006c07d855106a2042e507805181fa2d1c2ca85a300a235ac37340518122044402840fd82c60c6a07dc01701f626fc38d40fb80c6005c00e886108f6079c07d8b470dce04444c140fb86960bf40b4810b023e03ec07e49838696331c0d2816901221b9a430ca670e37287c78d406390c21c6c0318959889e294a38dc71b0c62124426387c700c7018c47bc01705dd21c62de85d690c3005c2ed80630e4f3d4c2d48a371626298a263c5cd05fa2b1c2058bb1023e0b4c5a24063898e018a38dc063002e2a5c2638a670a65131e00d8541143e0e2c50785a10992131c47a449991ee126222cc5cd069211643a44063802e018c7408a2f05dd1b2e2f585e7135d018e00b844d0aee018a28ec41110990eb6430895885cb38a4177406380c63c6c2f485e712e621c451740db8b521c6c271401b94a2036c767801a821f1684087846a823b392c1d640db81b61544190801b15361ed206dc01b162a1c240238a97137e287c4e0401b8036047422480da859718cc0f7caad140e125206dcb1d14a20c8406d81ef0bfe182c766837d16b618347af41ef95220e2a08ec01b14a22a9400b832108b62c7406d8157023a2bb453e411d8aa22a445a340db823a330c4c1837c80372a946f283210036036c2628525164631443068cc30fa22fa206dc4fd0642159c3408a8a8037294400d8321002e036c0f78a7d05ca29145a341ef8642055e3898119942e1ef456f40db864202b4661812f14960e2a00dc017003614945918c8d0a823c6a00dc0170b52006c06d89bf152e17543ac857709c5036e19083471e261c4c3de812113460c5408f8b4705963bcc0ab80db003204640a8401b8642005c2d480ad198607bc28e89bf152e17543ac86cb069a006c5ed8e328d97287c271451d864202b400b87130f7a2a5c18a812b118a1c9c28e86ca954b2a9453c45779d02187c2bb8af7820a3aea552c639064207c41bc860d16462a9228ece810c3e1474082857695db2ab47d684948aef3a042bb861e81eb03d47574adf985a0c5253ec9bf143e29f2552c3790c1a2a6e1c583af152308344d1421385fe084a545ccc305aa38ca4ccc999000929f654b86ca94f307c419080ac94ef17341e948d18bce234220dc0470836287c2d4848e94e7151454d4a61820a15de2bb8bb90ba929462928ee691eb116c47a4a378eb2179c2714a238bce288a120c1c50181058e3de824102c528ae61f8ad0943b18440d281e70c7527de4fb89028d4f1a9c4754a1b91b6239a507c08100fa02bc05c8d56940f173405f8bb08d4f1a9c4ff472b8e562c9a150c04d054127de2a689a8938f271c46e49f58c662e1a4f5c0ff116927562a48a06933b0e6c4ce49cd839a194a4e3c549117927066f28e6a92f7223c2a688bc90f329cc43c81cd13e925c62408b3292032a642a18a8c87ef0e4c1fb482b85ae) (ReplayFast.packedGroup 6 0x353c6a2849f047e05d41f18cea82ab195c09d8cdb01b2015c07781331b2600940198057024a030415a813b19b61d740cc8cb100aa36346c48be317ca05d40c881970316353c3088d45019635740d486a31b22188c6ca40ef81de1e8a09dc1331b26009402b812508920f0c6588d891b1a0e0c31e87d7018a0f9432b86451612186413f84cf09aa357c0278123045e353c6bf8179050606c46a28d811b2a070c16786488267015c1d98d8b086a04ca02bcd2500ae0eec1d98d8f01cf10e46c540579a4a363402b81551b1d015e1d88d8b07f204fc6588d9300ae01ec6c484411b2204ec0ba827d001b00e401280570066032c0d582671f0e195c0068621056a361c0608353038a039c6a2413b8762362c1fc8d89027e32c401c8d9300f6093432b86ef070a13ac2768d870276353c3f786811b0105566c980251a4a03642248437087236446c583b5051a053c34e81c102aa27d44d9428d996211246c68d8902ea18f466d8191029d0936658806d0fae1b941268eeb19b50a166758cda84fb04ec6a7427b824a32c213ccd8b086a363a139c4391a49036606c81378066103206cc0d91212391a06cc3e3027603646a741339c4a364206cc41d027e32c46c480cb00720ec40348d8b0cb213a405840c3826e353a057c63f1a8902260998d248067030c06a80d919b632c4019806901ba353c135865d09fe03746a780d519b6037c6c080c3011234340be81d106ce361a044c6591dea02bc6ca80d91962035466d803301ba353c06f8d81018602cc13c8089011e09ca13cc17502f2342c6a2426d8c8a00f413f828304da357a139c81f1abe09fc136ce3f1afd09ae0d68d86815f037c6c082bd01b232c402a80d519b600cc03a80dd1a9e030c4838657015e364420181af0c4102be06c80d519b603746a78cb10066241c32b80df1b020364658805501aa336c03a80dd1a9e02bc3f78d86815f02cc05a80af08020ff46c58d8d071a09cc713426396762ce430842338b6218bc71e420d8346098436241d785ee176c3bc8b0b07c21d8a0b8cf4d0d823c2417b835105e2279413082d706720a340a981cb196504862e4877c81db071c24b40958dae3b4200fcbf7132900062cd8551079617e42f7807f07c609fc04a8bdb01da089c14c829d159a14244fe83c51c560efc0008edb058e05c4142826b0656100401f843b003d03b62cf859b0b2616741c540958bf617e42cd859300fe1544532809501da0abc28483611c560efc19582e105be05c413d82790a2a098c27a832f0d59025604a80ed9cfa001204ac0bf0bf617e403f83e30aa20abc2848361078a0efc195826b00020b1c0b8827b00b6100401f82c30cb609b470680ec80ff16cc1a88097012a048403f8e351b6e256c4c880bf04fa288203fc1210e860d4465980f1012a01fc553825d0e92396203fc1d70bea04843a18351196603c403f85b3041a00c446b839306762fec3ad420d82421d0c1a88cb301e201fc04986e7168d075e0eb81210e860d4465980f111ae08345fd8e58841b04841a88cb300fe075c0f1c26f02ce101a0ebc59902421d0c1a88cb301e20254553825d100a3962090c97103c6075c04a809709020d442d9802d1082235c41283bf024208cc294820d04de0142106c1e70c7600b44878123027238642e6842f062904862f7890f027203b204ac5e1012a154476187b5041a04841734095812a178604188d6812b079404a43f3839a185c2f0836d1056306a1f0c2150c2e264a1b4c3e101fe3d343608e511e121b7c1b483f287c3120404b83510e86068c0e583e0902f072c40b495386ae025c4a986df1ca22e2c7a68c371971254e4a98f2f03960b5c65989e502a6395254bc3cd19f1261e2a685af091d17de2d785e71042160c722438b8b660e2c2fb85a6926f140416a87769123224449b89871ce223ea0abc32102ad24de46f8987126d0c06180893895230d3c2d985ed0c6608ca545c21508ce2a262f9876310e129f6750801a94ef09bc139488d89ce387c2994643889227b221fc4150916190a191c5c90c6e0c8c4468e4e81d303a421f405f842a017a4cdc2151335225600b889494b31d2c6fb44318862006a51bca3713e5294e30b85f30c2a22ba018c229044e00c2277c05b00f60fe4770425189de09444714a45802e03ea51ec0170b7214ca3cfc5430b5631cc27082150aca1e7a4b2c639125716cc49546778b5e2d02153c04d0cee2ddc15384ae840f2594103495f923e0b644f1416d92be05b419f441988320dfa495c54f1be524362e4892a9053100c2008dbc8f9b1f3418541618ac6124c0b0890c8c97005c32547e38fc615144144a3791ba0b6449a4a218cf22a9a507c4c914162712109c2710425229e264847f0226229a04ac841154628f40188229169900662a880190452025454444c98aa21324113838a941716845fe8418940b18c424884c6939b11dc22b841906f92636089898c93830cb46858af49367399455749af898220824cec10d0035260e29489689127224c4fc495b8902153c4d94233890208ca494c5ad0b5e25aa48ac49103e230d21c7c15315a9055e0ab85cf071d23461108c7284470d3453b421d843a3aa4447421d843a088c44e48cf8a96223a464c39307b522ee24a8aac913316ac4ce488d85fa349c575488b8bca2882316c2fd069218b45d84889809a))) (q (q (ReplayFast.packedGroup 6 0x552006c00b1a9e04bc6928d8b0016353c22081548017002c0d7803b1b1a00fc6868d890082003402283bd076232c46c580cb00d23c5427740459b1e00ec6c6807b1b12002c1fd81af001a022409f8cb0801b002c0068cb1076a0ef413c400d81460ad46c4803b1b1a002c1fd80651b161a3421a84411b1e34941dd800d008a364c6c0802507a213b2032c03307620ecc6c78d93086e009469280c1008b00ec6c681c30e5202ba006c2bb1b0d002e6c48d91001a00ec6c6800b07fa36546c7803f1a1a01146588035120e197427f865909d2195c35480a9006610841c1839f07c60f941e483c719b618fc03e8d45038a1b5c06083d11afe03bc6c081750ea632446af40458076363400583f90185002e0058d951b0e06b40068d8f1b2200ec6c6807b007e34340198045196200d406580d305821b5c0e28d4502ee02c2022c00b1b2a361c0068d91039600fc019809b01a2011416080650dad026e6c8800d039600fc06380cf19b6360403e83d100cb071c0a54045801636546c381ad001a363c01d8d8d00f600fc68680331dc23be431086ed1dea1a540718cdb008a01940ba809b07c60ed46c584f31b1101960d6803b1b1a01ec77c8ef50c421a540718cdb1dc21bb40328d81077e364c0628d8881c706b401f8d0d02fa1a6c03281d104fe36041b282e88017002c6c440d380aa39b4483400b9b0e0b240d6803b1b1a01ec0448cb10016034602d80c2801700ec6c6807b001a363c6c381ad05920224658800b018e033c66d8d81077e364c06286e90dde1d3c06140c5807636341c1803f1a1a10840208eef073e13541f182a11abd002e01d8d8d00f606b4164808919620e0c01f8d0d084201047708ef90d4618943768ee90d2a0e7c1f183e519b6011434180d102ea09fc03286711b02002c06982691afd022602a80cb1cda036202bc0e51a8900366c8803b1b1a0ec46c583f900b601ec01f8d0d006636241de83bb1962364c0658f87004a195c1358621056a03040e281c71a8a34940bb800c8077031466d80891a9e00fc686817d1b12010401d813707c6015c09d8cb0818b0fbc0448d4f026e00ea044c03b025e34942568d91011211046c54089876200ee01d8e7d19b500ee6c7803f1a1a00cc042803b018a353c063817d029e36440448d45038a20946c48421013a3494071849d1949027607b81251c960d2c3488922811303146a7814f1b2200fc686817d1b1e02240e3809d0c4a04ca04ec6990139031607383c5018a05560d38d9081cf38ac6c780e7025634920a7c3c5018a363c09fc4350185031665880c5027e3632057c03f1a1a06fc0e180af1a9d04fe6c78cb1006604fc206803f1a1a00d40198be317ca0f8c1f783eb07da336c034813b0cae19640ba817d02f61b4c77a8d4f1a8a10dc3588bc71a4a0ad41b2836f0cfe36046c3832904da06ec1af861b1b2904fe2028d8f086a0e346c54125985a2074725405787c60f141f781251b12336c33484ff027e35141da8056827f00fc686844901ca279c625815e80af015c0e28b4e80af362c02b8d90826f04dc1de8cb0826f00fc68680cb026e197427f813f02ea05f42128cda827f00cc206849d0956074c0d78d90826f032c01f8d0d006a01a2099c03f1a1a05dc0728d8f0ce23622092c03f1a1a0f8c1f7877519b50276019803f1a1a1a140ec809d1b021e5c51a409d835200cc41280ef1b2a02740d4807700b610043cc40ef859e36040328d86816318746c44089839600fc224814a80cb033c1ec4057886a11040448d8e807f02c46c58d89007e015c1da83b3196200e41264057806600fc02b840519d6336c32e84ff00ca349424e81231a9e279c6168d4481870ed46c54065823602c46c580ef00ca0ed46584065818601940a740ef80ae03bc2588d9081df030c21b8d8e81b300e448340b18186363c139805701b210746c4803f093a00cc0918c2d1a9e35140928cb10072032c03486590cba13a427f80b113ce0f8c14240d9807e036466d813301de3492099c0c30872363a06cc0c31b1e09cc0618d8f007e049465884351b2203dc09940c388c2015a04ece2b1b1500fe6c4803f19b606446a7818b1a8a06a402b8175093a027465880390196315c0e9409d876a04fc6c7803f19b6065c02b8be317ca362c04e83f501b102766c4813f1b1e00fc66d81911a9e062c6a281a9032e012c0ba805700662f8c5f2809d01860a9406cc4af086a3642061c27f093a2f8c5f28d81019e074c34c8627086a364415384af1abe0a7c02183bf1afe364c52481fb044900fe6c4803f018a031c0618cb0807f015c06c8d8f007e349409f8175093a32c425a8d4f0ede1a6478a87d68267351402b849d0fae197427f89e70246353a06cc0d91a4a00fe0ba803f07c60f941ee8d8c807f00fc09d827a81b3112421c84371b16364402b811b076a12c40a740579b12015c06c8175026e0f8c1f78cdb007e04cc09dc7d7018a19ea06cc057006603641f78cea81b30364099ccb1076a362c09f8d8f024a09ca06cccdb02660364019840d07c6191413f89b88267336c3eb86591dea00cc6af840d07c6191401e827f0d7a1db46c0405780ae04cc0948d8e8267362402b8125196200e4099813b19b60554483824d0322353a0aac13b19b600cc02b8125196236246c683830cae197430c84ff02aa071c0df81c31b22) (ReplayFast.packedGroup 6 0x5c2f58f1b0bb6271c3ac899b003506a67478196833b00bc3914197805e065c47588d9088a005c2ed87610bbe234c24284a0832f065c0ccc4651c9d065e017804511da232c44e88d9116e065c41f81cd02cb04140b24197832e37d44714197832e260c46e4197913a011447685e5119606640cb88cf043a36a426d4199917a36a444c419786a2227445b879b0902025c4a981a31156059c05e87488163170c05841958b6a13c2046c6390119064e49288328277246409d418b809226520c3c5ef173228ca059c5e5062502561868e208007093c001408d81661942017c8d3011a20fc04a88ab02b200bc47684150b9a141c4758b7b0b7a005c2418b82812b061c465802f11da124404688d30bd2141c4e088eb11ee18c463e84910b9a220456a81950129061e44e808d107e30040c94151820a104c79a8ca2805f023441f88d3005e22dc0a888ab02b20d5c343415191a60bf428388eb002e05dc3c986630692073a046c18711da0dcc28388eb0b72023444e80ff002e2cdc2b888ab06960bd40c588ca811b02340f3850711d6005c230837302a21ebc1df8dc4830f023431888d303ce061c47584150b52065c46584cd0906101445e8e0311cd065e046818711d622742de81e711a617a431885ed08f6113463d854108c2101425c8c4112f60d442574195881225ea0c3c45f0cd502360c3808d06e6232c71481cf0d55062e2ae88d2830f0c94475408d88f60d4419288eb002e02342d9807f0aa208e447687250f25023619288eb002e0dcc46588dd011a22f44e3880c811b0c94475801711ba239c2f384bf0f3d00be017889d03160dcc465402f8a0e23ac44e818b1196115c23b81870f3610140b48215071219d40178205011a1f2c455418b8316064e28388ea831710743d7882d083a1ebc2de8187002e17543ac87030e2a062c23d81ed069e234c70984830859062e3c988ec830f286c0c5818701ae073a0c5c4790e49061e47381cf000219f20bec3f30e1505e62d4888c82ef005c36640c38e061c54061415f8a8a22920aac62f0b8a18b20a7c5b316050536544830a8297061c476413f84ba037c3cb8748827711f44544137953e0d5c4ff413388f237e2092c3490299042e0138015139608aa07dc2fd145503de3078331067a0c145f640ef8a9a123a067c8fd11c224e410d8988819722445e140bd84de101a057c44b0b5a222a024c017131e033c05e894d015e25ac4ba8413021639cc0688049109e05642de85d70eb21c54065846e819f25d42f48997019e263c4518a3c819f033c4cb80170d9a1d5c6f48ec512e9033e4cb80cf0aa2297443040c7802e175a05ec98f018e0d1c05780ef0daa005c3d985db0eb21d8438187150bbe02f407b80d109462fa44cb40f781de25d405786d5002e176c3ac85e91e4d02f605780ef0daa005c2ed87590e2a031c4be896b12ea104c4b080bd0d5e38c44cb40c7815e03bc36a801712ea17a42d485db0eb2138c05786d5002e176c3b085df0eb21c54381895512fa39cc068884f0946265c2e68049018d03be00b8975019e0bf40778551069203dc4cb86630d9903de00b89750bd2033c2d980af12d616f470e85d71ce6227c3ac40ef802e25d42f488a305dd035e2d980d6819f02bc4b5844d167e1d644ba85e9173e227a057c975015e005c084897c815f033c23b80af130a11b44c68169042a2912072c98f002e1d9a057c0af0b7a29742a0801712e614ca057c98b0b7625d42f480af019e1ecc507801711e614ca057c0cf0bd217444c585bb08da02bc29940cf81ca263c00b85e7173e033c459897c819f0dcc072898508fa16d400b898f173e038c4cb80cf12aa15f410884fd11f225342ab8265043a1caa072c0e506e6039445a854f08ae045432a88a101cf39ec43340e592fa25d400b810881a70bec50580d281c7005c3c940d388ae391a067c0cf080a25f2067c84f039a012450080cb890631f2024c6310c6625f44aa844f002e176c3b085df0092213c55b848512e90126318897d019618c436a804912ea17a406785a909c603464c78b9f00fe228a067c6310daa18cc4aa897d109e1dec3b085df094d032e30186010196072c089819f02a60e644ba40cb8ca625d2063c5db1d121d82062c34d13a62fa2061c413056102d62408351012e083417840b1874e130c27b40af91e22652054ccc5049e36ba051cc0f1989026e10a8522811314bc034c3570c9501960348065045a0bac0448a37126a23744c2821b177e3a4c177408980d2019410e808911f23a4c1f4408980ca01a410e854b01f501a600b806592860bac353822d1122019439c8bbf11ca2a8435988eb09ce37dc3e586170bc617cc13089d71e820a5c18582fd02fa0cc41a5888280cb2a34175822d0d4e22445df88e509b6265202bc92f14f5011619283a88083009403e80810fa225fc3d2403f8c1a17fc1bc403b9ba633fc1f28dda8067298c2428a7a801b02d41678d1e801736240228d8f007e34340208cb1006a00340058d4f007636345f18be5070610841d98d931032357c01986590fae01b41268cdb0dca064c0ca82a1033a1d72019c03f1a1a01146c78421008232c401d8d8d0706003401a83b31b2620646af800b1a9e00cc2748e7f073e0f8c1f28cdb192205d40c480570ce101161d8800c80830ed4006c00b1a9e362c0068d8f086a)) (q (ReplayFast.packedGroup 6 0x4ec07841e3868e17bc004807700f6006c4b2871b1016078c41a42358012174403a80790a8e0a5410d8184831f1f143ac8b8b17120124004418d898214f20c0c98f17121f020adc009005b005c438400984da1f4c01680090f4100b601687b10223086c017402d8f6200b416c802e805b063c417807700ea01e414786b70ada1ad40c1815b128a1faa004c82f001201ec016862f046a06043c4878b0f0a377c38e8615171204443c34181805a20bc11a862f04da06040c687f30f9e1ad43458f09171204443dd418d84da1f4c0168235105e202c03b807b0d6a1a2c7208a3b08e1060603b807b00ea1eac3d4818112f900b6016818c846b141c417402d831e09b403b807b00ea00b440187dd0303073420a8180805b01dc03d802d0d6a1a2c72081e38df61fea0c7c0090f1d063641785071015056e31a880a81e315143f0402d84da1f4a004c82f04da141c0048047005a01dc03c80f1106a1f4c3e285c1066d03c6016880b00b3122441a402d805a002403b807900b20c946a340598c5e17140ad402d8c5e1714004815b005a0a1431785ed0b6206340c7861107e20f72016c0090c5e171403b807b00f200b40ad8d48805b0024016862f0bda16c40c6818f0d761842016c62f0b8a01ec03a807902b6338a004c27b179e09f4016807500f633c403d802d00ea09f40048cf904f60a2c67b400984fa01d403d802d03c608d47258ccb04f633dc2208cf3001201d403d807903fe338a004c07500f6002400380a5014e13ac2868cdd055a0162016c27b03c609f413c8809051a03c4553825d005903c603c80751012392c6648ce5071a1104670402d9cb200b407889e10e860f6a146c0bf096d09e60f182e304f209ec688827d00ee01d46698cd5199e0a2e30d8811090a200a13dc1e304fa01dc03a8079092a071411a8ccd05c62e4424941e384fa09ec0f1839518d6399a0f1c07300f601d403c8ce303c608d2142c07500f20c9466f427d812e09ee3f0807700f601e441387fb0a8a15ba13ccbfb096d09ce2318e4e84db0664417426b8ba201920e8c01703a1073e0e7897c84d321a44ef81cd1429099e65082aa849b087449a423f80a62dba11cc8a3131d071e0e3897c8467139c72285f305ee0c2c456821b120908be4808a9d00fe3b5a112cb2916561842108c2031d5907ee110851b0e6107b61a68377053238120ecc8a106e6039a089c1d9022608440f681fb11ed07b623b85e90bce1f1c3fc81ec842307ec106ca6711ed07ee08981d9080a2dd43f18a0f143d07b61d18a0483b3044c714844d080a3a0447b411382263792073c655116a153c08a80e68227112400b81d901fe044c0fd898f0de2113c2de81ed166e085417a82f7035205a44e18a6f0caa0c0c2a5892c83f707ec2f3801705de113c5dd41fb83b203fc2248017035208540f6c44f0b7a1f344be41d983b208540f641d983b2113c4be844912b2005c0bc89ed12cd0766227897d089207644ac80170352085432181791226367c1148227083107b674784490dee05a20ecc44f1302005c4be89c30c862a2c0b441d38616062a088c5cd069224cc3a48c7d038a044421541d1996e01220e7cf4d1385072e4c0831c838f119c4e141c3982e29d20e0c8630fb506fe07f8b210363088401741af8a8628f20d4ce950035067623d8340832f16f42ea8de70ec100be0948185064622ac0cb80ff113a00bc46c886f0339061604d888f113a00bc46c819701fe23ac64488cb002e1bc465b897b11ba043410a814c813704a41a6879b01362fa4476409b805e236424485c1013623ac22789108137026c0e58129069a18dc193409b8252227401788d9032e03fc04d8f4d06160c2445582150afe0c8c38d88eb11ce23b451e8c8911b62674465409b8d9204a40cb80ff013620fc01788d90ada05fc0a985df11a6056470b84a511562e6c4764129813620fc01788d9032e03fc45b8129030a073c0d481ab871e2f720d4c1850252073c1a488e70cfa286c2a0809b113a22dc01788d9107e07340cb80ff0d1e15b471c86e306160db410a82d7021a0acc56a80f10f45061604d889d116e00bc46c883f039a065c07f88ab16da234a094c89d032e03fc0948b8d115504a645b802f11b2026c41f819701fe22747438bdd02a607340c288e70bce0a2c56a888e8137026c0d481af115604a40cb80ff113a01445c8872504c2155c2fb88e6835306ac475409b825223b404d89c711ba179445e819701fe22742d78e4509ca16142c584270351026e01781af1156011c09481af1156239c33e855111da17941a5819701fe22742d78e45147a138424782f511d6159471c874d0616026c47141af8252065c07f889d0bd60bdc3928e44825300bc46c889d032e03fc094811311960d6c455419d86b6232a094c197005e067446581ab11d608cc47682fd035e172446c83250912124c18c81291b8506be017844b11b106ae44e819701fe00bc46c8c890353044c465419d8226065e0cb819d005e23640d488bd11a6121447388ff0e2e3d4c3bd8eb311d506760ce88eb002e065c74788d30bd222740b48725042a05e20cec19d032e172417e8945064a339c30183cf065a0cfa0cec197033a23ac22e819711a606ac37b883e835706a40ce88eb032e0f5c4e3802f115617ac44e85af11b21da47208c54833b06a4455819d113a) (ReplayFast.packedGroup 6 0x23dc0c582c50a86291c53d89d1046b11440eb4207805a1d6400b85a916ea068427184d90bd6179c365839b134d068628f84e281a316a4009802d0eb2011c068411d8982084a06bc931005d024611582448027173410380d706a21fdc089856100261644248847b0c62146423084c7158e0b542058c41023a2d5a009c20701ae0d443fb8561005a1d6438a87030226124400b80110bda11ec31885cd1b6e079c28c84c703421cf456382d50122120c08e80131c2616f40248ae51361035e1038631005a1d6438a80d718fa0d2c499848302a636b400840d7805a1d6410385a901a3035c4a584e301a223ca09dc7c71e0d035e11a80d7005a1d6472880170036085409d40d78f8e00b43ac85a904f2240c06b84e284f308d42a787c70b7a00b43ac8e510b52119c10a84e30eae3b8c20882ed109908d6026826a840f081c01687590b52184c1428028840f081c02482350a8e291c43f8c01009109b60898a60846b247c600884a827708d409d42458b52138c09d894a840f044c103422b8c3e119c7344207840e1f1c0168f53002e10142d48577091d086623c8a64840f005c31885cd014a0d2440981130856159c07d85010dd6322a0f7c5e90d1102364288b8d10b501360f7808d009a0d3431985cd09fa057413c8bb083df07c40f740578ba2006c03b8c50809f015c2288ee2809b0234136804d009e0864218404f811a131427e824505950136046826d152217342d9804d116a013c21480e6809b3984046826d0a9e17342d985ed040e08ac0268efb08f207be046863302ba07ba142c5e909c509b620d87c7143e23da0d0c1a115760692046cb1504da0234165426d84da023630980290bd216a40468e9304fb3d94016408d811a0d3405b8be8811b172c319842b04fa0d34142808d08e50a164e58853054601ba046c6331ac6023424a427d84fa183c306873b14ca1cec4fa840684fb172c190863306ee1f441e9427b90ee01245308a3e84f30b3c1bd426d89fa09163408a78846b23cc23389f68307060c42b85471085060e17b81831d92151c41e41838226060c4228887108d088e2a3887e843317440ae80768427170c28e41e3802e04ea0c6ca2f1d0224a4271404f809e06320c7c417043106362f68eb883072124530891c82ef05dc505418181fe1e720bcc3211d3d05de113821282e7240c06bc54713a1000623c800101ad05be00b817882bb149426287e70092131453e8ec3042a005c50f813b82f215cc2bf8f0081eb16cc07a4007800e0e8208bc0070fdd031e003879880f7001c74840458aa200044cc402994d60046008804514d1004600887fd005100462f68011022e25d44de815d0b7a18c403d80c714b604ec4ba40c78036085423385f30ec6031a03dc5bd0ffa2834657854d0036249c10a8a0f033a005c03d415d937a25d452a815d195e006c10a84670be61d8c3bd415d8f96085400d8a5b027732b409441178022045c09d415b945a056c436413b92ea26f44f4814d05ee005c09d8a3102b621cc22681d682b7041472f413b92ea26f42028a55089e1cdc0b74117802225d44de82f71d86297c00b85bb166e175c07f87591ca2119c10a8b4914c6221c518401182b6045c008807f06923b0c2e682fd1c4203ea008c15b022e25d452d80170276298c52a85430021056e0ad814d802e05320adc1171d86297c2dd80170bae1d642d48ed91c52138a0a6c975124e32dc52d4117822e005c65782e4827718c41a480170e922b1c13081130aae176c3ac873f14b62f145314117803608540898975141a298c2a28a1081e30c7c093812d0349030e2eb87591ca201ec18589eb016901ee2eb87591ca2119c42a807b135902d600b85d70eb2394423389bb10f62692052c6310bda173424882fd15aa2b1c07d832d0a0a2812008c3490e9209bc13882fd1e26154c05286f1195a03fc05a847d002220e419a40b59186326441d40a7816a1b7449f40a58392101a014caad064224541118029092901ee082814c80f3006c04985c714f901de750852a80eb0d64185405981fe02d2018c0c30df900264b18851010e23ea003c0070012005c41387110e823d4c43840078012001c03b807b106a05dc3ac871508ea1fea003c815000e206c0ad87590e7e2e2c314805900f601e40188181098201d429d85570a8e151456387a10fc218c40524031902a001c40d815b0eb21cfc38a862b0c52016403d8079104e1ec411a803109821e8429d87650692151402e87e1014b01fc08b407580f601e40c6407384e2282a003c15b0eb2001c0788072800f056c3ac800700e71c54018c07700f61fac35287fa800f00240ad87590c5617b40398007023e20543aa899d082e00c441387b1046a1e82003cb93048a173418c85b50bda1c1c004811300b20d9403d8079000e368c3378da1028a05746a983671b35001e3098007014a029c03d807517b610f41948349027633c4665836302e63c4209dc00900ee0a7c7aa805d133a201c1cc87f481e30024089815b0eb22e2c00b807700f20bd417e80f1133a085458583390f4d01660ad87d30eb21cfc02c82f281e31eb45c487be80b3063c3ac873f0e2a394431586290bde16cc03b807b142e1ec441382350f4215440f1821501e21e3c107816710161fec45d805908e103c603b807b00ea01e40c1830706161fac2c180ff0a76)))) (q (q (q (ReplayFast.packedGroup 6 0x125c01ec2190fee05a43ca40358906000c006800f006a319c5738c2f17aa31640668255057601f406e869d096210341f180670cae196478a86ef0c323bd4274803d161a1c846408383073e024422483b118ea13bc1c28abd036e06cc2e189168123003430386090bfa1814645842104c606445d4813906ed01f60068035185e2b9c0018bd504aa033462c800f0b6618242fe85b117660dec033865f0d7e014e0da827f00c9010e0068c2f18b20d9c15d85910c120afc0da8091182609fc58682d104ea0354120833e806b16cc2d8852a802b03342d985b10b6a0aec0d6836703ee07544f1809102ea1274228801510f209a420f84d10e1d00566248b0503ee06d40ba827f013d003e00a8ad700862b0a001c07d00a6000c28b800f0b6616342c485b1106e144c1d885b10b6620dc27585890b2216d400b831f149a00d456b842115c101f602980ff0006003430385b30c1216c42da8605040608b4108873904620b4400b8a4d020a174c0944053800616cc2d88837001e000c029807d01b2049c0c140d989d6003455a8b2516622c7c01c816a80fb00342d9850d0d3e2cf41168ab5164a2cc415e827f0d25014e28b800d0b620f0c0a08145002e0c845928b17165a0d9c4ff4003801e181c30485fd0c0a000c1d98ae700a6098c0068c2f024e2dbc2d9869f17f204e43238bb280a7000c1d983b1001e16cc0298833155d014e1d983b1191627c421080ff15ce00e4275805316de052421b81a71925014e006817b185d000e00786070c1217f4302807d00060f0c0a0826300a604d45b7405380a605145d940038776000c08d85b3045a214c00686090c0a03640a48197040608c4168869d0de6110409641978236060e2c48591063d04b621c8c8681b316cc2c485910d3e0c7a001c5b10b66003c29584eb045a09fc00680d90d3e049c09c8b4b16a22d0c001836716b103662d885b3001e14ac27580d916622c4401c800d164a0c440b58b1e81b316c42d9800f0a5613ac1dd85b5006a2d9c5b081490e0212c47524035806a003418880d917d605ac60f40d9806a003418880d917ea05ac61340d9862204b401a85b3045a09fc006842102f62e745ef80d90cae196474b8ef503fa1a6c5ff8f5515f505ee09685b506420c440b589e317ce0d9c5cb407d801e00342da8acb15b62b5c57383bb15c210e455c8127156a10840968321157e1f544f1400f987200342d985b10b6a20cc60c8acf00fa310c29583b3077613ac61d8c4102f6002c127800f07f230f4463840507b505ee0068c19019a24dc74c8c4482d7093c15c823d05f101f60068c1904b600ba00ac039006e2f22006c00d002a0204013807d0d2e1f4206fc5b10309003606f8609001a17f41bc8321001b00341668678801b19e416785890b1a00342d985b117a5037e06f89e1059a16242c886ce81bf0dc4006816b01be2b3a0b5c12b07720f045aa8c3b0872310206fc1e506e2181c2d985910c1217f42da860501be2f0c687822d170207b45bc8b0104fe05ac112864d02f62dfa06fc1f106e216242c882531a4e3102006c0df0019032e2898836801b00340c180ca801b00340c1c6070c1217f430280171886060c0a38145032d032e30485fd0642032c17381dd06f1065e0a0813517662b9c11f8262825316c4441400d84ba16cc2c685890bfa16c406082cf001a10ac41b81288307044c00b8c8a819716cc2d8822d019504a62d885631bd63272080c221013503c65438559151d03ae1ab866c8063121c01840a781fe029a06dc3f712e1034622781968193121c2504095839a16bc2a58e4c8123032414482dc80f70bac6b34013802e00b43ac8e510e0601ec04a80130122263c04ec10501b61bc2048c07b005a226c3ac4013812201ec00985e703c6135c4c740138026024403d84cf005a081c3ac40958026024403d84cf005a1d6410385e703c631fc4c7407b802e034404e807b04da012203dc5d1031600b43b18617002601342e6809113c6027451c81cd06d60db415d875f0abe1d647288757002e03c40808a470252290c3f484c105b6257c2dd80951362119c10f8355109a085c12484f909f6156c1c3807a813b0244024886b012200b43ac8e51002e03c42d481130426309407f809d037a060c271409d802603c404e8a07092a31f204ec2fd0b9a180c4998749073a10f4075896f063e04b412386c31eaa0b4c04e8c0a848f01341758113118a00ba109c0910b9a00b43ab875901e2084c04ac34908b2025407d42139ca2091c10a805709762164109887c848f119c42c40f182ba02440788169042a2dd401687590b52138c0f1c5f10bce078c4c740f18122013401687591ca2091c0de80f104d5091e0098091005a1d6406882078ba216a427185430c9e062a0dec5eb0afe179c4a58e5706110346009801701220342078c013012233a417e880504c2024401687590e7e16a430980f10aae2f144c780290bd2138c5238c01178103c617e880504de365c2e68c0b190a101a068c5d904f5024610380d100fe006c10a802d0eb2394400b8091040e034403f801b044e0d4400985cd00a20bf40e4815d08b206f414e84c7048e18040784207840e09165ba82358e4e00b2103c04d002603441038051037a0bf40e48d97080d081e2e88207048a062c00b8a3f13e6272411a8a70848b081c00b85d10f8e) (ReplayFast.packedGroup 6 0x25d2013c00f00da00b43ac802702d2085402a895d0a92291202ac1811641009e007802708ae1ff412f402780e201b417f8027099e003c22b8055029901c64de806d005a1d644ba8e510362119a036c975001e296c03680711232034a038c06d001e05a411482270ffa2732036c06d02d2085401687591ea63944183857f0b52249c0778a0c80db10140074055912e097a01ac5290b921e0a007c035001e295201ec017035231745a4400f937a003c4f48873039a03a40144035807a249c01a8a6900222304439897514aa003c4f48a6b0bca02544c18a5a807b00d453485c905fa2b446168325063100d601687610bbe044c00789e914aa129c439400f807a295402a8035001e29a4016875912ee04ea02ac06d0c7225d401a800f14d2013453585ef068e24ac02a406d92ea00d40078a69005a1d64728804d14d616e40b48215060e02d417a83470e26016e102802b02d90156493889514b5014e0018132806b055c038806d00b601540298483101e00d2038c06d001e29a40168759137a298c2a1882280db003c0248a6880b7003c5348055000205a410a804d14d616e400b80c280ab00f452a405394c6003c534804d14d600b43ab8de90bca390c52f815d008706bc52d403d893a003c534804d1182003c5348017009a29ac2278aaa806f04340b44035801e29a400b89b705ee056a007c9750646141c52a800f137a0d6c0828872802b163c57a400f90de28c2006c00306920bf42f785cd0e9201cc2d34003802a003400780030b6616c41df83b51c1e20dc63a843916dd005600183bf001e000c2d9858d0b1216c40988c431d6a20da006c003077e00542d88c8b0b6620dc007800d184e322c001858d0b1214440708bd104ae00ba00ac3bb002a003c70780030b6616c40a38837188500561db8002801f000c0078015026203840c14015801e000c0a38035002a000c2d985b10b6a00f4021803707722f546338421119a25b201bc035008600543f880ff001e000c00686070b6618242fe85b10c0a050c09880710f86224412982b30556101425c82d3006e1a0a021c03d00060efc645403d802a003c001800d0b6200f46138bd104ae050c1908043117100f60298035002a003c00181310f8600f462f843916b9014e1da8002807b16cc2d885b508421354520403580060efc00a800f0006003430385b30c1217f42d88605027a2c6c592826304ae237c26a8b30802b003c0018143006a16d4009800d0c120054085803d1ae9005601a801501fe00b43ac8e51001e0c8400180710262051c2ab8483002e022c2da80130b121644304831f01c20b540608c47038a2bc40b483ad080a010c22682531215010e0068c53184e0d9c5d64015802e003c00a80030c0e18242fe8605077e098a01ac003077e0ef41da80171926322c21a8c74802b04f4001400f800616cc2c685890b620efc1da8c430196000c1df8c4318720ef4620800d183203845e1825700a9000e0068003001e00540218acb15c22b0c01a825700a5010e00a800f000600340218c27177a307c12c805589aa014e2d985b10b6a1e42021c00f04b6037a01bc24103b6103201acac309aa2b5a00ac3b1002a00dc16a8569006a16242fe83de806f0ec400785170b6616342c485b1006d00d61d8800f0a2e16cc2c685890b6200d401bc50f106d00d61d88015001e0094001800d0b66164430485fd0b62181416a869d06f6019415982ab01aa082c1208276802b003c28b85b30b1a16242d880ca801f003c00a83bb15cd0056007803509d600342c68589002a0ec41dd851318ea383c6338c2f05aa0e0412a80cd0722195c32f86ef0d7e0eac1c283ff1902324c041869d00862eca00ac00f00060eec5ea400f806a13ac001800d002a00dc5de8ac317aa2f2c0078bc90702014c32b86ef075610045ec850102d62eda029c00d12422ef201bc015006a13ac00685890bfa027c01b8acb15ce2b4c56d805b15ae0e040178249158a14042158ae908020eac76e8053086a2b8a029c00d1596014c0638abf0962094a029c1ad1bc62afa01bc015006a13ac00685b30c1217f42d8803700aa308463a8c4d04aa033415d80670cae197c74b86bf04762fbc2808c79056e01f46048c7101020b4434e837b00a62e9a02ac03700aa00d400a809f09d600341e1806d1892307c15d8255019a019c32b8e97011e318c11d8beb0a0231a4200811704a612c45d1408f83760242036c03709d600341c080ab00da092c5ef8501186610041d586db0cc2241c5ce8253096210d4615406d806e13ac006806d0cae1bbc74b83ab011e10045ef8501186502ae12a802e813f13ac0068c8b15c2309c637803704aa033463080670702195c3778e9707561004647850117ea023e0fc80aa802b000c1d98ae717aa322c4f8825317aa00dc0068c2f019a0954033865f0d7e197429684ff0cb23bd462c86070c1217f4302849d080a0054131842108a605a40ba81f7011e18745d98b0d03122e3a00ac0ff002a12c40918c93086e2dba00ac037001a30bc12a8c590c1217f41bd8015176502461ff850a806b17f42c4803507be158c00185b30b6214ac0068ae7185e2f5462c8c93193a033412a8037057601f60dd84030a1500f630485910dea003415485b10c0a00f201ac003001a16242c886090bfa16c43028035016e02e415486f51762)) (q (ReplayFast.packedGroup 6 0x13400b86cd0eb2394400a8551000e000400d821500be17bc0ca808900e61e4a044c0171d021e4a02fc015000e000402f4007809a001c02480e30112004c72d86f88027005c3668759171639445b982f710fe004c42f4089802a012402680170d9a1d8c30b87591716394401a8089012339a401f89b0811300f445789e2806b216401e886a800f00540318035009200bc02680170d9a057404483e30ebe157c600887f0f1a21f42ac85bf046e044c61287810162040c08380068113367c00b86cd0eb239442dc85e500360854507818d0a6601ce2e881d315ee062a02fc01b042a005c36687591ca216e42f2822b0a65013600b8015080a006c026821500921dac0718351002e1b3473482fd014d01362028a1f01c5005600a800d005a3d4c0318d050b520134180848e809b005c7498792802b02240318a8700be005403180b300c629b200ac0631392017c039804d00c6005c36687591ca217442d48877031602446a88b731e9a18e450c8a3f01fe0052026c0170d9a0d34026809180c6174443b818b0b4627ca039c09100c6003400b86cd0ec2177c0898ea30941017e00b806300e6022436687590e2a1c2404b805f142e054c0078a710cce02e202fc09700e6022400b8063009227243668759171639443b5805900bd025e017807301121c2400b86cd0eb239440318047009a26144988934811300340318a8e80e71744032800d048a0d442a9885d005a1d645c58e5100c617444c28059009a01cc31d81e7196a04fc05e404d80c62722009c08906650036009804d001a026c1b9809180c629c2026c00d0136018c5388013001a17440268065005a1d64001803f00c616a45ba81a0801b004c0068037042a02440ae80b50026025c0ae800d006e085404d802d0eb2394404e81c6816b003c2f4802d0eb239442d48a05014b08ac271400d8136004c00680a500f100366cb810f001a273a052c215002600b43ac8e5106e6071a04dc02d0eb2394400980970136057401f801b042a02741158234813b0bf41a48e210195026e04b804d00c627cc04d8013022600b43ac841d002e018c2d48985017227240d081d716e9026e0318877022600b43b085df094e013403189f2812f00b47a985a90122287c0524091807e004a01ec467042a00f203bc077086100f601e801a80c7018c04d80d301aa024404b83730005025e04b809c8123025c04889a9005a1d6438a809101a62b540a980b51425035604880d4813b02444d4409b8026026c048809d01ab03542f28a2281ab02442678b7511ed027601687590e5a005c5af85750af600b43ac839b02c6039204dc09113aa08d204bc049005a1d6472880d30202119a048c091007e012401687590e063944396801701a6026c1108b2710fe02745234091807e004c06985530ba212041a8809701aa1d0c0d181e5030e024206ac049005a06fc3ac40bd82ce02f455340d383a200b43ac872d002e0874593893c81a316a42718793129d009e3e58215004d031e2aa808e818716bc3b440bb82a609842b740b9817200d451f80b3807e2dd450c80b31bea2a3400b802d0eb21c5405d847701862a3c062cf2d001d030e6cf83a2816700fc5ba8a85018605544c28a8f01e216bc059850714e1030e5428b75151a005c01687590e7e02ec5028125151d02ee2f388b314e100d605c80c3006a28e405d8983149a005c0098a4f12923b0201ac0c3006a29340ae80c314860d2417e8a4d005a004c3ac8a4f0e7e1d342028e8081870bf405b80c30692031471082151b3e282c2a885e7007e0f5c507818b019623d422d8af9159203fc33b8545153a031c51340cb9b3e1734006810f01f5031e0688a12818b154429a8d9f016e030c50588f4818715441a482fd018502e61a482fd150e291c2a880b70172030e11382711e061c4c07e40b9807e0f5c6cf8a990316006c0168113042a08a43ac87610e2a177c05c80ff018621fc4e68a7b0382003a061ca0b08d502e6606802c816f367c17e85ef02ee1d5205ac443001d02ae10a817c814f198c00740718aa611e403840a59626003a04fc24f005d01662338f4d042a0162001c003014902660018266812b000c464409180062872047c0030fbd0236001820e8107000c70e4081800638f203ec003156501ce0018ac080e3000c5584055800612ba01fc47d08b60df474781150caa3b3c02a80710132319477d89b5128a0194190803f02462d6a038c07300e2116c32a847d0aa63bec0428ecf1d1e0df42d2830300aa03fc202808100fa0c840628160810306644a286030102084407e40818b4a0482039c07108b6195423e85531df60214532825f1d1e0df42d283031d9e01542d080ff04860a6c20280731bea01f600785e915422404046848f09ca27fc71c856d1836073a039c32109a501c622d847d0caa3a3c1be85a5060603fc0078017005a1d6472884050212073a036c00305fa011c0f580970c76173406d40559142039a014cee309c5003e4ba800f005225a428b802f11a2298a021c6e1005d00a652d8983001d004610d82d90b5e2962007ca6300520044534800f00aa01fc00d821506a200b43ac873f1ca225d450684670a8a0c1c4de82f50e9a057452f4011802229a45358a670086298a02ace2914d216a476c827c804f029c0b8400f804e29a4283800e804f21cc0138a311802) (ReplayFast.packedGroup 6 0x15200ec00f082a0d2c3a4803115aa003c0b38153003a00cc003826100be12fc53b806b0e8a17746f8807680d7057c03b4031801e013c0198007006201ac02485e50b563a32035c03100923cb402f4031806201dc0408d4d0c7500c602480770046112c0184033801e062c2d7805f0bce01fc00a8077079a13942ee8c5b0066012202ac4cb00ed011660180488067003c02f80450aa2062c00a834b011e00ca022c07f00ed00ce1e685e715b203ea012c153020500863e5802c8013036c004400180e20114010810903262e5400085950fcd00060108109004a01c42a880450452148403e8709000201ac007870d069a040402a8aad0ac600cc086810b017e19fc2074033806603d203ec0710aa2003c000834d0202167c2cc80f901e6015443a8563021501ae31c807d01820c14035402180e200041ee8005004101ae70282991a9500860388551069a0154010819507760efc022800f0e1203545bc83210d410116038834d0c720114259806a808b0d340228afe818307cc0f080c104de03da06ac07100022ab4080856300be03241ee80d51a290436038870900022ab42b181011d16042e06483dd1a12345c2348d1482130424038814f09522ab2084c0710002154438481010192158c64f8195001e346402f8e6507b6376c06ac3cd00ed01c6085852b106e03541a6807100c603242b18c9e81ab20dc071800702020354084410b800e036401780e3020207ec0c54109897a004c0dc818a801b04042a0800d020f01a4680802c82073cac007410183021c24139801e801319dc00440fb9bbe013a078c0070442062a01bc48b090a00da077c5c1087d03a622b81d8813737540f4409788de1c742ee86150efe15e203cc5af01cd01ce03c807300de020e37f8ad480c7154c041404d8a86179c0268063012e026c2448b8d01fe072a003c00715190026003800881cf001c11940e5800e04da020c0070081007e003801e81c7001c54940e1800e111a06fc00717ed037600387fe81b7001c76a40d9800e24ea06ac00711c9034e00389da81a3001c35340cb800e2f32064c0071bd502f600386d0816b001c76b40b3800e2402058c0071c3502b600387e4814f001c3db40a5800e20c204ec0070fb1026e00389a0812f001c4f74093800e27fa048c0071411022e003891a8113001c4b14079800e277a03bc007144901ce0038a1480df001c4344069800e220a031c00712ad017e0038a9880b7001c4774057800e251a027c00714fd01360038a028093001c54f403d800e28a201bc007150500d600389aa805b001c4eb402b800e1f22014c007117d008e0038a4c8037001c00c8001120100660038a9c802f001c0118aa915190056003822e8027001c4a1400d88f201f2003c00f002a00640068079042a001c01f802d0eb239447a985a904562c4a003c019001a107400380630172011a006c013001a299c01687591ca2006400a80170ba200dc0898f1b042a006a009c019083a018c05c80128037013c4f581d28027004c00a82fd0e260d1c50b8e6f185a0c7c2ca805b14f9006600a815d0032006c00987130f7a0054017832113460c5408980290a0602b4097812b12f100a62e8807702d1006600c811300550066009802d0eb200344df85a9005200542718e810032012472889b10fda119c10a815d002600d400a402b805e003400a8013005a1d6400d8049002e29844df8e510056153c42c846712620854425834d003201bc0ae803580ae1b9c019c321023e292a015c5a91d76138a00dc11300d200344df801b005a1d6472880150b5200f4007800d137e001c01687610bbe1d6400a85a90052017c01584130b7229f425d80c90ea225f417b89c2803705d40068007005a1d640098365002a005c0078069009a00d407f8033042a006c53e809310ca1b9a026ca67005a1d64728804c80d3004c0038015008e1c4c03f87b50532006a019c049005a1d6472881c708ce276401989b080bf3b7c271404d8b5200f603f801b042a029201ac9bf002e16a40148c2504720342019c451005a1d5c6f487590e2a1c0c46a8b35180e161c3334013801a0834026802d0eb239442e8800d000e00540c5803513f200cc2a2899f13ba00f403f801313c500d6026802d0eb239440038015001a00cc01a807f009f006c10a822a806b003400a8007009a00cc2e8818b005a1d8c30b8759171639440098035009e22bc01e8a4e809f003400a8007009a00cc0484013801a0054003804d006617440c5841d00d2004c72d8c89138500ce2e8818b0c7600b43ab8de900c6057405c82fd083a00cc02f804f00d33a74442404f805a1d5c6f48017009e2bcc460808a809f3264027887c80bf15140408317144e284c027ce75001d00ce1a4800f00661602026c5d1000e00bc026805f0316224c039804f1dc632540348173008e088c4254069805a1d8c30b801713f601a4399852f127901ce02f803f143d017e00b8793009b00b43ac8e51001a00bc2d48edf00bd001e0068007009a3b7c01785a9005a1d64728805f89c615fc2f389411d922e92026c04d000e0054006807f007e044c2e88a4f110a32540c5404d802a006c10a8007001a1744513818b14e6299c0b74007802e17942dc8007009a287c299404d80be11e400a854f000e013473088891df5017e026840502d100d601a8048800f))) (q (q (ReplayFast.packedGroup 6 0x1cd2000c005003a004400080c90ac600fc07185c30012003a011cd350315007e00e8563002a00740028001002200fc07180c9001e006402f80110b8600dc004818f078a0112004c019004d001600a8011000a145c00484550f3a271438684170c1a2abc09e8baa8013001400e8015002203242b1803b061d001600e80c9003a158c00f801101c600742e18015000a0ecc004803f0f3a012c38f4009802200fc06d8033002200fc1ee818e800b007c00283b300450016008803f003a005410a8e6109be017c05e803b02022714002808d0b2e169400780770012025454b403b81c600747308011007e036c2e18033801e009e02f83db006e124c6ec8c9711d20f3401e4023802200fc00e80e300be1304011805701160c6c007402381c6004402f84c1007e036c00e85c3004614e43a087470c82178c27c80270066062c08882908067004402f80e3007e036c1448bd7135d009e02f8011007e036c29c87470bc633641498ced04920612011c02319b233d41408ced1f5a126c67e843508b633ea011c287050635dc6b68fad08b635e421a849b1af5007e008803f01b6005400e80e300be158c06484c11936007c0208397075e35f42d0810f0c160dd4050882100260a1c67f401f9cc2004401f83db003e2ddc01d401f802200fc03b401d802200fc0014015906e062c003802f11a2017a002c03f07b60012008c0a5003a009c1a3801117d20122008c0270022010c02780230b5a00542f284e50b16007c3974027831600b4011802700d217ac00a8800804f00b42f58027004616b400a84e70be618540198059031500ce0198007005a00540c580e10f9500ce00a80230b5a009c016807f0bd6062c27385f30065010e2028027805e009c00e80230b5a005400180490bca139c2f980430e1202bc02740438316008c00e806916e601ac01640278316008c2d68015000601242f284e70be60074009821b12620c2c016801f0202011a00ec18b004e09fc00e80690126005406f8b8d1d0e00b405880350006018c0d5804e804f005400e802300d2062c02f85e70026044474d402586ae179427380eb0be6185440b401d802a024c00e80490006062c008802d004e062c00a87cb03160444009401d8316024c30985e5004616b400a8011005a039402180770ed213945c687cb0b160854012801c808700b41b480430025005600a8018803700b40358034802b006c02f85470a82008c0098015009e01a4028802d0162014c049818b003e1cbc055807480a7017c2a3806b0025014600a801b009e008c028818a8037017c2a38013002a006c0348053005a003c04980230822056402a80490916025a02ac0230b9a18c40a8818a80a700d4318805280a3037c1ad403381ae004a00ec0231d4a108c0038a5100be04740714003801e007424e818b000600642f585af0ed2390403b80fb079a017a00ec18b0b5e000c2f5801904120074009818b01ae000a00ec04f001e1054318800303160bdc2d780770bd617b400e819d00be001c1e684bf00663d3436386c10aca390424684dd11fe16dc1ea4033809e00740128076803b013c00784150006062c2d7801900d205645c680ff003e2bd42cb8b7b090607ba001c003005a01dc20d801d00320144019834b00be003c017818b0bce16bc4c3821b09ca38e41838df70bba161417a8e5280a300741758013031600bc03485af043607d40288cbb177d007620d80d0800700b4035801d0316006402a800315aa054c7438069019605fa02ac05500be062c2d785e7003213942ee807700ba003c1e680fa80bb03fc00e8349001e01741e68551000e2f84130847708ae2bd40ef85a506850156007818b0b5e007402f85e7003201bc03883cd00aa01ca038c01906922b5405d874880df0074001406d8462080c3b9406b80da173c50b827f064600cc17e832119ce01aa036c32106461c4c13f8033023101ae6148318806b00d405980bd000e16ac00e8069012601243b4848f1c8238e4382818b00d6037c0118083176a013c20280dc80d7017c01f80c500ed00d60c5806b006a0122035c5af00be02f4011806b0ed214c400e806900923a6c09282151cee038a035c023003a01a4024806b01960594027406b880a006201ac01d0b5e17941a485ef00be00d43b482fd016e14c43a680e2806b017c00c80350c7619ca02ac091020a01ba012c00f07c60dcc07f80770046079c23d805f002a0f3402a834b004a069438c80850a6e0f9a02ac05f002a008c07f85ad1c5200b43b4807703ce11ec72085311e56054c772819b033e004c30688b104ca001c0af8b7705d900961a5805f004a067a028c08705d6034457e81f4806b133c20e80b900d2024c02485af0bce00b452980e90032139a014c029011200d4018c0f10f95004600e86b9012600cc008818a802f00c4028801700aa012400e834b00a2005c06340518bde02340284055801e01dc02f83cd000e12fc2d5834b01de316c17a87190aca1d2c0af40178bfe007400b401185fa0d2c00785e9002a00440174051803a0192019c01d002500c6023801d80a201ac00e834b1266003c0a985cd0066001c02f84bf0bfe00c463e405186960074028826105fa072404780550aae3bda035c01d06960bf42e6809b0bde154c240806300d90156019800700be150c25f85ab104100c621584830aae) (ReplayFast.packedGroup 5 0x6c00983b3002200040048007086a009a001c01b0026007c1d980050016000c6d3809f1979000e002800b0002001c006801b0026007c1d98011003210d46de8dcb198236e46d5838110520334001401f80360efc0094011801a008470580108033000400280210931004600d8013002a003400886030bea17fc002802103fe242404c4005803e006400286d88033006400d80110c0617fc009801500d9006600d80190025007e00d8011002617fc301801f003300643de401f80460abc00282de80130084000801f1502112c527803f0011007e0008006801300840178771124600342b5802b0012007c005802507660efc0548a95014613d456e402b802a0092004c021045a033c00440298386112c4a4400384a213d46e483ab077e1b6c6608db90cc2093c001401f8f7a1ddc00d87730021001e003800d8032007a003c021000e124c6e14007804214fc00380210ac5001e241802b00c225440148dc5002a001c2ff800c800f0084003800d80360042003c6030f7a001c00687b900d900ae01483b31b8900a628b8024804f36fc30d8db4804b006c0094005800a0972000c90d0001008e002885c804319ac000401f8866000200ec4650001006e2e480008033149c0004017800a0baa00ac5290001004e1ae800080230d14000400f864a0002006c00501f90026002814b00f5001e002822d019e052c1758d68800b066400040038072019a000c0010006004c3098035000e00440028919013a029c056802b0b5e017c00785450cc9001600280070022229c0014005800e000c00884c9141600040098613006a062c22d837f001e03fc0064003801e02d40c58005000600242458048801317a40618e4100be23fc03b4007802200fc00c818b01b200c400d8007003a00440c580150b56005c000800906a211fc02f804d01b20064012805a803700441b980148033005400b802c802b002400a8019002601a4100800e8033005400e800101c9005600e801a80270074024400980ca000600e800f001204040c5870900020124006c48b020d00060358013003200542f48009020200042e78179001a036c03c8088801b000400485cf02f217a4080818b0b5e039c00480490916003200cc01106e6002200ac54d0bd2002400085cf02f2040403c818a801300042e7800900d605e2004c02f001200542a880d30a82062c2d784e70be600b44988012802b00242a0818b002a0082004c00f0642001400480d9006e124c014805f079a0f746e0401581e200ba004ca5d0001001601f80108003007c00a801d000a154407180c90002295c008805f098200fc00c80bd074a170c28b84f70046)) (q (ReplayFast.packedGroup 1 0x246b78439086a2d8c0768d70801336641264005802e000e006801b0002001c00980050016008400c80110766000c3b8803f00122bbc0148dca8013) (ReplayFast.packedGroup 0 0x1e00740008021000a000c0038025002a0ecc1df822d005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29168 : (runProg 6 (evenMask 217) (s29168,get4 s29168 0) p29168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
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
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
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
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h56 h64 h76 h84 h90 h91 h95 h98 h100 h103 h104 h107 h109 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s29168 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4646 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z830 1),(R (R Z5651 u56 56) u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u7 Z1996 7),Z6452,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5053 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R (R Z5851 u56 56) u120 120),Z1077,Z1077⟩,⟨(R u126 Z2394 126),Z6666,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3441⟩,⟨⟨Z446,(R Z5231 u117 117),Z446,Z446⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6062 u28 28),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2646,Z7038,Z2646,Z2646⟩,Z3707⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5402 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R Z6256 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2945 57),(R Z7578 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4706,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z879,(R Z5748 u117 117),Z879,Z879⟩,⟨Z2151,Z6506,Z2151,Z2151⟩,(R Z3234 u64 64)⟩,⟨⟨Z298,(R (R Z5087 u84 84) u90 90),Z298,Z298⟩,⟨Z1114,Z5874,Z1114,Z1114⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6754 u28 28),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3501⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z5275,(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u91 (R u76 Z1426 76) 91),Z6120,(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R (R Z2691 u36 36) u56 56),Z7200,(R (R Z2691 u36 36) u56 56),(R (R Z2691 u36 36) u56 56)⟩,Z3756⟩,⟨⟨Z702,Z5519,Z702,Z702⟩,⟨(R Z1735 u36 36),(R Z6316 u95 95),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2961 121),(R Z7654 u95 95),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4243 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4920 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z954 91),Z5777,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u43 Z2207 43),(R Z6554 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3319⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z5147 u84 84),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R u7 Z1143 7),Z5972,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2518 57),(R Z6845 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3563⟩,⟨⟨(R u76 Z588 76),(R Z5309 u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1497 u95 95),Z6172,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2772,Z7288,Z2772,Z2772⟩,Z3805⟩,⟨⟨(R u71 Z740 71),(R Z5568 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1864 100),Z6360,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z7756 u28 28),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4990,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,(R Z5831 u109 109),Z1023,Z1023⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6614 u98 98),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3359⟩,⟨⟨Z387,(R Z5182 u84 84),Z387,Z387⟩,⟨(R Z1206 u56 56),Z6014,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2607 u98 98),Z6975,(R Z2607 u98 98),(R Z2607 u98 98)⟩,Z3616⟩,⟨⟨Z621,(R (R (R Z5370 u56 56) u90 90) u120 120),Z621,Z621⟩,⟨(R Z1578 u27 27),Z6206,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2869,Z7497,Z2869,Z2869⟩,Z3863⟩,⟨⟨Z794,(R Z5613 u117 117),Z794,Z794⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),Z6408,(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,Z3121,(R (R Z4543 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4662 u56 56) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),Z5715,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z2071 104),Z6466,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u126 Z3206 126)⟩,⟨⟨Z268,(R Z5063 u84 84),Z268,Z268⟩,⟨Z1088,(R Z5858 u117 117),Z1088,Z1088⟩,⟨(R u43 Z2407 43),Z6692,(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3447⟩,⟨⟨(R Z462 u12 12),Z5241,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6080,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2656,Z7067,Z2656,Z2656⟩,Z3713⟩,⟨⟨Z680,(R Z5407 u90 90),Z680,Z680⟩,⟨(R u1 Z1677 1),Z6272,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2949 121),(R (R Z7589 u28 28) u98 98),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4091 u109 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z909,Z5752,Z909,Z909⟩,⟨Z2166,Z6520,Z2166,Z2166⟩,(R Z3260 u95 95)⟩,⟨⟨(R u7 Z315 7),(R (R Z5111 u84 84) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1123,Z5906,Z1123,Z1123⟩,⟨(R u104 Z2482 104),(R Z6796 u28 28),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3517⟩,⟨⟨(R u76 Z576 76),(R Z5290 u109 109),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1447,(R Z6130 u28 28),Z1447,Z1447⟩,⟨(R u100 Z2706 100),(R Z7238 u28 28),(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3763⟩,⟨⟨(R u7 Z707 7),(R (R Z5539 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u43 Z1782 43),Z6324,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7693 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4933 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z971,(R Z5784 u117 117),Z971,Z971⟩,⟨Z2242,(R (R Z6570 u95 95) u98 98),Z2242,Z2242⟩,Z3324⟩,⟨⟨(R u7 Z337 7),(R (R Z5153 u84 84) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),Z5984,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2542 121),Z6905,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3569⟩,⟨⟨(R u76 Z594 76),(R Z5335 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u126 Z1535 126),Z6180,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2789 62),Z7337,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3823⟩,⟨⟨(R Z754 u95 95),(R (R Z5574 u56 56) u120 120),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1874,(R Z6370 u98 98),Z1874,Z1874⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7766 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,Z4416⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5010,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1046,(R (R (R Z5835 u56 56) u109 109) u120 120),Z1046,Z1046⟩,⟨Z2310,(R Z6626 u98 98),Z2310,Z2310⟩,Z3376⟩,⟨⟨(R u1 Z402 1),(R (R Z5189 u84 84) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1229 u84 84),Z6026,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2612 u98 98),Z6986,(R Z2612 u98 98),(R Z2612 u98 98)⟩,Z3632⟩,⟨⟨Z631,(R (R Z5378 u90 90) u117 117),Z631,Z631⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6220,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u120 120),Z7518,(R (R (R Z2875 u103 103) u117 117) u120 120),(R (R (R Z2875 u103 103) u117 117) u120 120)⟩,Z3873⟩,⟨⟨Z798,(R (R (R Z5629 u56 56) u109 109) u120 120),Z798,Z798⟩,⟨(R Z1949 u46 46),(R Z6416 u95 95),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4577 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4671,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R Z5734 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6484,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,(R u126 Z3210 126)⟩,⟨⟨Z290,(R Z5071 u84 84),Z290,Z290⟩,⟨(R Z1098 u30 30),(R (R (R Z5863 u56 56) u117 117) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2437,Z6700,Z2437,Z2437⟩,Z3456⟩,⟨⟨(R u76 Z477 76),Z5258,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u91 Z1375 91),Z6102,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2661,(R Z7133 u28 28),Z2661,Z2661⟩,Z3729⟩,⟨⟨Z689,(R (R Z5413 u90 90) u117 117),Z689,Z689⟩,⟨(R u65 Z1701 65),Z6288,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2953 121),(R Z7594 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4112 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4724 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5765 u56 56) u109 109) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2187 u98 98),Z6528,(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u71 Z319 71),(R (R Z5119 u84 84) u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1127,Z5950,Z1127,Z1127⟩,⟨(R u104 Z2489 104),(R Z6808 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3524⟩,⟨⟨(R u76 Z580 76),Z5297,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1464,(R Z6138 u98 98),Z1464,Z1464⟩,⟨Z2729,Z7246,Z2729,Z2729⟩,Z3780⟩,⟨⟨(R u7 Z716 7),(R (R Z5548 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6340,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7717,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R (R Z4303 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4950 u90 90),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z977,(R Z5818 u109 109),Z977,Z977⟩,⟨Z2254,(R Z6580 u95 95),Z2254,Z2254⟩,Z3333⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),(R Z5992 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2570,Z6926,Z2570,Z2570⟩,Z3596⟩,⟨⟨(R u76 Z598 76),(R Z5347 u90 90),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u126 Z1546 126),Z6190,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2816 126),Z7420,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3835⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5581 u56 56) u117 117) u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1888,Z6386,Z1888,Z1888⟩,⟨Z3071,(R Z7802 u98 98),Z3071,Z3071⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z5032 u109 109) u117 117),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1054,(R (R Z5840 u56 56) u120 120),Z1054,Z1054⟩,⟨(R Z2319 u46 46),Z6642,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3386⟩,⟨⟨(R u65 Z418 65),(R Z5195 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6040,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2623,(R Z7003 u95 95),Z2623,Z2623⟩,Z3644⟩,⟨⟨(R Z650 u109 109),(R (R Z5390 u90 90) u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1649,Z6228,Z1649,Z1649⟩,⟨(R u57 Z2936 57),(R Z7528 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3877⟩,⟨⟨(R u76 Z803 76),(R Z5639 u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1960,Z6424,Z1960,Z1960⟩,(R u62 Z3181 62),Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4698 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z868,(R (R Z5740 u56 56) u120 120),Z868,Z868⟩,⟨(R u121 Z2119 121),(R Z6494 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3230⟩,⟨⟨Z294,(R (R (R Z5080 u84 84) u90 90) u109 109),Z294,Z294⟩,⟨Z1103,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1103,Z1103⟩,⟨(R (R Z2452 u103 103) u107 107),Z6708,(R (R Z2452 u103 103) u107 107),(R (R Z2452 u103 103) u107 107)⟩,Z3471⟩,⟨⟨(R Z491 u90 90),(R (R Z5265 u56 56) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R u91 Z1390 91) u95 95),Z6112,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2668,Z7172,Z2668,Z2668⟩,Z3738⟩,⟨⟨Z696,(R Z5417 u90 90),Z696,Z696⟩,⟨Z1720,Z6300,Z1720,Z1720⟩,⟨(R u121 Z2957 121),Z7627,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4910 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z938 u27 27),(R (R Z5771 u56 56) u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u43 Z2198 43),(R (R Z6538 u28 28) u98 98),(R u43 Z2198 43),(R u43 Z2198 43)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z325 71),(R Z5125 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),Z5962,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2503,Z6835,Z2503,Z2503⟩,Z3534⟩,⟨⟨(R u76 Z584 76),Z5302,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1472 u30 30),Z6162,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2740,(R Z7261 u95 95),Z2740,Z2740⟩,Z3789⟩,⟨⟨(R u7 Z723 7),(R Z5561 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1854 100),Z6352,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u57 Z3019 57),(R (R Z7745 u28 28) u98 98),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4390 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4976 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z986,(R (R Z5824 u109 109) u117 117),Z986,Z986⟩,⟨(R u100 Z2282 100),(R Z6594 u95 95),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3352⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1193,(R Z6000 u98 98),Z1193,Z1193⟩,⟨Z2581,Z6958,Z2581,Z2581⟩,Z3611⟩,⟨⟨Z609,(R Z5351 u90 90),Z609,Z609⟩,⟨Z1562,(R Z6198 u95 95),Z1562,Z1562⟩,⟨Z2836,Z7473,Z2836,Z2836⟩,Z3859⟩,⟨⟨Z787,(R (R Z5585 u56 56) u120 120),Z787,Z787⟩,⟨Z1897,Z6398,Z1897,Z1897⟩,⟨(R (R Z3094 u28 28) u64 64),Z7841,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4464⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5045,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1073 u117 117),Z5846,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u126 Z2388 126),Z6650,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3422⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1244 57),Z6056,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2635,Z7026,Z2635,Z2635⟩,Z3661⟩,⟨⟨Z654,(R (R Z5396 u90 90) u109 109),Z654,Z654⟩,⟨(R Z1655 u95 95),Z6244,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R u57 Z2941 57),Z7563,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3881⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1990 7),Z6442,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3198 126),(R (R Z4636 u109 109) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4647 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),Z5652,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1997 7),(R Z6456 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5054 u56 56) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,Z5852,Z1079,Z1079⟩,⟨Z2401,Z6668,Z2401,Z2401⟩,Z3443⟩,⟨⟨Z450,(R (R Z5232 u56 56) u120 120),Z450,Z450⟩,⟨(R u121 Z1279 121),(R Z6068 u95 95),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2651,Z7042,Z2651,Z2651⟩,Z3708⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5404 u90 90) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R Z6260 u95 95),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2946 57),Z7584,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3967⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4707,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,(R Z5749 u117 117),Z882,Z882⟩,⟨(R Z2157 u46 46),Z6508,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3245⟩,⟨⟨(R u7 Z305 7),(R Z5105 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1115,Z5878,Z1115,Z1115⟩,⟨(R (R Z2477 u46 46) u64 64),Z6789,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3503⟩,⟨⟨(R u76 Z573 76),Z5276,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u91 Z1427 91),Z6124,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2694,(R Z7205 u28 28),Z2694,Z2694⟩,Z3759⟩,⟨⟨Z703,Z5520,Z703,Z703⟩,⟨(R Z1736 u36 36),(R Z6318 u98 98),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u121 Z2962 121),Z7674,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4244 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4923,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z958 91),(R (R Z5780 u56 56) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u43 Z2208 43),(R Z6562 u28 28),(R u43 Z2208 43),(R u43 Z2208 43)⟩,Z3321⟩,⟨⟨Z334,(R (R Z5149 u84 84) u109 109),Z334,Z334⟩,⟨(R u7 Z1145 7),Z5974,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2521 57),(R Z6846 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3564⟩,⟨⟨(R u76 Z589 76),(R (R Z5310 u56 56) u120 120),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1498,Z6174,Z1498,Z1498⟩,⟨(R u62 Z2777 62),Z7289,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3806⟩,⟨⟨(R u71 Z742 71),(R (R Z5569 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 (R Z1868 u98 98) 100),(R Z6362 u28 28),(R u100 (R Z1868 u98 98) 100),(R u100 (R Z1868 u98 98) 100)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7763 u28 28),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5002,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1027,(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),Z1027,Z1027⟩,⟨(R u76 Z2287 76),(R Z6618 u98 98),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3372⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1207 u56 56),Z6018,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2608,Z6976,Z2608,Z2608⟩,Z3618⟩,⟨⟨Z623,(R Z5371 u90 90),Z623,Z623⟩,⟨(R Z1579 u27 27),Z6208,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u120 120),Z7499,(R (R (R Z2872 u103 103) u117 117) u120 120),(R (R (R Z2872 u103 103) u117 117) u120 120)⟩,Z3864⟩,⟨⟨(R u76 Z795 76),(R (R Z5614 u56 56) u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1924,(R Z6410 u28 28),Z1924,Z1924⟩,Z3124,(R (R Z4544 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4663 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R Z5728 u109 109) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6468,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R u126 Z3207 126)⟩,⟨⟨Z269,(R Z5066 u84 84),Z269,Z269⟩,⟨Z1092,(R Z5859 u117 117),Z1092,Z1092⟩,⟨(R u43 Z2413 43),Z6694,(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3451⟩,⟨⟨(R u76 Z467 76),(R Z5243 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6092,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2657,Z7091,Z2657,Z2657⟩,Z3715⟩,⟨⟨Z683,(R (R (R Z5409 u56 56) u90 90) u120 120),Z683,Z683⟩,⟨(R u1 Z1678 1),Z6280,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2950 121),(R Z7590 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4095⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4716 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5761 u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2183 u98 98),Z6522,(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R Z3261 u95 95)⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1124,Z5910,Z1124,Z1124⟩,⟨(R u104 Z2485 104),Z6802,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3519⟩,⟨⟨(R u76 Z577 76),(R Z5291 u109 109),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1458,(R Z6132 u28 28),Z1458,Z1458⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7240 u98 98),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3775⟩,⟨⟨(R u7 Z710 7),Z5540,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1788 u36 36),Z6328,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7694 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4283 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4934 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z973,(R Z5785 u117 117),Z973,Z973⟩,⟨(R u43 Z2243 43),(R (R Z6572 u95 95) u98 98),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3325⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),Z5986,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2547 121),Z6911,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3570⟩,⟨⟨(R u76 Z595 76),(R (R Z5336 u90 90) u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u126 Z1536 126),Z6182,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2790 62),(R Z7358 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3824⟩,⟨⟨Z758,(R Z5577 u117 117),Z758,Z758⟩,⟨Z1876,Z6374,Z1876,Z1876⟩,⟨(R u121 Z3055 121),(R Z7767 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4418⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5018 u56 56) u120 120),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1047,(R (R (R Z5836 u56 56) u109 109) u120 120),Z1047,Z1047⟩,⟨Z2313,(R Z6628 u98 98),Z2313,Z2313⟩,Z3382⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6028,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2613,Z6990,Z2613,Z2613⟩,Z3633⟩,⟨⟨Z646,(R (R (R Z5379 u56 56) u90 90) u120 120),Z646,Z646⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6222,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2876 u103 103) u120 120),Z7520,(R (R Z2876 u103 103) u120 120),(R (R Z2876 u103 103) u120 120)⟩,Z3874⟩,⟨⟨Z799,(R Z5630 u109 109),Z799,Z799⟩,⟨(R u104 Z1952 104),(R Z6418 u98 98),(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4579 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4682 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,(R (R Z5735 u56 56) u120 120),Z859,Z859⟩,⟨(R u57 Z2089 57),Z6486,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3211⟩,⟨⟨Z291,(R Z5072 u84 84),Z291,Z291⟩,⟨(R Z1100 u30 30),(R (R Z5866 u56 56) u120 120),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u109 109),Z6702,(R (R (R Z2448 u103 103) u107 107) u109 109),(R (R (R Z2448 u103 103) u107 107) u109 109)⟩,Z3458⟩,⟨⟨(R u76 Z479 76),Z5261,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u91 Z1376 91),Z6104,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2663,Z7157,Z2663,Z2663⟩,Z3733⟩,⟨⟨Z692,(R (R Z5414 u90 90) u117 117),Z692,Z692⟩,⟨(R u65 Z1703 65),Z6292,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2954 121),(R Z7595 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4114⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4726 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5766 u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2188 u98 98),Z6530,(R Z2188 u98 98),(R Z2188 u98 98)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u71 Z320 71),(R Z5120 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1128,Z5956,Z1128,Z1128⟩,⟨(R u104 Z2495 104),Z6814,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3528⟩,⟨⟨(R u76 Z581 76),(R Z5299 u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1469 u30 30),Z6144,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2731,Z7247,Z2731,Z2731⟩,Z3782⟩,⟨⟨(R u7 Z719 7),Z5550,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6342,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7729,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R (R Z4304 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨Z88,Z4968,Z88,Z88⟩,⟨Z980,(R (R Z5819 u109 109) u117 117),Z980,Z980⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z6586 u95 95),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,Z3337⟩,⟨⟨(R u71 Z363 71),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),(R Z5994 u95 95),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2572,Z6929,Z2572,Z2572⟩,Z3606⟩,⟨⟨Z599,(R (R Z5348 u90 90) u117 117),Z599,Z599⟩,⟨Z1555,Z6192,Z1555,Z1555⟩,⟨(R u126 Z2818 126),Z7428,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3837⟩,⟨⟨(R Z780 u12 12),(R Z5582 u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1893,Z6392,Z1893,Z1893⟩,⟨Z3079,(R Z7817 u98 98),Z3079,Z3079⟩,(R (R Z4459 u56 56) u120 120)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5033 u56 56) u109 109) u120 120),Z194,Z194⟩,⟨Z1060,Z5841,Z1060,Z1060⟩,⟨(R Z2320 u46 46),Z6644,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3388⟩,⟨⟨(R u65 Z421 65),(R Z5197 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6044,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2629,Z7016,Z2629,Z2629⟩,Z3645⟩,⟨⟨(R Z651 u109 109),(R (R (R Z5393 u90 90) u109 109) u117 117),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1652,Z6232,Z1652,Z1652⟩,⟨(R u57 Z2938 57),(R Z7529 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3878⟩,⟨⟨Z804,(R (R Z5640 u56 56) u120 120),Z804,Z804⟩,⟨(R u104 Z1965 104),Z6428,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z4623 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4699 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,(R (R Z5744 u56 56) u120 120),Z875,Z875⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z6496 u28 28),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3231⟩,⟨⟨Z295,(R (R Z5081 u84 84) u90 90),Z295,Z295⟩,⟨Z1105,(R (R (R Z5870 u56 56) u117 117) u120 120),Z1105,Z1105⟩,⟨(R (R (R Z2453 u103 103) u107 107) u109 109),Z6709,(R (R (R Z2453 u103 103) u107 107) u109 109),(R (R (R Z2453 u103 103) u107 107) u109 109)⟩,Z3472⟩,⟨⟨Z493,Z5266,Z493,Z493⟩,⟨(R u91 Z1391 91),Z6114,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2670,(R Z7194 u98 98),Z2670,Z2670⟩,Z3739⟩,⟨⟨Z699,(R Z5513 u109 109),Z699,Z699⟩,⟨Z1729,Z6304,Z1729,Z1729⟩,⟨(R u121 Z2958 121),Z7637,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4913 u84 84) u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z940,Z5772,Z940,Z940⟩,⟨(R u43 Z2200 43),(R Z6542 u28 28),(R u43 Z2200 43),(R u43 Z2200 43)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u71 Z327 71),(R Z5138 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),Z5964,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2507,Z6837,Z2507,Z2507⟩,Z3545⟩,⟨⟨(R u76 Z585 76),(R (R Z5304 u56 56) u120 120),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1490,Z6164,Z1490,Z1490⟩,⟨Z2741,(R Z7263 u95 95),Z2741,Z2741⟩,Z3794⟩,⟨⟨(R u7 Z725 7),(R (R Z5562 u109 109) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6356,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u57 Z3020 57),(R Z7750 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4391 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4977,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z989,(R (R (R Z5825 u56 56) u109 109) u120 120),Z989,Z989⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z6596 u95 95),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3353⟩,⟨⟨(R u71 Z368 71),(R Z5176 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1199,Z6002,Z1199,Z1199⟩,⟨Z2582,(R Z6961 u28 28),Z2582,Z2582⟩,Z3613⟩,⟨⟨Z615,(R Z5363 u90 90),Z615,Z615⟩,⟨Z1563,(R Z6200 u95 95),Z1563,Z1563⟩,⟨Z2837,Z7485,Z2837,Z2837⟩,Z3860⟩,⟨⟨Z788,Z5586,Z788,Z788⟩,⟨(R (R Z1919 u103 103) u109 109),Z6400,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7842,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,Z4466⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5047 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1074 u117 117),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u126 Z2390 126),Z6652,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3425⟩,⟨⟨(R u65 Z431 65),(R Z5206 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1245 57),Z6058,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2637,Z7033,Z2637,Z2637⟩,Z3663⟩,⟨⟨Z657,(R (R Z5399 u90 90) u117 117),Z657,Z657⟩,⟨(R Z1656 u95 95),Z6248,(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R u57 Z2942 57),Z7565,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3882⟩,⟨⟨(R u1 Z817 1),(R Z5648 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1992 7),Z6444,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3199 126),(R (R (R Z4639 u56 56) u109 109) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4648 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R Z5713 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z6460 u95 95),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,(R u126 Z3204 126)⟩,⟨⟨Z247,(R (R Z5055 u56 56) u120 120),Z247,Z247⟩,⟨Z1080,(R (R Z5854 u56 56) u120 120),Z1080,Z1080⟩,⟨(R u43 Z2402 43),Z6672,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3445⟩,⟨⟨Z459,Z5233,Z459,Z459⟩,⟨(R u121 Z1280 121),(R Z6070 u98 98),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2652,(R Z7044 u95 95),Z2652,Z2652⟩,Z3710⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5405 u56 56) u90 90) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R Z6264 u98 98),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2947 57),Z7586,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4710 u56 56) u117 117) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z887,(R (R Z5750 u56 56) u120 120),Z887,Z887⟩,⟨(R Z2159 u46 46),Z6512,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3258⟩,⟨⟨(R u7 Z308 7),(R (R Z5107 u84 84) u109 109),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1118,Z5898,Z1118,Z1118⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6793,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3505⟩,⟨⟨(R u76 Z574 76),(R (R Z5288 u109 109) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u91 (R u76 Z1430 76) 91),Z6126,(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R u100 Z2695 100),(R Z7217 u28 28),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3760⟩,⟨⟨Z704,(R Z5534 u109 109),Z704,Z704⟩,⟨Z1765,(R Z6320 u98 98),Z1765,Z1765⟩,⟨(R u121 Z2963 121),Z7684,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4927,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z961 91),Z5781,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u43 Z2210 43),(R Z6566 u28 28),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3322⟩,⟨⟨(R u7 Z335 7),(R Z5150 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),Z5978,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2535 121),(R Z6847 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3566⟩,⟨⟨(R u76 Z591 76),(R (R Z5311 u56 56) u120 120),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1499 u95 95),Z6176,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u62 Z2780 62),(R Z7322 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3808⟩,⟨⟨(R u71 Z746 71),Z5571,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1871,(R Z6364 u28 28),Z1871,Z1871⟩,⟨(R u121 Z3045 121),(R Z7764 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4411 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R Z5008 u117 117),Z141,Z141⟩,⟨Z1032,(R (R Z5833 u109 109) u117 117),Z1032,Z1032⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z6620 u98 98),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3373⟩,⟨⟨(R u1 Z392 1),(R Z5186 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1210,Z6020,Z1210,Z1210⟩,⟨(R Z2610 u98 98),Z6979,(R Z2610 u98 98),(R Z2610 u98 98)⟩,Z3619⟩,⟨⟨Z625,(R (R Z5374 u90 90) u109 109),Z625,Z625⟩,⟨Z1606,Z6212,Z1606,Z1606⟩,⟨(R (R Z2873 u117 117) u120 120),Z7510,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,Z3866⟩,⟨⟨(R u76 Z796 76),Z5615,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1931,(R Z6412 u28 28),Z1931,Z1931⟩,(R u62 (R u57 Z3125 57) 62),Z4548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4664 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5729 u56 56) u109 109) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),Z6472,(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,(R u126 Z3208 126)⟩,⟨⟨Z270,(R (R Z5069 u84 84) u117 117),Z270,Z270⟩,⟨Z1095,(R (R Z5860 u56 56) u120 120),Z1095,Z1095⟩,⟨Z2415,Z6695,Z2415,Z2415⟩,Z3452⟩,⟨⟨(R u76 Z470 76),(R (R Z5244 u56 56) u120 120),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u91 Z1369 91),Z6094,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2658,(R Z7097 u28 28),Z2658,Z2658⟩,Z3719⟩,⟨⟨Z686,(R Z5410 u90 90),Z686,Z686⟩,⟨(R u65 Z1698 65),Z6284,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2951 121),(R Z7591 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4109 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4722 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5762 u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2185,Z6524,Z2185,Z2185⟩,(R Z3263 u95 95)⟩,⟨⟨(R u7 Z317 7),(R Z5113 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1125,(R Z5918 u95 95),Z1125,Z1125⟩,⟨Z2487,Z6804,Z2487,Z2487⟩,Z3521⟩,⟨⟨(R u76 Z578 76),(R Z5294 u117 117),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1459,(R Z6134 u95 95),Z1459,Z1459⟩,⟨Z2722,Z7241,Z2722,Z2722⟩,Z3776⟩,⟨⟨(R u7 Z713 7),(R Z5543 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1794 100),Z6334,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7695 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4948 u90 90) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z974,(R (R Z5786 u56 56) u120 120),Z974,Z974⟩,⟨(R u43 Z2245 43),(R Z6574 u95 95),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3326⟩,⟨⟨(R u7 Z340 7),(R Z5155 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),Z5988,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2548 121),Z6920,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3589⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u126 Z1541 126),Z6184,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2792 62),Z7407,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3830⟩,⟨⟨Z774,(R (R Z5578 u56 56) u120 120),Z774,Z774⟩,⟨Z1879,Z6376,Z1879,Z1879⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7781 u95 95),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩,Z4420⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z5030 u109 109),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1049,(R Z5837 u109 109),Z1049,Z1049⟩,⟨(R Z2316 u46 46),Z6632,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3384⟩,⟨⟨(R u1 Z405 1),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6032,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2619,Z6991,Z2619,Z2619⟩,Z3635⟩,⟨⟨(R Z647 u109 109),(R Z5380 u90 90),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6224,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2877 u103 103) u117 117),Z7521,(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩,Z3875⟩,⟨⟨Z800,(R Z5631 u109 109),Z800,Z800⟩,⟨(R u104 Z1953 104),(R Z6420 u98 98),(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u126 (R u121 Z3151 121) 126),(R (R Z4580 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4683 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,Z5736,Z864,Z864⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6488,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3228⟩,⟨⟨Z292,(R (R Z5075 u84 84) u90 90),Z292,Z292⟩,⟨(R Z1101 u30 30),(R (R Z5867 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u109 109),Z6704,(R (R (R Z2449 u103 103) u107 107) u109 109),(R (R (R Z2449 u103 103) u107 107) u109 109)⟩,Z3469⟩,⟨⟨(R u76 Z481 76),Z5262,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R u91 Z1388 91) u95 95),Z6108,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2665,Z7162,Z2665,Z2665⟩,Z3735⟩,⟨⟨Z693,(R (R (R Z5415 u56 56) u90 90) u120 120),Z693,Z693⟩,⟨(R u65 Z1704 65),Z6296,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2955 121),(R Z7596 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4727 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,Z5768,Z917,Z917⟩,⟨(R u43 Z2194 43),Z6532,(R u43 Z2194 43),(R u43 Z2194 43)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z321 71),(R (R Z5123 u84 84) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,Z5958,Z1129,Z1129⟩,⟨(R u104 Z2498 104),Z6816,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3531⟩,⟨⟨(R u76 Z582 76),(R (R Z5300 u56 56) u120 120),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1470 u30 30),Z6148,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2735,(R Z7254 u28 28),Z2735,Z2735⟩,Z3786⟩,⟨⟨(R u7 Z720 7),(R Z5559 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6348,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7734 u28 28) u95 95),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4971 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,(R (R (R Z5820 u56 56) u109 109) u120 120),Z982,Z982⟩,⟨(R u100 Z2279 100),(R Z6588 u95 95),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3341⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5171 u84 84) u109 109),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1174 71),(R Z5996 u95 95),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2576,Z6931,Z2576,Z2576⟩,Z3609⟩,⟨⟨Z605,(R (R (R Z5349 u56 56) u90 90) u120 120),Z605,Z605⟩,⟨Z1556,(R Z6194 u28 28),Z1556,Z1556⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7449 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3854⟩,⟨⟨(R Z783 u12 12),(R Z5583 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1894,Z6394,Z1894,Z1894⟩,⟨(R Z3092 u64 64),Z7827,(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R Z4460 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5035 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1070,(R Z5843 u117 117),Z1070,Z1070⟩,⟨Z2321,Z6646,Z2321,Z2321⟩,Z3413⟩,⟨⟨(R u65 Z422 65),(R Z5201 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,Z6048,Z1235,Z1235⟩,⟨Z2632,Z7021,Z2632,Z2632⟩,Z3649⟩,⟨⟨Z652,(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),Z652,Z652⟩,⟨(R Z1653 u95 95),Z6236,(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨(R u57 Z2939 57),(R Z7535 u95 95),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3879⟩,⟨⟨Z808,Z5641,Z808,Z808⟩,⟨(R u104 Z1966 104),Z6434,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u126 Z3195 126),(R Z4627 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4700 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z877,Z5745,Z877,Z877⟩,⟨Z2136,(R Z6500 u95 95),Z2136,Z2136⟩,(R Z3232 u64 64)⟩,⟨⟨Z296,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z296,Z296⟩,⟨Z1108,(R Z5871 u117 117),Z1108,Z1108⟩,⟨Z2454,Z6710,Z2454,Z2454⟩,Z3491⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z5273 u117 117),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R (R u91 Z1392 91) u95 95),Z6116,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2675,Z7198,Z2675,Z2675⟩,Z3741⟩,⟨⟨Z700,(R Z5517 u117 117),Z700,Z700⟩,⟨Z1732,Z6306,Z1732,Z1732⟩,⟨(R u121 Z2959 121),Z7641,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4917 u84 84) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z942 u27 27),Z5773,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u43 Z2202 43),(R Z6546 u28 28),(R u43 Z2202 43),(R u43 Z2202 43)⟩,Z3317⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),Z5968,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2509 57),(R Z6841 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3547⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1495 u95 95),Z6166,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2744,(R Z7270 u98 98),Z2744,Z2744⟩,Z3801⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5563 u56 56) u109 109) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6358,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z7751 u28 28),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩,(R Z4392 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4987 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z992 u28 28),(R (R Z5828 u109 109) u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u76 Z2284 76),(R Z6600 u95 95),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3355⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1203,Z6004,Z1203,Z1203⟩,⟨Z2585,Z6965,Z2585,Z2585⟩,Z3614⟩,⟨⟨Z618,(R (R Z5365 u90 90) u109 109),Z618,Z618⟩,⟨(R Z1574 u27 27),(R Z6202 u98 98),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2839,Z7490,Z2839,Z2839⟩,Z3861⟩,⟨⟨(R u76 Z790 76),(R (R Z5605 u56 56) u120 120),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),Z6404,(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨Z3118,Z7850,Z3118,Z3118⟩,Z4467⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5048 u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1075 u117 117),(R Z5849 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u126 Z2391 126),Z6660,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3427⟩,⟨⟨Z436,(R Z5207 u90 90),Z436,Z436⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6059,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2643,Z7035,Z2643,Z2643⟩,Z3675⟩,⟨⟨Z663,(R (R (R Z5400 u56 56) u90 90) u120 120),Z663,Z663⟩,⟨(R Z1657 u95 95),Z6252,(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨(R u57 Z2943 57),Z7566,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3883⟩,⟨⟨(R u1 Z823 1),(R Z5649 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1993 7),Z6448,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3200 126),(R (R (R Z4640 u56 56) u109 109) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4651,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R (R Z5714 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z6464 u98 98),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,(R u126 Z3205 126)⟩,⟨⟨Z267,(R Z5060 u84 84),Z267,Z267⟩,⟨Z1082,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1082,Z1082⟩,⟨Z2404,Z6690,Z2404,Z2404⟩,Z3446⟩,⟨⟨Z460,(R Z5239 u109 109),Z460,Z460⟩,⟨(R (R Z1310 u28 28) u30 30),Z6076,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2655,Z7051,Z2655,Z2655⟩,Z3712⟩,⟨⟨Z679,(R Z5406 u90 90),Z679,Z679⟩,⟨(R u1 Z1674 1),Z6268,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2948 57),(R (R Z7588 u28 28) u95 95),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4067⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z897,(R (R Z5751 u56 56) u120 120),Z897,Z897⟩,⟨(R Z2161 u46 46),Z6518,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R Z3259 u95 95)⟩,⟨⟨(R u7 Z309 7),(R Z5108 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1121,Z5902,Z1121,Z1121⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6795,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3512⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5289 u56 56) u109 109) u120 120),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u76 Z1439 76),Z6128,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u100 Z2700 100),Z7224,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3762⟩,⟨⟨Z705,(R Z5538 u117 117),Z705,Z705⟩,⟨(R u43 Z1779 43),Z6322,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R u121 Z2964 121),(R Z7690 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4932,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5783 u56 56) u117 117) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u43 Z2212 43),(R Z6568 u28 28),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3323⟩,⟨⟨(R u7 Z336 7),(R Z5151 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),Z5980,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2541 121),Z6895,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3568⟩,⟨⟨(R u76 Z592 76),Z5312,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u126 Z1530 126),Z6178,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2781 62),(R Z7333 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3809⟩,⟨⟨(R u71 Z749 71),(R Z5573 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1873,(R Z6368 u95 95),Z1873,Z1873⟩,⟨(R u121 Z3046 121),(R Z7765 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4412 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5009 u56 56) u120 120),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1044,(R (R Z5834 u109 109) u117 117),Z1044,Z1044⟩,⟨Z2306,(R Z6622 u98 98),Z2306,Z2306⟩,Z3375⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1222,Z6022,Z1222,Z1222⟩,⟨(R Z2611 u98 98),Z6980,(R Z2611 u98 98),(R Z2611 u98 98)⟩,Z3620⟩,⟨⟨Z628,(R Z5375 u90 90),Z628,Z628⟩,⟨Z1614,Z6218,Z1614,Z1614⟩,⟨(R (R (R Z2874 u103 103) u117 117) u120 120),(R Z7512 u28 28),(R (R (R Z2874 u103 103) u117 117) u120 120),(R (R (R Z2874 u103 103) u117 117) u120 120)⟩,Z3868⟩,⟨⟨(R u76 Z797 76),Z5616,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z6414 u95 95),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,(R u62 (R u57 Z3129 57) 62),Z4562⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4666,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R Z5730 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2083,Z6480,Z2083,Z2083⟩,(R u126 Z3209 126)⟩,⟨⟨Z271,(R (R (R Z5070 u56 56) u84 84) u120 120),Z271,Z271⟩,⟨(R Z1097 u30 30),(R (R Z5861 u56 56) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2425,Z6698,Z2425,Z2425⟩,Z3454⟩,⟨⟨Z473,Z5246,Z473,Z473⟩,⟨(R u91 Z1370 91),Z6100,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2660,Z7104,Z2660,Z2660⟩,Z3722⟩,⟨⟨Z687,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z687,Z687⟩,⟨(R u65 Z1700 65),Z6286,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2952 121),(R Z7593 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4111 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4723 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z913 u84 84),(R (R Z5764 u109 109) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z2186 u98 98),Z6526,(R Z2186 u98 98),(R Z2186 u98 98)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u71 Z318 71),(R Z5117 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1126,Z5942,Z1126,Z1126⟩,⟨(R u104 Z2488 104),Z6807,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3522⟩,⟨⟨(R u76 Z579 76),(R (R Z5295 u56 56) u120 120),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1461,(R Z6136 u95 95),Z1461,Z1461⟩,⟨Z2723,Z7244,Z2723,Z2723⟩,Z3778⟩,⟨⟨(R u7 Z714 7),(R Z5547 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6336,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7696 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R (R Z4302 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z976,(R (R Z5787 u56 56) u120 120),Z976,Z976⟩,⟨(R u43 Z2248 43),(R Z6576 u95 95),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3331⟩,⟨⟨(R u7 Z342 7),(R Z5156 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),(R Z5990 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2560,(R Z6923 u95 95),Z2560,Z2560⟩,Z3591⟩,⟨⟨(R u76 Z597 76),(R Z5339 u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u126 Z1542 126),Z6188,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2815 126),(R Z7413 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3833⟩,⟨⟨Z778,Z5580,Z778,Z778⟩,⟨Z1885,Z6380,Z1885,Z1885⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7793 u95 95),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,(R Z4439 u109 109)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z5031 u109 109),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1051,(R Z5839 u117 117),Z1051,Z1051⟩,⟨(R Z2318 u46 46),Z6638,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3385⟩,⟨⟨(R u65 Z415 65),(R Z5192 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1232 u120 120),Z6036,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2620,(R Z6997 u28 28),Z2620,Z2620⟩,Z3642⟩,⟨⟨(R Z649 u109 109),(R Z5381 u90 90),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1646,Z6226,Z1646,Z1646⟩,⟨(R u57 Z2935 57),(R Z7524 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3876⟩,⟨⟨(R u76 Z801 76),Z5636,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u104 Z1954 104),Z6422,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u126 (R u121 Z3157 121) 126),Z4582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4684 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z866,(R Z5739 u117 117),Z866,Z866⟩,⟨(R u121 Z2117 121),Z6492,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3229⟩,⟨⟨Z293,(R (R Z5078 u84 84) u90 90),Z293,Z293⟩,⟨(R Z1102 u30 30),Z5868,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2451 u103 103) u109 109),Z6705,(R (R Z2451 u103 103) u109 109),(R (R Z2451 u103 103) u109 109)⟩,Z3470⟩,⟨⟨Z484,(R Z5264 u117 117),Z484,Z484⟩,⟨(R (R u91 Z1389 91) u95 95),Z6110,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2666,Z7171,Z2666,Z2666⟩,Z3737⟩,⟨⟨Z695,(R (R (R Z5416 u56 56) u90 90) u120 120),Z695,Z695⟩,⟨(R Z1706 u98 98),Z6298,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u121 Z2956 121),(R Z7602 u95 95),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4178 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4730,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z921,Z5769,Z921,Z921⟩,⟨(R u43 Z2196 43),(R (R Z6536 u28 28) u95 95),(R u43 Z2196 43),(R u43 Z2196 43)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),Z5960,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2500 104),(R Z6829 u28 28),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3533⟩,⟨⟨(R u76 Z583 76),Z5301,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1471 u30 30),Z6160,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2738,(R (R Z7257 u95 95) u98 98),Z2738,Z2738⟩,Z3787⟩,⟨⟨(R u7 Z722 7),(R Z5560 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1853 100),Z6350,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z3018,(R (R Z7737 u28 28) u95 95),Z3018,Z3018⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4975 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z983,(R Z5821 u109 109),Z983,Z983⟩,⟨(R u76 Z2281 76),(R Z6592 u95 95),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3351⟩,⟨⟨(R u71 Z366 71),(R (R Z5174 u84 84) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,(R Z5998 u98 98),Z1182,Z1182⟩,⟨Z2579,Z6957,Z2579,Z2579⟩,Z3610⟩,⟨⟨Z606,(R Z5350 u90 90),Z606,Z606⟩,⟨Z1557,(R Z6196 u28 28),Z1557,Z1557⟩,⟨Z2825,Z7471,Z2825,Z2825⟩,Z3858⟩,⟨⟨(R u76 Z785 76),(R (R Z5584 u56 56) u120 120),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1895,Z6397,Z1895,Z1895⟩,⟨(R (R Z3093 u28 28) u64 64),Z7829,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4462⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5044 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5844 u56 56) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u126 Z2386 126),Z6648,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3415⟩,⟨⟨(R u65 Z424 65),(R (R Z5204 u90 90) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),Z6052,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2634,Z7024,Z2634,Z2634⟩,Z3651⟩,⟨⟨Z653,(R (R Z5395 u90 90) u109 109),Z653,Z653⟩,⟨(R Z1654 u95 95),Z6240,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R u57 Z2940 57),Z7551,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3880⟩,⟨⟨Z811,(R (R Z5644 u56 56) u120 120),Z811,Z811⟩,⟨(R Z1975 u98 98),Z6440,(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R u126 Z3197 126),(R Z4630 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4702,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z878,(R (R (R Z5747 u56 56) u117 117) u120 120),Z878,Z878⟩,⟨Z2138,(R Z6502 u98 98),Z2138,Z2138⟩,(R Z3233 u64 64)⟩,⟨⟨Z297,(R (R Z5086 u84 84) u90 90),Z297,Z297⟩,⟨Z1112,(R (R Z5872 u56 56) u120 120),Z1112,Z1112⟩,⟨Z2461,Z6712,Z2461,Z2461⟩,Z3498⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R Z5274 u56 56) u120 120),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R (R u91 Z1393 91) u95 95),Z6118,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2681,Z7199,Z2681,Z2681⟩,Z3754⟩,⟨⟨Z701,(R (R Z5518 u56 56) u120 120),Z701,Z701⟩,⟨(R Z1734 u36 36),Z6308,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2960 121),(R Z7648 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4242 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z943 u27 27),(R (R Z5776 u56 56) u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u43 Z2206 43),(R Z6548 u28 28),(R u43 Z2206 43),(R u43 Z2206 43)⟩,Z3318⟩,⟨⟨(R u71 Z330 71),(R Z5146 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),Z5970,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2512 57),(R Z6844 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3550⟩,⟨⟨(R u76 Z587 76),(R Z5308 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1496 u95 95),Z6168,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2745,Z7277,Z2745,Z2745⟩,Z3803⟩,⟨⟨(R u71 Z736 71),(R Z5565 u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6359,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u57 Z3029 57),(R Z7753 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4399⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4988 u56 56) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z994 u28 28),(R (R (R Z5829 u56 56) u109 109) u120 120),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u100 Z2285 100),(R Z6602 u98 98),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3357⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5181 u84 84),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1205 u56 56),Z6008,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2599,(R Z6972 u28 28),Z2599,Z2599⟩,Z3615⟩,⟨⟨Z620,(R (R Z5369 u90 90) u117 117),Z620,Z620⟩,⟨Z1577,(R Z6204 u98 98),Z1577,Z1577⟩,⟨(R Z2850 u56 56),(R Z7491 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3862⟩,⟨⟨(R u76 Z791 76),Z5606,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6406,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,Z3120,(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R (R Z5850 u56 56) u120 120),Z1076,Z1076⟩,⟨(R u126 Z2393 126),Z6664,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3428⟩,⟨⟨Z440,Z5222,Z440,Z440⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6060,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2645,Z7036,Z2645,Z2645⟩,Z3677⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5401 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1659,(R Z6254 u28 28),Z1659,Z1659⟩,⟨(R u57 Z2944 57),(R Z7568 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z3885⟩,⟨⟨(R u1 Z828 1),(R (R Z5650 u56 56) u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1995 7),Z6450,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3201 126),(R Z4644 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29168 ok29168)
