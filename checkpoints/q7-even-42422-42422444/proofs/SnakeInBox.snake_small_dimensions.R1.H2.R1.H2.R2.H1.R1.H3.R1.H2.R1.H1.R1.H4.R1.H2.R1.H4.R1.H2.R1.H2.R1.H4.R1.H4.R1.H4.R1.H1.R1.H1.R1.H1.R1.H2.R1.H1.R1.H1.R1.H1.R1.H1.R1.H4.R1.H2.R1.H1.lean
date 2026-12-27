import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s33378 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85771235835932) (lf 1071947978161979430) (lf 155653)) (node (lf 126455515504802) (lf 918839882200645672) (lf 126455515504802) (lf 126455515504802)) (node (lf 59928820162573) (lf 1008922871206723668) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040902862) (lf 7231817306008113594376) (lf 16040902862) (lf 16040902862))) (node (node (lf 1269899) (lf 125353654517850) (lf 8191291228506517274698) (lf 1269899)) (node (lf 4228243495) (lf 900814491930394668) (lf 4228243495) (lf 4228243495)) (node (lf 51132995625029) (lf 136354877866086) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056381) (lf 6051225687487578062860) (lf 2056381) (lf 2056381))) (node (node (lf 7748434236364146507923) (lf 900803495471939608) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107357) (lf 8412670162993851039802) (lf 12685107357) (lf 12685107357)) (node (lf 105785658228184424664121374) (lf 1130507970141470742) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3457321) (lf 7231871355800711905300) (lf 3457321) (lf 3457321))) (node (node (lf 86322065875085) (lf 7379562406379015110684) (lf 86322065875085) (lf 86322065875085)) (node (lf 112713432342661) (lf 8265060189303468556360) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257891) (lf 1130517867088445482) (lf 15638257891) (lf 15638257891)) (node (lf 3342687) (lf 127554489745446) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1597587) (lf 9329164328) (lf 1044936280431722544) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 1117004865827602472) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062962225558880396) (lf 1026937271729553492) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007219) (lf 828753600028393480) (lf 2007219) (lf 2007219))) (node (node (lf 6346382602072256233604) (lf 15301959780) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416605737) (lf 954857687458938924) (lf 35737416605737) (lf 35737416605737)) (node (lf 1827027) (lf 1103478674856214536) (lf 1827027) (lf 1827027)) (node (lf 17249018049) (lf 8560027917512914272268) (lf 17249018049) (lf 17249018049))) (node (node (lf 702645114753925252) (lf 83569997987864) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 105565935583390) (lf 1035930175990972474) (lf 105565935583390) (lf 105565935583390)) (node (lf 140752589668560) (lf 1130531060154433562) (lf 140752589668560) (lf 140752589668560)) (node (lf 3473717) (lf 84672461881366) (lf 3473717) (lf 3473717))) (node (node (lf 12819095707) (lf 9150485866255372320796) (lf 12819095707) (lf 12819095707)) (node (lf 15503843529) (lf 8412724213885960978504) (lf 15503843529) (lf 15503843529)) (node (lf 66527500755017) (lf 138001461477438) (lf 66527500755017) (lf 66527500755017)) (node (lf 3441003) (lf 13154058308) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074084997) (lf 1026922978950807610) (lf 909834889216999492) (lf 11074084997)) (node (lf 59926403964941) (lf 15033172008) (lf 59926403964941) (lf 59926403964941)) (node (lf 1827023) (lf 1117018059967332442) (lf 1827023) (lf 1827023)) (node (lf 8523817079) (lf 882806691161735176) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433759) (lf 7379400274593406222360) (lf 1433759) (lf 1433759)) (node (lf 2523156) (lf 9150611975841031946284) (lf 2523156) (lf 2523156)) (node (lf 12691900407449987481672) (lf 1130494775330652172) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3178761) (lf 1071957875780075532) (lf 3178761) (lf 3178761))) (node (node (lf 48929945329673) (lf 10201579544) (lf 48929945329673) (lf 48929945329673)) (node (lf 1153027620231151800) (lf 918839883140268096) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15504007331) (lf 16443490398) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 91269800181786) (lf 3440961) (lf 3440961))) (node (node (lf 12013854883) (lf 10469720092) (lf 12013854883) (lf 12013854883)) (node (lf 14027399365) (lf 13422805064) (lf 14027399365) (lf 14027399365)) (node (lf 136355080077512) (lf 1130534361507938372) (lf 136355080077512) (lf 136355080077512)) (node (lf 3473785) (lf 7674611236765148987428) (lf 3473785) (lf 3473785)))) (node (node (node (lf 79791760533807327459983364) (lf 954873077803057163) (lf 1044957171689521246) (lf 79791760533807327459983364)) (node (lf 103915460010125) (lf 837764095804915756) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229322158224) (lf 1035951068054077536) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1153058410315284712) (lf 909801897425715208) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14027202705) (lf 8486276976612030644248) (lf 14027202705) (lf 14027202705)) (node (lf 34638576050203) (lf 105565599039546) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321755) (lf 1103478675661520916) (lf 6510321755) (lf 6510321755)) (node (lf 3326231) (lf 12349243412) (lf 3326231) (lf 3326231))) (node (node (lf 85232590957989897477251082) (lf 8264916049926136627228) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161633475) (lf 1008911876761583680) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132901) (lf 1130534359360454692) (lf 130307766132901) (lf 130307766132901)) (node (lf 3424597) (lf 882806692369694746) (lf 3424597) (lf 3424597))) (node (node (lf 125905692565667) (lf 10470015004) (lf 125905692565667) (lf 125905692565667)) (node (lf 99739700883462732043010058) (lf 8486511192379956658252) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742821) (lf 6051162634893771505672) (lf 7315742821) (lf 7315742821)) (node (lf 3473791) (lf 828759099599880230) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 286739) (lf 85771235967004) (lf 7674638261661448142890) (lf 286739)) (node (lf 26940786663433) (lf 1026926274868150312) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939107644646129676) (lf 1117009263874228308) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407076245678) (lf 91268592222216) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 42334217707533) (lf 1138778) (lf 8560289163674697580624) (lf 42334217707533)) (node (lf 11879702695) (lf 8412634126500250615852) (lf 11879702695) (lf 11879702695)) (node (lf 48933972254741) (lf 136347898544234) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007277) (lf 90169349013516) (lf 2007277) (lf 2007277))) (node (node (lf 1946361877) (lf 8412634115505134338072) (lf 1946361877) (lf 1946361877)) (node (lf 864795044787617948) (lf 1008908577555562554) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123160269275294) (lf 16442933274) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244331) (lf 765693306419363860) (lf 3244331) (lf 3244331))) (node (node (lf 103364630364308) (lf 8265006121918684200988) (lf 103364630364308) (lf 103364630364308)) (node (lf 125908377247941) (lf 9150503904843137646664) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577798375) (lf 1130531061228175402) (lf 16577798375) (lf 16577798375)) (node (lf 3514795) (lf 12349472816) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 1008900883859898412) (lf 8560145030894435418160) (lf 872488965)) (node (lf 102816082665643) (lf 1026937269984591912) (lf 102816082665643) (lf 102816082665643)) (node (lf 6376005711) (lf 1117009263874359380) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 747672310840082440) (lf 2023603) (lf 2023603))) (node (node (lf 7527046286980775231620) (lf 1117019160754192486) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11215908654132681342992) (lf 94565114265644) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 2023575) (lf 1130514566271811592) (lf 2023575) (lf 2023575)) (node (lf 3195139) (lf 828755799320117260) (lf 3195139) (lf 3195139))) (node (node (lf 954848892909928580) (lf 1008889886529028120) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581121) (lf 1116994970223198266) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 16845717546) (lf 7181475939) (lf 7181475939)) (node (lf 3408183) (lf 12349259798) (lf 3408183) (lf 3408183))) (node (node (lf 14966841503) (lf 8412634117704157593628) (lf 14966841503) (lf 14966841503)) (node (lf 126457663258818) (lf 1008916276150272072) (lf 126457663258818) (lf 126457663258818)) (node (lf 66527500738601) (lf 16443179096) (lf 66527500738601) (lf 66527500738601)) (node (lf 3285391) (lf 13556711498) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 12482723851) (lf 1044942878038360132) (lf 13221601413)) (node (lf 11068532857727317475340) (lf 15301640232) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750395977) (lf 136347495776346) (lf 53331750395977) (lf 53331750395977)) (node (lf 1040503) (lf 999900281473581064) (lf 1040503) (lf 1040503))) (node (node (lf 1187857) (lf 85772107743256) (lf 1187857) (lf 1187857)) (node (lf 7986470951) (lf 1116987273641803820) (lf 7986470951) (lf 7986470951)) (node (lf 52233044189259) (lf 1130514566540247052) (lf 52233044189259) (lf 52233044189259)) (node (lf 3178765) (lf 8781587004781436207116) (lf 3178765) (lf 3178765))) (node (node (lf 101715094462601) (lf 918820090991149084) (lf 101715094462601) (lf 101715094462601)) (node (lf 1597507) (lf 954868680159297600) (lf 1597507) (lf 1597507)) (node (lf 59930430971941) (lf 1130494776941264932) (lf 59930430971941) (lf 59930430971941)) (node (lf 3195211) (lf 107762474844186) (lf 3195211) (lf 3195211))) (node (node (lf 8338730055520019054755) (lf 8486511165991677591580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399305) (lf 8412670172889455689804) (lf 14027399305) (lf 14027399305)) (node (lf 59930565173291) (lf 1130534361910591562) (lf 59930565173291) (lf 59930565173291)) (node (lf 3219847) (lf 7231916400593078714404) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110511187435657) (lf 112159515033676) (lf 8781560010671462629438) (lf 110511187435657)) (node (lf 8707655931444491223180) (lf 8412580083304722071596) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5704933443) (lf 136354475212896) (lf 5704933443) (lf 5704933443)) (node (lf 2056315) (lf 8560226073697495678984) (lf 2056315) (lf 2056315))) (node (node (lf 1812111379) (lf 7379535382582227583000) (lf 1812111379) (lf 1812111379)) (node (lf 1414197357163397146) (lf 900822186095870010) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 6510321749) (lf 1130514567077117972) (lf 6510321749) (lf 6510321749)) (node (lf 3277083) (lf 9932832788) (lf 3277083) (lf 3277083))) (node (node (lf 6862900449933387776138) (lf 9150359765465805717532) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55530505183301) (lf 1026926275271098432) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041039229092) (lf 138001058676774) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211609) (lf 8191210137324945391642) (lf 3211609) (lf 3211609))) (node (node (lf 1026915284114751620) (lf 94564040146984) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113813212455107) (lf 1008918475173527628) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315693613) (lf 8559919828922833928200) (lf 7315693613) (lf 7315693613)) (node (lf 774702708119928856) (lf 855785095410728998) (lf 774702708119928856) (lf 774702708119928856))))) (node (node (node (node (lf 1138821) (lf 85770362912779) (lf 1044936280029069354) (lf 1138821)) (node (lf 57727649128485) (lf 105561572507688) (lf 57727649128485) (lf 57727649128485)) (node (lf 112713566560397) (lf 1008922871877861460) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007715) (lf 127552476479496) (lf 1007715) (lf 1007715))) (node (node (lf 86321394720901) (lf 8456454155) (lf 86321394720901) (lf 86321394720901)) (node (lf 12819226795) (lf 918828890439909420) (lf 12819226795) (lf 12819226795)) (node (lf 12544182333624451366932) (lf 1130485978969063432) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 69826975227999) (lf 104463000387596) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 83418980732527781374738436) (lf 8412670144302153367576) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8523358271) (lf 102263037837370) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738600517712) (lf 1130496975293464602) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457325) (lf 101165002588180) (lf 3457325) (lf 3457325))) (node (node (lf 1302559) (lf 9150449837458353291292) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167502018) (lf 954873079279550536) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577847527) (lf 1130514568956166192) (lf 16577847527) (lf 16577847527)) (node (lf 3457381) (lf 13960151120) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1409392645) (lf 11543085063) (lf 1044931877553242160) (lf 1409392645)) (node (lf 837765199746654346) (lf 123151745499176) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449862223) (lf 1117009264277127252) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 828759097586614280) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723245044590002182) (lf 136348770959466) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105564995961004) (lf 8412724198492798189612) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332287332377) (lf 1130525561388253192) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293443) (lf 792710506137124876) (lf 3293443) (lf 3293443))) (node (node (lf 10256524826167014998022) (lf 1026904285038542872) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115691421873) (lf 1116994970625966138) (lf 106115691421873) (lf 106115691421873)) (node (lf 6913024067) (lf 16845881406) (lf 6913024067) (lf 6913024067)) (node (lf 3359035) (lf 828752501456273430) (lf 3359035) (lf 3359035))) (node (node (lf 2885984291) (lf 954848888949997596) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 1026930674659786824) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608659657) (lf 1130514569895690302) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391859) (lf 6494001601647080685604) (lf 3391859) (lf 3391859)))) (node (node (node (lf 7231862348606289805445) (lf 954868679756480523) (lf 1044946176573243466) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 868392) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573325) (lf 136347898544218) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023655) (lf 855758701897170952) (lf 2023655) (lf 2023655))) (node (node (lf 3288473609) (lf 1026904284635398168) (lf 3288473609) (lf 3288473609)) (node (lf 136902151184537) (lf 1116987274044571692) (lf 136902151184537) (lf 136902151184537)) (node (lf 51133398212635) (lf 1103509461450686476) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211535) (lf 7010438369321756573716) (lf 3211535) (lf 3211535))) (node (node (lf 828746454143238280) (lf 1026906483658653724) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 6644392003) (lf 116561118134336) (lf 6644392003) (lf 6644392003)) (node (lf 13134550210374361710628) (lf 134702523777060) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3490125) (lf 130852219371546) (lf 3490125) (lf 3490125))) (node (node (lf 6778298403) (lf 125354795368476) (lf 6778298403) (lf 6778298403)) (node (lf 128106595131529) (lf 954875279644983372) (lf 128106595131529) (lf 128106595131529)) (node (lf 61030076604459) (lf 1130534362313244752) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441021) (lf 8781442902787499622436) (lf 3441021) (lf 3441021)))) (node (node (node (lf 109961364447364) (lf 112159515197516) (lf 8781695118660283990078) (lf 109961364447364)) (node (lf 1433647) (lf 864785694911365164) (lf 1433647) (lf 1433647)) (node (lf 12470404363979179180050) (lf 1035953267077333092) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 1007675) (lf 5682263784414951669772) (lf 1007675) (lf 1007675))) (node (node (lf 10403094675) (lf 837753100688637976) (lf 10403094675) (lf 10403094675)) (node (lf 102816351084699) (lf 9150485882748046737466) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241820701) (lf 1130531059751780372) (lf 6241820701) (lf 6241820701)) (node (lf 3490077) (lf 6493992585651732906004) (lf 3490077) (lf 3490077))) (node (node (lf 837756402512576650) (lf 7822257242551085383708) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 55531042021381) (lf 1035933475868033088) (lf 55531042021381) (lf 55531042021381)) (node (lf 1892455) (lf 134701315194918) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 91270471270436) (lf 3391835) (lf 3391835))) (node (node (lf 1368103) (lf 1116987273641295912) (lf 1368103) (lf 1368103)) (node (lf 113263322349706) (lf 126457528238156) (lf 113263322349706) (lf 113263322349706)) (node (lf 15906480301) (lf 6493920521460625080328) (lf 15906480301) (lf 15906480301)) (node (lf 83572212580376) (lf 1044936279760633894) (lf 83572212580376) (lf 83572212580376))))) (node (node (node (node (lf 1204363) (lf 116557561364520) (lf 882806693846089776) (lf 1204363)) (node (lf 10920940888539839889416) (lf 954875276826345512) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 130305886822541) (lf 8486529211176512684116) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023669) (lf 738665111585325064) (lf 2023669) (lf 2023669))) (node (node (lf 95118293049477) (lf 1117015860944044039) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040583343) (lf 8486457131592242069548) (lf 16040583343) (lf 16040583343)) (node (lf 134154714497220) (lf 1130493675550572552) (lf 134154714497220) (lf 134154714497220)) (node (lf 14093884496544902529086) (lf 9395961868) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 86321931657349) (lf 954846692342661144) (lf 86321931657349) (lf 86321931657349)) (node (lf 106115691405487) (lf 1008908579568877626) (lf 106115691405487) (lf 106115691405487)) (node (lf 141302345490641) (lf 1130511268944838682) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309873) (lf 7674728321559367811092) (lf 3309873) (lf 3309873))) (node (node (lf 4228112407) (lf 900805693421453340) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172895966150788) (lf 109958277054536) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 1103509463866605616) (lf 1908841) (lf 1908841)) (node (lf 3408231) (lf 111063425695806) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4630683653) (lf 94566456066059) (lf 936853188446388286) (lf 4630683653)) (node (lf 26941055131685) (lf 8456454184) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 1117015860944044122) (lf 16040730831) (lf 16040730831)) (node (lf 2040053) (lf 792708307113869320) (lf 2040053) (lf 2040053))) (node (node (lf 1695889) (lf 1032203) (lf 1695889) (lf 1695889)) (node (lf 12550824099) (lf 9150593961442522431532) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769417) (lf 1130488178260787212) (lf 66526963769417) (lf 66526963769417)) (node (lf 3449251) (lf 909828289194442764) (lf 3449251) (lf 3449251))) (node (node (lf 1253401) (lf 10201415704) (lf 1253401) (lf 1253401)) (node (lf 106115557171377) (lf 900825485704495168) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023779) (lf 16443375696) (lf 15504023779) (lf 15504023779)) (node (lf 3522875) (lf 882787996242837526) (lf 3522875) (lf 3522875))) (node (node (lf 11476967587) (lf 9150539909450900865052) (lf 11476967587) (lf 11476967587)) (node (lf 57730333810761) (lf 13422641224) (lf 57730333810761) (lf 57730333810761)) (node (lf 136355080093924) (lf 1130531062570352702) (lf 136355080093924) (lf 136355080093924)) (node (lf 3375481) (lf 8560036937906308562980) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1122313) (lf 12886040640) (lf 1044949475108126800) (lf 1122313)) (node (lf 97318390243469) (lf 1032232) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085556881) (lf 9150612004428334268512) (lf 123709085556881) (lf 123709085556881)) (node (lf 206716307161176) (lf 882780299661443080) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 11879456909) (lf 7822194189957278826520) (lf 11879456909) (lf 11879456909)) (node (lf 16644513944) (lf 864793389076840506) (lf 16644513944) (lf 16644513944)) (node (lf 104576584825608357357961290) (lf 1103472078591655956) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3277077) (lf 90169885884436) (lf 3277077) (lf 3277077))) (node (node (lf 50031738724379) (lf 85770363011100) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235326147) (lf 12885639232) (lf 15235326147) (lf 15235326147)) (node (lf 128108474425509) (lf 134701180977188) (lf 128108474425509) (lf 128108474425509)) (node (lf 3277139) (lf 6494019610548032061466) (lf 3277139) (lf 3277139))) (node (node (lf 6778331173) (lf 9150620974244193681436) (lf 6778331173) (lf 6778331173)) (node (lf 50032947060803) (lf 13690945612) (lf 50032947060803) (lf 50032947060803)) (node (lf 109412288176133265261412394) (lf 1130534363252768862) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359103) (lf 999900283352629284) (lf 3359103) (lf 3359103)))) (node (node (node (lf 221195) (lf 14227767307) (lf 8191291225207982391364) (lf 221195)) (node (lf 7449485359) (lf 8265042159511796252716) (lf 7449485359) (lf 7449485359)) (node (lf 1728707) (lf 136354743648356) (lf 1728707) (lf 1728707)) (node (lf 893021) (lf 7674512144379207122956) (lf 893021) (lf 893021))) (node (node (lf 12013723795) (lf 105563317338136) (lf 12013723795) (lf 12013723795)) (node (lf 9224218816401005428890) (lf 112162668904506) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701855) (lf 1130493676490096662) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211559) (lf 738671708655091732) (lf 3211559) (lf 3211559))) (node (node (lf 1279072873654468628) (lf 837755299711893532) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 125907840311491) (lf 12885934144) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798886) (lf 1130534359494672422) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539291) (lf 11006574628) (lf 3539291) (lf 3539291))) (node (node (lf 11678310562) (lf 102261695397928) (lf 11678310562) (lf 11678310562)) (node (lf 59928820162635) (lf 112158642618444) (lf 59928820162635) (lf 59928820162635)) (node (lf 69826438324303) (lf 82472499068936) (lf 69826438324303) (lf 69826438324303)) (node (lf 83571339624459) (lf 936839987864404006) (lf 83571339624459) (lf 83571339624459)))))) (node (node (node (node (node (lf 286725) (lf 1008892087766876188) (lf 8781695105466144456742) (lf 286725)) (node (lf 26940786663461) (lf 954868679756480552) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551661581) (lf 1026937269984641108) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040902830) (lf 7674539163777948139528) (lf 16040902830) (lf 16040902830))) (node (node (lf 1400971) (lf 7114276875) (lf 8560226109981379395658) (lf 1400971)) (node (lf 7449468967) (lf 7822338316140471222316) (lf 7449468967) (lf 7449468967)) (node (lf 46734814781461) (lf 15436071014) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105589) (lf 6272586616372495335436) (lf 2105589) (lf 2105589))) (node (node (lf 1220629) (lf 109961363914776) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 954865382698156090) (lf 12953559213) (lf 12953559213)) (node (lf 12913288357382577569822) (lf 1130514567211335702) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3522857) (lf 7674593213570546450452) (lf 3522857) (lf 3522857))) (node (node (lf 103914386186389) (lf 7527136358968959959068) (lf 103914386186389) (lf 103914386186389)) (node (lf 125908377215173) (lf 8412634141893413404744) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608643239) (lf 138000118513706) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408225) (lf 130853024677926) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597603) (lf 837764092583575563) (lf 1071957878195994672) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 112158642372648) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062963875027648652) (lf 126458065109076) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056439) (lf 7010510420318724866056) (lf 2056439) (lf 2056439))) (node (node (lf 7526974222789667537028) (lf 1117018061242564708) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737416605713) (lf 1008900880974168108) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728663) (lf 1130500272620437512) (lf 1728663) (lf 1728663)) (node (lf 17248821441) (lf 8781388846397831544844) (lf 17248821441) (lf 17248821441))) (node (node (lf 7822122132367603810436) (lf 10201284632) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 864796144299262110) (lf 126456320278586) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 17181712592) (lf 1130534358689366042) (lf 17181712592) (lf 17181712592)) (node (lf 3506485) (lf 828747003898052630) (lf 3506485) (lf 3506485))) (node (node (lf 14966579355) (lf 7822338307344378200092) (lf 14966579355) (lf 14966579355)) (node (lf 1892553) (lf 1008916274808094792) (lf 1892553) (lf 1892553)) (node (lf 66527500754985) (lf 134703329247300) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457387) (lf 122058944790596) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221568645) (lf 1035930178205564986) (lf 936856486981271620) (lf 13221568645)) (node (lf 26941055082509) (lf 1117015860944044072) (lf 26941055082509) (lf 26941055082509)) (node (lf 1958095) (lf 15435874394) (lf 1958095) (lf 1958095)) (node (lf 8121147495) (lf 909828288926007304) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695903) (lf 7822122132363240767512) (lf 1695903) (lf 1695903)) (node (lf 20669825044) (lf 1026915281496997932) (lf 20669825044) (lf 20669825044)) (node (lf 12691792317210304249880) (lf 1130496974353940492) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3211529) (lf 7674728317161321299980) (lf 3211529) (lf 3211529))) (node (node (lf 1261056275853246472) (lf 774704900767809564) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1153027620231151792) (lf 8412634137495366893632) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1035953273856082082) (lf 16846143582) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3506497) (lf 93468823470106) (lf 3506497) (lf 3506497))) (node (node (lf 15235080355) (lf 1116978477548650524) (lf 15235080355) (lf 15235080355)) (node (lf 15638012101) (lf 1117002667207360584) (lf 15638012101) (lf 15638012101)) (node (lf 61030211084387) (lf 1130517869235929162) (lf 61030211084387) (lf 61030211084387)) (node (lf 3506553) (lf 765702102512386084) (lf 3506553) (lf 3506553)))) (node (node (node (lf 79791760605864921497911300) (lf 13422911560) (lf 1071984267011932264) (lf 79791760605864921497911300)) (node (lf 130303739076749) (lf 102266124582956) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229187940496) (lf 15033253984) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1153058410315284664) (lf 8560199052099731406856) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 936845489248239752) (lf 774702705905336344) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1414197357364863018) (lf 9150449853951027707962) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 6241869909) (lf 1130507970007253012) (lf 6241869909) (lf 6241869909)) (node (lf 3408153) (lf 104463537258516) (lf 3408153) (lf 3408153))) (node (node (lf 85232590957989897410068490) (lf 8412490002516081475612) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235375299) (lf 123158187999296) (lf 15235375299) (lf 15235375299)) (node (lf 128108474179749) (lf 1130496976098770982) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473749) (lf 936849887898239002) (lf 3473749) (lf 3473749))) (node (node (lf 125905692565637) (lf 1116978477951549468) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291179273090748661770) (lf 1008918473831350348) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742797) (lf 6124949611188743929864) (lf 7315742797) (lf 7315742797)) (node (lf 3506559) (lf 7010555472807673069606) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 548883) (lf 10469212171) (lf 792726998811541546) (lf 548883)) (node (lf 57727649128487) (lf 1035933474257109032) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827939109294114897932) (lf 116556688998484) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1007735) (lf 96766150443016) (lf 1007735) (lf 1007735))) (node (node (lf 42334217805837) (lf 136347495645191) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243183) (lf 918828889097732140) (lf 12819243183) (lf 12819243183)) (node (lf 51132995510293) (lf 16644030584) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007229) (lf 91268860657676) (lf 2007229) (lf 2007229))) (node (node (lf 5704458261) (lf 8486421091800106762264) (lf 5704458261) (lf 5704458261)) (node (lf 1564735) (lf 102261695660090) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 16845586458) (lf 1843297) (lf 1843297)) (node (lf 3260715) (lf 7231916391796985692180) (lf 3260715) (lf 3260715))) (node (node (lf 103364630364300) (lf 8412580074508629049372) (lf 103364630364300) (lf 103364630364300)) (node (lf 117111747289221) (lf 954873078205808712) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257831) (lf 1130534359763107882) (lf 15638257831) (lf 15638257831)) (node (lf 3375461) (lf 11811881008) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1409359877) (lf 94565113888775) (lf 7674728336952530599984) (lf 1409359877)) (node (lf 102815948431523) (lf 116555346772008) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449747535) (lf 116556689129556) (lf 7449747535) (lf 7449747535)) (node (lf 2056419) (lf 8560036922513145774088) (lf 2056419) (lf 2056419))) (node (node (lf 385041) (lf 126453166358630) (lf 385041) (lf 385041)) (node (lf 11215908654132681310224) (lf 11543461932) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 135254830104726) (lf 1130517864806744072) (lf 135254830104726) (lf 135254830104726)) (node (lf 3227907) (lf 7453250294686092181516) (lf 3227907) (lf 3227907))) (node (node (lf 954848893111279748) (lf 123155503644696) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 175926223028272) (lf 102263037968442) (lf 175926223028272) (lf 175926223028272)) (node (lf 6778806339) (lf 16845766704) (lf 6778806339) (lf 6778806339)) (node (lf 3424567) (lf 10067050518) (lf 3424567) (lf 3424567))) (node (node (lf 999903581552459926) (lf 112160655638556) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1646665) (lf 8486529204579442917448) (lf 1646665) (lf 1646665)) (node (lf 57731139051561) (lf 138003608961118) (lf 57731139051561) (lf 57731139051561)) (node (lf 3342703) (lf 15570108504) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11074183301) (lf 12483387450) (lf 1071964475802632260) (lf 11074183301)) (node (lf 11068532859376786243596) (lf 1117018059967332392) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12396576851988690042896) (lf 8456585306) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974951) (lf 1044936277747367944) (lf 974951) (lf 974951))) (node (node (lf 1140957193) (lf 9150287705672744402968) (lf 1140957193) (lf 1140957193)) (node (lf 170432221659174) (lf 94566456573996) (lf 170432221659174) (lf 170432221659174)) (node (lf 52233044189211) (lf 1130517865075179532) (lf 52233044189211) (lf 52233044189211)) (node (lf 3195149) (lf 5682272796012252938260) (lf 3195149) (lf 3195149))) (node (node (lf 101715094446217) (lf 954848888546983964) (lf 101715094446217) (lf 101715094446217)) (node (lf 5033730115) (lf 8265096213702441074752) (lf 5033730115) (lf 5033730115)) (node (lf 57731139018789) (lf 1130496975964553252) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260747) (lf 111061009776666) (lf 3260747) (lf 3260747))) (node (node (lf 1351717) (lf 123155772080156) (lf 1351717) (lf 1351717)) (node (lf 15638012041) (lf 954875278302806092) (lf 15638012041) (lf 15638012041)) (node (lf 59930564976683) (lf 134704133767248) (lf 59930564976683) (lf 59930564976683)) (node (lf 3375485) (lf 7674638258362913259556) (lf 3375485) (lf 3375485)))) (node (node (node (lf 83572548509828) (lf 13690830859) (lf 936853182003937342) (lf 83572548509828)) (node (lf 8707709976289488486540) (lf 864785693569187884) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5704933395) (lf 15033417824) (lf 5704933395) (lf 5704933395)) (node (lf 1040507) (lf 1044909887320686600) (lf 1040507) (lf 1040507))) (node (node (lf 5570207763) (lf 7527109335172172431384) (lf 5570207763) (lf 5570207763)) (node (lf 105015911276715) (lf 8265042167208377647162) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321741) (lf 1130517865612050452) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 127553281785876) (lf 3375389) (lf 3375389))) (node (node (lf 711654513434574986) (lf 7084387479601361141788) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042054213) (lf 125357211287616) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003056068993060733092) (lf 1130507971215212582) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227993) (lf 7674728324857902694426) (lf 3227993) (lf 3227993))) (node (node (lf 125355399856260) (lf 1008900880973791272) (lf 125355399856260) (lf 125355399856260)) (node (lf 927853687049044106) (lf 1026932872340865100) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315497005) (lf 81372987424776) (lf 7315497005) (lf 7315497005)) (node (lf 837753102903230488) (lf 909828290939273254) (lf 837753102903230488) (lf 837753102903230488))))) (node (node (node (node (lf 1204357) (lf 85771236130844) (lf 1071957877793341482) (lf 1204357)) (node (lf 57727112224777) (lf 954873077803057192) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323589) (lf 123159530176596) (lf 130306155323589) (lf 130306155323589)) (node (lf 1007699) (lf 6125057697579801018376) (lf 1007699) (lf 1007699))) (node (node (lf 95118293082253) (lf 9329164378) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452267) (lf 954857685043019820) (lf 16040452267) (lf 16040452267)) (node (lf 12544200348022960848916) (lf 1130488177992351752) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 69826975227967) (lf 107761535320076) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 86321931657363) (lf 8486457120597125791768) (lf 86321931657363) (lf 86321931657363)) (node (lf 69823350956079) (lf 8412724206189379584058) (lf 69823350956079) (lf 69823350956079)) (node (lf 1585320401457348696) (lf 1130500273828397082) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522861) (lf 1044936278552674324) (lf 3522861) (lf 3522861))) (node (node (lf 2080595991) (lf 864776898818342940) (lf 2080595991) (lf 2080595991)) (node (lf 7822338331541218279556) (lf 116561655005256) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911015) (lf 1130517867491098672) (lf 16040911015) (lf 16040911015)) (node (lf 3506533) (lf 1507416) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2483134469) (lf 11543085067) (lf 1071953475720118320) (lf 2483134469)) (node (lf 837764100167843978) (lf 7114276904) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14027448523) (lf 1026943867054456922) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 7010555456314998652936) (lf 1859763) (lf 1859763))) (node (node (lf 1187979) (lf 9329164394) (lf 1187979) (lf 1187979)) (node (lf 97318457409680) (lf 8486511174787770613804) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526426865737) (lf 1103509461182251016) (lf 66526426865737) (lf 66526426865737)) (node (lf 3318163) (lf 8560081960708442816524) (lf 3318163) (lf 3318163))) (node (node (lf 10268893331) (lf 125354526933016) (lf 10268893331) (lf 10268893331)) (node (lf 106115691389105) (lf 7822320312737077985344) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913024035) (lf 16443277380) (lf 6913024035) (lf 6913024035)) (node (lf 3391803) (lf 6494019608349008805910) (lf 3391803) (lf 3391803))) (node (node (lf 2886000675) (lf 8265096193911231774748) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745221) (lf 126457259802696) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835915977) (lf 1130517868430622782) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424627) (lf 828753601907441700) (lf 3424627) (lf 3424627)))) (node (node (node (lf 73735) (lf 105559156588555) (lf 1071967774337515594) (lf 73735)) (node (lf 130303739125925) (lf 136347495776296) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085573321) (lf 8486529217773582450784) (lf 123709085573321) (lf 123709085573321)) (node (lf 2039929) (lf 8560145008904202862600) (lf 2039929) (lf 2039929))) (node (node (lf 5435957257) (lf 10200875032) (lf 5435957257) (lf 5435957257)) (node (lf 12886417560) (lf 7379562422871689527354) (lf 12886417560) (lf 12886417560)) (node (lf 52232909905947) (lf 1130534357749841932) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244303) (lf 675621313871790100) (lf 3244303) (lf 3244303))) (node (node (lf 101165338640520) (lf 85769020833820) (lf 101165338640520) (lf 101165338640520)) (node (lf 1614019) (lf 954868682575216704) (lf 1614019) (lf 1614019)) (node (lf 13134568224772871192612) (lf 1130507971080994852) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3539277) (lf 6272631660065350516762) (lf 3539277) (lf 3539277))) (node (node (lf 3020234789) (lf 9150611967044938924060) (lf 3020234789) (lf 3020234789)) (node (lf 128107132035209) (lf 1008918473160212556) (lf 128107132035209) (lf 128107132035209)) (node (lf 58830516477995) (lf 138003608223832) (lf 58830516477995) (lf 58830516477995)) (node (lf 3473789) (lf 855785095276511268) (lf 3473789) (lf 3473789)))) (node (node (node (lf 109961364504713) (lf 1008922874092453972) (lf 7674755369545411149892) (lf 109961364504713)) (node (lf 3288719403) (lf 7527172396562072010796) (lf 3288719403) (lf 3288719403)) (node (lf 1745107) (lf 15301689444) (lf 1745107) (lf 1745107)) (node (lf 2056379) (lf 81373255860236) (lf 2056379) (lf 2056379))) (node (node (lf 12013707411) (lf 102264782405656) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029098) (lf 900822188511789114) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241755165) (lf 1130534358286712852) (lf 6241755165) (lf 6241755165)) (node (lf 3522845) (lf 7010501419716539875348) (lf 3522845) (lf 3522845))) (node (node (lf 1286173) (lf 837755298638151708) (lf 1286173) (lf 1286173)) (node (lf 117111478853827) (lf 12885770304) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029942616163) (lf 137999850078246) (lf 61029942616163) (lf 61029942616163)) (node (lf 3440987) (lf 96768029491236) (lf 3440987) (lf 3440987))) (node (node (lf 2751782947) (lf 94566456066088) (lf 2751782947) (lf 2751782947)) (node (lf 1679437) (lf 1035940072937799756) (lf 1679437) (lf 1679437)) (node (lf 130307430383788) (lf 7010429355525432049672) (lf 130307430383788) (lf 130307430383788)) (node (lf 1026904287253135384) (lf 8560145025396877279270) (lf 1026904287253135384) (lf 1026904287253135384))))) (node (node (node (node (lf 1335435) (lf 327691) (lf 936849889374634032) (lf 1335435)) (node (lf 10920940892388331913224) (lf 112156226453544) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1062963875027697860) (lf 1026937270387376212) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056437) (lf 8560027915313891016712) (lf 2056437) (lf 2056437))) (node (node (lf 112710479093893) (lf 1117015860944044043) (lf 112710479093893) (lf 112710479093893)) (node (lf 8781505959783715651750) (lf 954857686116761644) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134154714497172) (lf 1103473177297993736) (lf 134154714497172) (lf 134154714497172)) (node (lf 14093884496544902398014) (lf 828752500785184780) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 117108525703317) (lf 1008889885857890328) (lf 117108525703317) (lf 117108525703317)) (node (lf 106115691405471) (lf 125356808634426) (lf 106115691405471) (lf 106115691405471)) (node (lf 140752589668560) (lf 1130514567479771162) (lf 140752589668560) (lf 140752589668560)) (node (lf 3375413) (lf 882786896731209748) (lf 3375413) (lf 3375413))) (node (node (lf 6375596055) (lf 8265042150715703230492) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172896167501956) (lf 13422510152) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500755045) (lf 1130531061630828592) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457383) (lf 114361960628286) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630814725) (lf 864793387331960843) (lf 104465953390654) (lf 4630814725)) (node (lf 26941055131661) (lf 1026943867054456872) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695947) (lf 123153758814298) (lf 1695947) (lf 1695947)) (node (lf 2007269) (lf 8560081958509419560968) (lf 2007269) (lf 2007269))) (node (node (lf 1302667) (lf 1138814) (lf 1302667) (lf 1302667)) (node (lf 12550824083) (lf 1008900882987483180) (lf 12550824083) (lf 12550824083)) (node (lf 53332287234073) (lf 16442818572) (lf 53332287234073) (lf 53332287234073)) (node (lf 3514795) (lf 936849886958714892) (lf 3514795) (lf 3514795))) (node (node (lf 13745439023113) (lf 1116976278525526040) (lf 13745439023113) (lf 13745439023113)) (node (lf 141300197695665) (lf 109964048269376) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789635) (lf 16846028880) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 936831191771381782) (lf 3350935) (lf 3350935))) (node (node (lf 12013838499) (lf 954848891365916700) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852041) (lf 1117002666804592712) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108541542600) (lf 1130534361105285182) (lf 128108541542600) (lf 128108541542600)) (node (lf 3408249) (lf 8781397866791225835556) (lf 3408249) (lf 3408249)))) (node (node (node (lf 40134926016521) (lf 1116998270033264704) (lf 1071971072872398928) (lf 40134926016521)) (node (lf 130304007577765) (lf 7084387488397454164012) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085524113) (lf 1035951066711900256) (lf 123709085524113) (lf 123709085524113)) (node (lf 206716307046488) (lf 8191237149027105013768) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14026940557) (lf 774702704831594520) (lf 14026940557) (lf 14026940557)) (node (lf 136352328261784) (lf 8412580091001303466042) (lf 136352328261784) (lf 136352328261784)) (node (lf 104576584825608357357961242) (lf 1130494775867523092) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211543) (lf 91269397528596) (lf 3211543) (lf 3211543))) (node (node (lf 50031738740763) (lf 7084324429206577840156) (lf 50031738740763) (lf 50031738740763)) (node (lf 1663171) (lf 1116998268757950528) (lf 1663171) (lf 1663171)) (node (lf 130307497681061) (lf 1130525563267301412) (lf 130307497681061) (lf 130307497681061)) (node (lf 3342675) (lf 828755800259641370) (lf 3342675) (lf 3342675))) (node (node (lf 3020201989) (lf 10469851164) (lf 3020201989) (lf 3020201989)) (node (lf 58829979623499) (lf 1117004865827717196) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288167125515646877738) (lf 1103512766159634536) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3383707) (lf 1044936279626416164) (lf 3383707) (lf 3383707)))) (node (node (node (lf 352267) (lf 116556688949259) (lf 8560226106682844512324) (lf 352267)) (node (lf 3154468903) (lf 900814490588217388) (lf 3154468903) (lf 3154468903)) (node (lf 1728659) (lf 15301853284) (lf 1728659) (lf 1728659)) (node (lf 208915397443676) (lf 6051207673089068548108) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 14161207443) (lf 7527172385566955733016) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 918836587021303866) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451407) (lf 1130494776001740822) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227943) (lf 8781388850795878055956) (lf 3227943) (lf 3227943))) (node (node (lf 1279072873654468620) (lf 102265050841116) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 125908377182403) (lf 1116998269160849472) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400238713586335782) (lf 1130500274902138922) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3211615) (lf 96768163708966) (lf 3211615) (lf 3211615))) (node (node (lf 126455515504802) (lf 12482723880) (lf 126455515504802) (lf 126455515504802)) (node (lf 44535388921869) (lf 136353133035596) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438324271) (lf 675614716802023432) (lf 69826438324271) (lf 69826438324271)) (node (lf 85771235426332) (lf 8560226090190170095654) (lf 85771235426332) (lf 85771235426332)))))) (node (node (node (node (node (lf 548869) (lf 1026906486276390940) (lf 828759099868315690) (lf 548869)) (node (lf 22542605918217) (lf 105559156588584) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947140) (lf 116555346821204) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040706222) (lf 8559982879317617229832) (lf 16040706222) (lf 16040706222))) (node (node (lf 1663115) (lf 9329000538) (lf 8781650089261079969866) (lf 1663115)) (node (lf 7449600047) (lf 918828888023990316) (lf 7449600047) (lf 7449600047)) (node (lf 51133264076869) (lf 16643981418) (lf 51133264076869) (lf 51133264076869)) (node (lf 2105581) (lf 6493947545257412608012) (lf 2105581) (lf 2105581))) (node (node (lf 1946329107) (lf 900803496814116888) (lf 1946329107) (lf 1946329107)) (node (lf 12953559197) (lf 116560715481146) (lf 12953559197) (lf 12953559197)) (node (lf 15101321423) (lf 1130525562327777302) (lf 15101321423) (lf 15101321423)) (node (lf 3162411) (lf 747678907909849108) (lf 3162411) (lf 3162411))) (node (node (lf 103914386137229) (lf 7822284264148849655836) (lf 103914386137229) (lf 103914386137229)) (node (lf 117111478853765) (lf 918844282260521032) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040927463) (lf 1130525563669954602) (lf 16040927463) (lf 16040927463)) (node (lf 3440993) (lf 104465013653546) (lf 3440993) (lf 3440993)))) (node (node (node (lf 873787397950750852) (lf 864785690750451723) (lf 7453340386469849055280) (lf 873787397950750852)) (node (lf 90068884532267570048622602) (lf 116554273030184) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695823) (lf 1035944470984310868) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 7231871349203642138632) (lf 2023651) (lf 2023651))) (node (node (lf 7527046280383705464964) (lf 15435874315) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91880723694654925561987088) (lf 1026915279752085548) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 2023647) (lf 138001058430984) (lf 2023647) (lf 2023647)) (node (lf 141303889002688) (lf 6494001588452941152268) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 954848893111279762) (lf 83571340165144) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 105565935485086) (lf 1035930177333149754) (lf 105565935485086) (lf 105565935485086)) (node (lf 1859683) (lf 16845668388) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 7010456384819777716246) (lf 3522869) (lf 3522869))) (node (node (lf 12819095703) (lf 918820091930968092) (lf 12819095703) (lf 12819095703)) (node (lf 1892547) (lf 123158724870216) (lf 1892547) (lf 1892547)) (node (lf 57731273269289) (lf 138002266783818) (lf 57731273269289) (lf 57731273269289)) (node (lf 3506539) (lf 127556503011396) (lf 3506539) (lf 3506539)))) (node (node (node (lf 10000375941) (lf 102263910383674) (lf 107764488273988) (lf 10000375941)) (node (lf 11068262641749675245580) (lf 1035953265466703912) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040845519) (lf 1117019159478976602) (lf 16040845519) (lf 16040845519)) (node (lf 991351) (lf 936849886690279432) (lf 991351) (lf 991351))) (node (node (lf 1695919) (lf 8412417942723020161048) (lf 1695919) (lf 1695919)) (node (lf 20669825044) (lf 126455380754476) (lf 20669825044) (lf 20669825044)) (node (lf 12691900407449987481624) (lf 1130500272888872972) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3227913) (lf 7674755338759085572108) (lf 3227913) (lf 3227913))) (node (node (lf 84122774184073) (lf 864776894657396764) (lf 84122774184073) (lf 84122774184073)) (node (lf 1153027620231119024) (lf 8486421113790339317824) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876069) (lf 16443572328) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 12349292570) (lf 3522881) (lf 3522881))) (node (node (lf 12013887651) (lf 85770363420700) (lf 12013887651) (lf 12013887651)) (node (lf 13490495625) (lf 954875277229064268) (lf 13490495625) (lf 13490495625)) (node (lf 61030211084331) (lf 138002265997386) (lf 61030211084331) (lf 61030211084331)) (node (lf 3539321) (lf 8560054952304818077732) (lf 3539321) (lf 3539321)))) (node (node (node (lf 84122371432581) (lf 112156226453515) (lf 7674728344649111994430) (lf 84122371432581)) (node (lf 6936768500368374268044) (lf 837764097147093036) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 1117015860944126048) (lf 1728595) (lf 1728595)) (node (lf 1121531563521933496) (lf 936823495189987336) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1204243) (lf 94568200896536) (lf 1204243) (lf 1204243)) (node (lf 1414197357364863002) (lf 864793391492759610) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 6241869901) (lf 1103489670777962516) (lf 6241869901) (lf 6241869901)) (node (lf 3195163) (lf 107762072190996) (lf 3195163) (lf 3195163))) (node (node (lf 102815008792731) (lf 774704904928591900) (lf 102815008792731) (lf 102815008792731)) (node (lf 1613893) (lf 1008911878103760960) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 1103478676869480486) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490133) (lf 1044936278955327514) (lf 3490133) (lf 3490133))) (node (node (lf 94569074278532) (lf 864785690750451752) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291233317385855918090) (lf 123158993305676) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315742765) (lf 6493884492663606050824) (lf 7315742765) (lf 7315742765)) (node (lf 3539327) (lf 792724799788285990) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 548899) (lf 10470121500) (lf 8560081977201117233194) (lf 548899)) (node (lf 57727112241161) (lf 105560230330408) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082885) (lf 8412724220483030745172) (lf 114912724082885) (lf 114912724082885)) (node (lf 974947) (lf 12349145096) (lf 974947) (lf 974947))) (node (node (lf 80999653353768227677749252) (lf 136347495645195) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 112161729380396) (lf 16040468655) (lf 16040468655)) (node (lf 12544200349672429731908) (lf 1130480481410842632) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1941693) (lf 93467883945996) (lf 1941693) (lf 1941693))) (node (node (lf 5704491029) (lf 112160387203096) (lf 5704491029) (lf 5704491029)) (node (lf 4362592315) (lf 12482986042) (lf 4362592315) (lf 4362592315)) (node (lf 53332690051161) (lf 1130493676758532122) (lf 53332690051161) (lf 53332690051161)) (node (lf 3309867) (lf 7674638249566820237332) (lf 3309867) (lf 3309867))) (node (node (lf 846763051944411276) (lf 864776897476165660) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125907840311429) (lf 8265096218100487585864) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911075) (lf 138001058758704) (lf 16040911075) (lf 16040911075)) (node (lf 3391845) (lf 127555160834096) (lf 3391845) (lf 3391845)))) (node (node (node (lf 2483101701) (lf 94565113888779) (lf 882802289893998640) (lf 2483101701)) (node (lf 102816082649251) (lf 14227767336) (lf 102816082649251) (lf 102816082649251)) (node (lf 6375989323) (lf 136353669906516) (lf 6375989323) (lf 6375989323)) (node (lf 2056403) (lf 8781397851398063046664) (lf 2056403) (lf 2056403))) (node (node (lf 647175) (lf 868363) (lf 647175) (lf 647175)) (node (lf 106114751783085) (lf 1116987273641672748) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287332425) (lf 134699301928968) (lf 53332287332425) (lf 53332287332425)) (node (lf 3252619) (lf 765688908372852748) (lf 3252619) (lf 3252619))) (node (node (lf 1237015) (lf 1008889887871205400) (lf 1237015) (lf 1237015)) (node (lf 21475369022) (lf 136351925076026) (lf 21475369022) (lf 21475369022)) (node (lf 6778806307) (lf 2007224) (lf 6778806307) (lf 6778806307)) (node (lf 3473719) (lf 6272631657866327261206) (lf 3473719) (lf 3473719))) (node (node (lf 1335331) (lf 9150503880653881835548) (lf 1335331) (lf 1335331)) (node (lf 48933703852101) (lf 125357748158536) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500509225) (lf 134705745166440) (lf 66527500509225) (lf 66527500509225)) (node (lf 3482023) (lf 15972810840) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 102263037575179) (lf 936859785516154954) (lf 13221666949)) (node (lf 97318390292645) (lf 125352782102568) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502259728) (lf 16643981402) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130791) (lf 1071957875511640072) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473613) (lf 702645113209454616) (lf 3288473613) (lf 3288473613)) (node (lf 170432221659158) (lf 136350985551916) (lf 170432221659158) (lf 170432221659158)) (node (lf 51133398278219) (lf 134699570364428) (lf 51133398278219) (lf 51133398278219)) (node (lf 3244301) (lf 82473304375316) (lf 3244301) (lf 3244301))) (node (node (lf 84122707067016) (lf 85767947091996) (lf 84122707067016) (lf 84122707067016)) (node (lf 5570601027) (lf 8412670166292385923136) (lf 5570601027) (lf 5570601027)) (node (lf 13134568226422340206660) (lf 1103478676735262756) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3375437) (lf 114359544709146) (lf 3375437) (lf 3375437))) (node (node (lf 2751766563) (lf 9150593952646429409308) (lf 2751766563) (lf 2751766563)) (node (lf 128107132035269) (lf 116561923440716) (lf 128107132035269) (lf 128107132035269)) (node (lf 61030076801099) (lf 1130525566220091472) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391869) (lf 792723700276658212) (lf 3391869) (lf 3391869)))) (node (node (node (lf 900803498022609028) (lf 13691347020) (lf 999903577189843006) (lf 900803498022609028)) (node (lf 8707709974640019669132) (lf 105564659515436) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107586627) (lf 1117015861346893920) (lf 6107586627) (lf 6107586627)) (node (lf 1007723) (lf 8560289124092278980616) (lf 1007723) (lf 1007723))) (node (node (lf 1812127763) (lf 7822257240352062128152) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276699) (lf 900822187169611834) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321693) (lf 134700107235348) (lf 6510321693) (lf 6510321693)) (node (lf 3391773) (lf 130851816718356) (lf 3391773) (lf 3391773))) (node (node (lf 837756402579759242) (lf 7379535384781250838556) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 46734143692805) (lf 1026926276613275712) (lf 46734143692805) (lf 46734143692805)) (node (lf 9003074083391570215076) (lf 1130514568285077542) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277145) (lf 8560172040397571784730) (lf 3277145) (lf 3277145))) (node (node (lf 1026915284114751620) (lf 94565113888808) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 927853687049044106) (lf 125358016593996) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676941) (lf 6051198663690790535176) (lf 15906676941) (lf 15906676941)) (node (lf 954846693215076376) (lf 936849888703545382) (lf 954846693215076376) (lf 954846693215076376))))) (node (node (node (node (lf 1335429) (lf 102258474024971) (lf 8781505956480817807402) (lf 1335429)) (node (lf 57727649128457) (lf 1026930672914726952) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724033677) (lf 9150593983432754987092) (lf 114912724033677) (lf 114912724033677)) (node (lf 811091) (lf 6493992579054663139336) (lf 811091) (lf 811091))) (node (node (lf 112710479126669) (lf 15033171979) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226791) (lf 8265096202707324796972) (lf 12819226791) (lf 12819226791)) (node (lf 12544200349672429617172) (lf 16845438984) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 69826438225983) (lf 111060070252556) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117108257235091) (lf 116558433779736) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823350956063) (lf 1008908578226700346) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457348688) (lf 138001058578458) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178801) (lf 855765298966937620) (lf 3178801) (lf 3178801))) (node (node (lf 4228112411) (lf 7527172387765978988572) (lf 4228112411) (lf 4228112411)) (node (lf 8412634141899923931268) (lf 9150539933640156676168) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 134701986283568) (lf 16577781927) (lf 16577781927)) (node (lf 3539301) (lf 15570763880) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630618117) (lf 11543863340) (lf 8781695110963702595632) (lf 4630618117)) (node (lf 837765199679471754) (lf 737320) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1712335) (lf 123152416637018) (lf 1712335) (lf 1712335)) (node (lf 1728691) (lf 7231916385199915925512) (lf 1728691) (lf 1728691))) (node (node (lf 1302673) (lf 16643981323) (lf 1302673) (lf 1302673)) (node (lf 105564995960976) (lf 1008900881645305900) (lf 105564995960976) (lf 105564995960976)) (node (lf 48933972287513) (lf 1130531058946473992) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326211) (lf 855785093665898508) (lf 3326211) (lf 3326211))) (node (node (lf 10671562903) (lf 1026904286380720152) (lf 10671562903) (lf 10671562903)) (node (lf 141300197744825) (lf 900825484630753344) (lf 141300197744825) (lf 141300197744825)) (node (lf 7181459523) (lf 16845930564) (lf 7181459523) (lf 7181459523)) (node (lf 3440955) (lf 909828289865531414) (lf 3440955) (lf 3440955))) (node (node (lf 6644129827) (lf 8412670146501176623132) (lf 6644129827) (lf 6644129827)) (node (lf 48933166948361) (lf 9150620998433449492552) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835899593) (lf 138001460691006) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539315) (lf 7453232293481722200100) (lf 3539315) (lf 3539315)))) (node (node (node (lf 188423) (lf 1026926277485690944) (lf 114361558040656) (lf 188423)) (node (lf 103915460059277) (lf 8456585256) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085556937) (lf 1026943867457142880) (lf 123709085556937) (lf 123709085556937)) (node (lf 1693419988264484952) (lf 7453367386077380771848) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5436219409) (lf 7084324427007554584600) (lf 5436219409) (lf 5436219409)) (node (lf 16644571321) (lf 7527136375461634375738) (lf 16644571321) (lf 16644571321)) (node (lf 52232909840411) (lf 1130488178797658132) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 84672327663636) (lf 3260687) (lf 3260687))) (node (node (lf 101165338624136) (lf 10469310492) (lf 101165338624136) (lf 101165338624136)) (node (lf 13624713411) (lf 1008911876090445888) (lf 13624713411) (lf 13624713411)) (node (lf 13134568226422339960868) (lf 1103489671851704356) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3178833) (lf 6493992588950267789338) (lf 3178833) (lf 3178833))) (node (node (lf 55528357437477) (lf 1026906485403975708) (lf 55528357437477) (lf 55528357437477)) (node (lf 1044949476249731208) (lf 1026932871938129996) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 109412288176133265261609034) (lf 134705744511064) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3506557) (lf 882806693040783396) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1138699) (lf 1026937269984591883) (lf 8560199085085080240196) (lf 1138699)) (node (lf 3288719399) (lf 7822320301741961707564) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 1117018059967381604) (lf 14295916739) (lf 14295916739)) (node (lf 1007725) (lf 7231790286609372577804) (lf 1007725) (lf 1007725))) (node (node (lf 14161191059) (lf 7822284261949826400280) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 8486421110491804434490) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 1130488178931875862) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 7231862348601457147924) (lf 3227941) (lf 3227941))) (node (node (lf 15944730714125) (lf 8264979100320919928860) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907571876035) (lf 105561572851776) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616103) (lf 1130525563401519142) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473755) (lf 104464611000356) (lf 3473755) (lf 3473755))) (node (node (lf 6912548903) (lf 864793387331960872) (lf 6912548903) (lf 6912548903)) (node (lf 44535388921925) (lf 13691076684) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 7231790284410349322248) (lf 1957999) (lf 1957999)) (node (lf 83572212711448) (lf 7674728331454972461094) (lf 83572212711448) (lf 83572212711448))))) (node (node (node (node (lf 1597579) (lf 1138728) (lf 101166881636400) (lf 1597579)) (node (lf 1400875) (lf 1008918473160097832) (lf 1400875) (lf 1400875)) (node (lf 936861435992506508) (lf 125358553464916) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007267) (lf 8781388844198808289288) (lf 2007267) (lf 2007267))) (node (node (lf 112711552835717) (lf 123153758814219) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450033) (lf 116559775957036) (lf 1450033) (lf 1450033)) (node (lf 1098995421161226388) (lf 1130494775062216712) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14093884496544365527102) (lf 7010501415318493364236) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 117108257235077) (lf 1026904284635807768) (lf 117108257235077) (lf 117108257235077)) (node (lf 864796144299262110) (lf 9150611983537613340730) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101313232) (lf 1130517866014703642) (lf 15101313232) (lf 15101313232)) (node (lf 3391797) (lf 7674755343157132083220) (lf 3391797) (lf 3391797))) (node (node (lf 6375858207) (lf 8412616103305648078876) (lf 6375858207) (lf 6375858207)) (node (lf 1646787) (lf 1117002666804461640) (lf 1646787) (lf 1646787)) (node (lf 57731273498697) (lf 1130534360165761072) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359083) (lf 12751405118) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9463472261) (lf 102260621656075) (lf 1044939579503476798) (lf 9463472261)) (node (lf 59926672416811) (lf 1035951066443415592) (lf 59926672416811) (lf 59926672416811)) (node (lf 14966972619) (lf 125351439925338) (lf 14966972619) (lf 14966972619)) (node (lf 2007253) (lf 8781442887394336833544) (lf 2007253) (lf 2007253))) (node (node (lf 1433739) (lf 136348771008632) (lf 1433739) (lf 1433739)) (node (lf 102266595197074) (lf 1026915280154820652) (lf 102266595197074) (lf 102266595197074)) (node (lf 66526963769369) (lf 16845471756) (lf 66526963769369) (lf 66526963769369)) (node (lf 3547567) (lf 101164465717260) (lf 3547567) (lf 3547567))) (node (node (lf 48929945346069) (lf 83571340296216) (lf 48929945346069) (lf 48929945346069)) (node (lf 869299194305118384) (lf 900825487046672448) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369789603) (lf 2007128) (lf 15369789603) (lf 15369789603)) (node (lf 3375425) (lf 1044917583902081046) (lf 3375425) (lf 3375425))) (node (node (lf 15235063971) (lf 1008892084881145884) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874249) (lf 109959619362888) (lf 57729796874249) (lf 57729796874249)) (node (lf 1117020816129425608) (lf 134703328460868) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424633) (lf 828755800930730020) (lf 3424633) (lf 3424633)))) (node (node (node (lf 40134926082057) (lf 105561572507659) (lf 127555697705048) (lf 40134926082057)) (node (lf 103915728511117) (lf 7822257251347178405932) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229322191048) (lf 126458870415456) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303956300009) (lf 8560172030501967134728) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 11879456905) (lf 8264916047727113371672) (lf 11879456905) (lf 11879456905)) (node (lf 136352328261784) (lf 8486367067296275890234) (lf 136352328261784) (lf 136352328261784)) (node (lf 104576584825608357357895706) (lf 1103475377126588436) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227927) (lf 93468420816916) (lf 3227927) (lf 3227927))) (node (node (lf 85231410240267290920763402) (lf 7822194192156302082076) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1728707) (lf 105561572720704) (lf 1728707) (lf 1728707)) (node (lf 125909316706469) (lf 1103509463061299236) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375445) (lf 7010555466210603302938) (lf 3375445) (lf 3375445))) (node (node (lf 6778363941) (lf 1116978477548781596) (lf 6778363941) (lf 6778363941)) (node (lf 58829979639883) (lf 112158642487372) (lf 58829979639883) (lf 58829979639883)) (node (lf 109412288176132714901618730) (lf 1130534363923857512) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3408255) (lf 8781505953182282924068) (lf 3408255) (lf 3408255)))) (node (node (node (lf 614411) (lf 116557561708628) (lf 1044942872669519940) (lf 614411)) (node (lf 4228243499) (lf 109962706092076) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 1117018060370149476) (lf 1744981) (lf 1744981)) (node (lf 2105595) (lf 6272568601973985820684) (lf 2105595) (lf 2105595))) (node (node (lf 12013756563) (lf 900803494398197784) (lf 12013756563) (lf 12013756563)) (node (lf 12953559227) (lf 954865381624414266) (lf 12953559227) (lf 12953559227)) (node (lf 69825364451359) (lf 1130496975025029142) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309863) (lf 6494001592850987663380) (lf 3309863) (lf 3309863))) (node (node (lf 10478164980977407000588) (lf 9150422815860589019164) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 117111747322053) (lf 7822338331533634011208) (lf 117111747322053) (lf 117111747322053)) (node (lf 13208400242012188368934) (lf 1130507971483648042) (lf 13208400242012188368934) (lf 13208400242012188368934)) (node (lf 3277151) (lf 12349390886) (lf 3277151) (lf 3277151))) (node (node (lf 15436406946) (lf 102263037575208) (lf 15436406946) (lf 15436406946)) (node (lf 42336231399437) (lf 13691240524) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503516619794991923246) (lf 84671522357256) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 864776899690758172) (lf 8781587019075087368230) (lf 864776899690758172) (lf 864776899690758172)))))) (node (node (node (node (node (lf 286727) (lf 1035913685531148316) (lf 7231916403891613597738) (lf 286727)) (node (lf 57727112241189) (lf 1008911876090232872) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947084) (lf 14227816532) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407076245678) (lf 90169080578056) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1155085) (lf 737291) (lf 1044949469739286608) (lf 1155085)) (node (lf 11879702699) (lf 8265060173910305767468) (lf 11879702699) (lf 11879702699)) (node (lf 51133264076821) (lf 1032298) (lf 51133264076821) (lf 51133264076821)) (node (lf 2105533) (lf 828747003226963980) (lf 2105533) (lf 2105533))) (node (node (lf 5704425491) (lf 7822338305145354944536) (lf 5704425491) (lf 5704425491)) (node (lf 12684992669) (lf 954865384040333370) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 1130534358420930582) (lf 15101321375) (lf 15101321375)) (node (lf 3195179) (lf 8781397857995132813332) (lf 3195179) (lf 3195179))) (node (node (lf 86321998758028) (lf 864776896402423836) (lf 86321998758028) (lf 86321998758028)) (node (lf 125907571875973) (lf 112163608428616) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407277777063) (lf 1103509463463952426) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490145) (lf 11409227818) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1089541) (lf 954857684640038923) (lf 8191210149419573297200) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 1008922871206674472) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 14227947604) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 7674593206973476683784) (lf 2023635) (lf 2023635))) (node (node (lf 7527046286980976582794) (lf 15436177510) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11215841098488869093392) (lf 1035922479141044268) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1826967) (lf 1130507969201946632) (lf 1826967) (lf 1826967)) (node (lf 3187075) (lf 8560036924712169029644) (lf 3187075) (lf 3187075))) (node (node (lf 954846693886673028) (lf 8412724187497681911832) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015844126878) (lf 12483117114) (lf 105015844126878) (lf 105015844126878)) (node (lf 6913040483) (lf 16845684774) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 8191048005539336503318) (lf 3359031) (lf 3359031))) (node (node (lf 14966579351) (lf 8265060165114212745244) (lf 14966579351) (lf 14966579351)) (node (lf 1892559) (lf 9150593976835685220424) (lf 1892559) (lf 1892559)) (node (lf 66527500738633) (lf 134704134553680) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539307) (lf 130855037943876) (lf 3539307) (lf 3539307)))) (node (node (node (lf 11074117765) (lf 12482723847) (lf 999906881764573252) (lf 11074117765)) (node (lf 11068532859376786292772) (lf 125351439925288) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1712209) (lf 868442) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 101164197281800) (lf 8523800679) (lf 8523800679))) (node (node (lf 927837191354318986) (lf 8486204919017992585240) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 4228177943) (lf 11543593004) (lf 4228177943) (lf 4228177943)) (node (lf 52233044189267) (lf 1130507969470382092) (lf 52233044189267) (lf 52233044189267)) (node (lf 3260681) (lf 8781559983183671934988) (lf 3260681) (lf 3260681))) (node (node (lf 101715094462613) (lf 900805692213231644) (lf 101715094462613) (lf 101715094462613)) (node (lf 1153027620096901296) (lf 112163071557696) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 59930162520101) (lf 16846274670) (lf 59930162520101) (lf 59930162520101)) (node (lf 3547567) (lf 104463939911706) (lf 3547567) (lf 3547567))) (node (node (lf 15235113123) (lf 8412724189696705167388) (lf 15235113123) (lf 15235113123)) (node (lf 15638077641) (lf 8265096220299510841420) (lf 15638077641) (lf 15638077641)) (node (lf 59930565173323) (lf 1130525565817438282) (lf 59930565173323) (lf 59930565173323)) (node (lf 3187075) (lf 828759099465662500) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110511187370117) (lf 112159514902604) (lf 909831584239665214) (lf 110511187370117)) (node (lf 8707709976289488486564) (lf 7822284272944942678060) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107603027) (lf 123153758896224) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410180968632) (lf 8191291192222633558024) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1543675923) (lf 774702707247513624) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751532957843482) (lf 7822320309438543102010) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241869853) (lf 1103492969312894996) (lf 6241869853) (lf 6241869853)) (node (lf 3244315) (lf 114359142055956) (lf 3244315) (lf 3244315))) (node (node (lf 102814874558611) (lf 94568469331996) (lf 102814874558611) (lf 102814874558611)) (node (lf 46734412161093) (lf 8486529200181396406336) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041039229124) (lf 1130500274633703462) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3539285) (lf 855768597501820954) (lf 3539285) (lf 3539285))) (node (node (lf 125355869642914) (lf 954857684640038952) (lf 125355869642914) (lf 125355869642914)) (node (lf 99740291233317385788735498) (lf 9150593979034708475980) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315693645) (lf 630578720528236552) (lf 7315693645) (lf 7315693645)) (node (lf 702645114081869848) (lf 8560081975002093977638) (lf 702645114081869848) (lf 702645114081869848))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116978478823964700) (lf 855785095679164458) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 12885426216) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082829) (lf 8486511196778003169364) (lf 114912724082829) (lf 114912724082829)) (node (lf 974931) (lf 9127526408) (lf 974931) (lf 974931))) (node (node (lf 81000834017446539126980612) (lf 136348770959450) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 9150503889449974857772) (lf 11745452199) (lf 11745452199)) (node (lf 12544200349672429731860) (lf 1130484879457419272) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1153058959936815292) (lf 12349177868) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 5704425477) (lf 954846689926742040) (lf 5704425477) (lf 5704425477)) (node (lf 69823350956091) (lf 1116994970223067194) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690018385) (lf 1130494776270176282) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326251) (lf 792714904183635988) (lf 3326251) (lf 3326251))) (node (node (lf 103364630315148) (lf 105563585773596) (lf 103364630315148) (lf 103364630315148)) (node (lf 125908377182341) (lf 8412670170690432434248) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007335) (lf 1130507971886301232) (lf 15504007335) (lf 15504007335)) (node (lf 3424613) (lf 12752191550) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630585349) (lf 94567328989228) (lf 936845485422542896) (lf 4630585349)) (node (lf 783720904639398026) (lf 116556688949288) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 14228111444) (lf 7449731147) (lf 7449731147)) (node (lf 2056371) (lf 765686709349597192) (lf 2056371) (lf 2056371))) (node (node (lf 647215) (lf 1138794) (lf 647215) (lf 647215)) (node (lf 106114751766673) (lf 94566456442924) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769429) (lf 137997836812296) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260675) (lf 8560054939110678544396) (lf 3260675) (lf 3260675))) (node (node (lf 2080579607) (lf 8486529178191163850776) (lf 2080579607) (lf 2080579607)) (node (lf 21475369008) (lf 12483280954) (lf 21475369008) (lf 21475369008)) (node (lf 7181492323) (lf 2056376) (lf 7181492323) (lf 7181492323)) (node (lf 3522871) (lf 6493992586751244533782) (lf 3522871) (lf 3522871))) (node (node (lf 2617548835) (lf 918820094346887196) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874309) (lf 9150611991234194735176) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835916005) (lf 1130511271360757822) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359091) (lf 130857453863016) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221798021) (lf 954868679756480519) (lf 111063023157322) (lf 13221798021)) (node (lf 97318390292621) (lf 15435874344) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858317001) (lf 1032282) (lf 114912858317001) (lf 114912858317001)) (node (lf 2040055) (lf 7674701293364533772296) (lf 2040055) (lf 2040055))) (node (node (lf 5435957261) (lf 774702701744554008) (lf 5435957261) (lf 5435957261)) (node (lf 170432221462550) (lf 11543756844) (lf 170432221462550) (lf 170432221462550)) (node (lf 51133398278171) (lf 1130525561656688652) (lf 51133398278171) (lf 51133398278171)) (node (lf 3162383) (lf 6272568606372032331796) (lf 3162383) (lf 3162383))) (node (node (lf 101165338640532) (lf 1008892084880736284) (lf 101165338640532) (lf 101165338640532)) (node (lf 5570650179) (lf 8486457142587358347328) (lf 5570650179) (lf 5570650179)) (node (lf 13134568226422340206628) (lf 1130500274499485732) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3457357) (lf 10335485978) (lf 3457357) (lf 3457357))) (node (node (lf 3020202019) (lf 1026906484061798428) (lf 3020202019) (lf 3020202019)) (node (lf 114912455598217) (lf 9150539935839179931724) (lf 114912455598217) (lf 114912455598217)) (node (lf 61030076801067) (lf 1103509466014089296) (lf 61030076801067) (lf 61030076801067)) (node (lf 3416479) (lf 8560081973902582349860) (lf 3416479) (lf 3416479)))) (node (node (node (lf 109960827576452) (lf 1117004867103031372) (lf 1044939574134636606) (lf 109960827576452)) (node (lf 8707709976289488437388) (lf 9150449846254446313516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107586579) (lf 126459138850916) (lf 6107586579) (lf 6107586579)) (node (lf 1007707) (lf 8781695088973470040072) (lf 1007707) (lf 1007707))) (node (node (lf 10134659219) (lf 837753099614896152) (lf 10134659219) (lf 10134659219)) (node (lf 105015911211163) (lf 109963645616186) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820749) (lf 1103509461987557396) (lf 6241820749) (lf 6241820749)) (node (lf 3440925) (lf 6125057704176870785044) (lf 3440925) (lf 3440925))) (node (node (lf 837755303000948874) (lf 7527109337371195686940) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 55531042086981) (lf 126456722931776) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041038983332) (lf 1130517866820010022) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359067) (lf 8560226083593100328986) (lf 3359067) (lf 3359067))) (node (node (lf 125355869642884) (lf 11543085096) (lf 125355869642884) (lf 125355869642884)) (node (lf 113263389532298) (lf 9150611993433217990732) (lf 113263389532298) (lf 113263389532298)) (node (lf 15906676909) (lf 6124985639985762959368) (lf 15906676909) (lf 15906676909)) (node (lf 83568923705351) (lf 101166210547750) (lf 83568923705351) (lf 83568923705351))))) (node (node (node (node (lf 1597573) (lf 105562444922920) (lf 855785096081817648) (lf 1597573)) (node (lf 10920940892388331929636) (lf 13422362664) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 130306155323533) (lf 1008922873220038740) (lf 130306155323533) (lf 130306155323533)) (node (lf 1666398940256026706) (lf 828752500516749320) (lf 1666398940256026706) (lf 1666398940256026706))) (node (node (lf 112711552868493) (lf 15033524320) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452263) (lf 8412670155297269645356) (lf 16040452263) (lf 16040452263)) (node (lf 117112149942421) (lf 1103472077786349576) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093884496544902529118) (lf 114358605185036) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 117108525670547) (lf 9150539907251877609496) (lf 117108525670547) (lf 117108525670547)) (node (lf 8523341883) (lf 123157785346106) (lf 8523341883) (lf 8523341883)) (node (lf 1585320401323098192) (lf 1130507970409906202) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3244337) (lf 7453367392674450538516) (lf 3244337) (lf 3244337))) (node (node (lf 6375596059) (lf 7822320292945868685340) (lf 6375596059) (lf 6375596059)) (node (lf 8412670170696942895236) (lf 954873080621727816) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266394278) (lf 1130525564072607792) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359079) (lf 107764890763326) (lf 3359079) (lf 3359079)))) (node (node (node (lf 2483200005) (lf 1116987274916986924) (lf 909831590682116158) (lf 2483200005)) (node (lf 1417261) (lf 136347495645224) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 15033172058) (lf 14966989007) (lf 14966989007)) (node (lf 9224480056518695862450) (lf 7674638242969750470664) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1433745) (lf 16644137080) (lf 1433745) (lf 1433745)) (node (lf 105564995944592) (lf 123156845821996) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526426865689) (lf 1130534357481406472) (lf 66526426865689) (lf 66526426865689)) (node (lf 3416479) (lf 882806691430170636) (lf 3416479) (lf 3416479))) (node (node (lf 86871620378770) (lf 126454038577176) (lf 86871620378770) (lf 86871620378770)) (node (lf 141300197744817) (lf 8412616123096857378880) (lf 141300197744817) (lf 141300197744817)) (node (lf 7181459491) (lf 16845979722) (lf 7181459491) (lf 7181459491)) (node (lf 3506491) (lf 8191210135125922136086) (lf 3506491) (lf 3506491))) (node (node (lf 11208532131) (lf 116558702215196) (lf 11208532131) (lf 11208532131)) (node (lf 57729259970569) (lf 1035937873914544200) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020816129425608) (lf 1130525565012131902) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3252619) (lf 747687704002871332) (lf 3252619) (lf 3252619)))) (node (node (node (lf 319495) (lf 12885426187) (lf 999913478834339920) (lf 319495)) (node (lf 103915728511141) (lf 16643981352) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724066449) (lf 125359358771296) (lf 114912724066449) (lf 114912724066449)) (node (lf 206716307161192) (lf 7674728314962298044424) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 9731940489) (lf 7379472332187444281368) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261784) (lf 7822284280641524072506) (lf 136352328261784) (lf 136352328261784)) (node (lf 50033349713947) (lf 16845537300) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 6125012668180596998164) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 1116978477548240924) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 1026926274868363328) (lf 14161584323) (lf 14161584323)) (node (lf 128108474425541) (lf 1130517866685792292) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244369) (lf 828753601236353050) (lf 3244369) (lf 3244369))) (node (node (lf 2751766533) (lf 126454307012636) (lf 2751766533) (lf 2751766533)) (node (lf 1663051) (lf 112157300310092) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261609002) (lf 138004682096728) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539325) (lf 101166076330020) (lf 3539325) (lf 3539325)))) (node (node (node (lf 106507) (lf 14227767303) (lf 936856480538820676) (lf 106507)) (node (lf 4228259887) (lf 900814489514475564) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 125352782151780) (lf 14295916691) (lf 14295916691)) (node (lf 1007709) (lf 7453151215494289850380) (lf 1007709) (lf 1007709))) (node (node (lf 10403111059) (lf 864774697379168280) (lf 10403111059) (lf 10403111059)) (node (lf 9224227824150619963546) (lf 918836585679126586) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825498701915) (lf 16845553686) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162407) (lf 7674584206371291693076) (lf 3162407) (lf 3162407))) (node (node (lf 51129237069845) (lf 8412553052910864777244) (lf 51129237069845) (lf 51129237069845)) (node (lf 117111747289283) (lf 136352327729216) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400242012188368994) (lf 1103509463195516966) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3490139) (lf 114360215797796) (lf 3490139) (lf 3490139))) (node (node (lf 88859811084653856798556166) (lf 102260621656104) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132727140427) (lf 1117004865827848268) (lf 51132727140427) (lf 51132727140427)) (node (lf 69826438324327) (lf 666607517547266056) (lf 69826438324327) (lf 69826438324327)) (node (lf 10200743947) (lf 882796792335859750) (lf 10200743947) (lf 10200743947))))) (node (node (node (node (lf 1335443) (lf 136348770959400) (lf 999900284157935664) (lf 1335443)) (node (lf 58827831877675) (lf 13690830888) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062963875027697804) (lf 9150611997831264501844) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007251) (lf 6494001586253917896712) (lf 2007251) (lf 2007251))) (node (node (lf 112711552966797) (lf 15301640203) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416622121) (lf 9150539918246993887276) (lf 35737416622121) (lf 35737416622121)) (node (lf 134154714382484) (lf 1130496974085505032) (lf 134154714382484) (lf 134154714382484)) (node (lf 17249018081) (lf 738667310608580620) (lf 17249018081) (lf 17249018081))) (node (node (lf 117108525670533) (lf 1035911484024766488) (lf 117108525670533) (lf 117108525670533)) (node (lf 105565935583406) (lf 1026922978078392378) (lf 105565935583406) (lf 105565935583406)) (node (lf 17181712606) (lf 1130525562596212762) (lf 17181712606) (lf 17181712606)) (node (lf 3424565) (lf 936830092259754004) (lf 3424565) (lf 3424565))) (node (node (lf 10671579287) (lf 109961632350236) (lf 10671579287) (lf 10671579287)) (node (lf 1695945) (lf 109959619231816) (lf 1695945) (lf 1695945)) (node (lf 57731273498665) (lf 134702926594110) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391851) (lf 122058542137406) (lf 3391851) (lf 3391851)))) (node (node (node (lf 10000343173) (lf 102263910252602) (lf 1071961177267748926) (lf 10000343173)) (node (lf 24741897609229) (lf 123152416636968) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 15301640282) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 855785093397463048) (lf 2023543) (lf 2023543))) (node (node (lf 1695883) (lf 6862891440528599253016) (lf 1695883) (lf 1695883)) (node (lf 2523172) (lf 125355869110316) (lf 2523172) (lf 2523172)) (node (lf 66526426767385) (lf 1130493675819008012) (lf 66526426767385) (lf 66526426767385)) (node (lf 3383707) (lf 1044936278015803404) (lf 3383707) (lf 3383707))) (node (node (lf 48929945346057) (lf 136349643374616) (lf 48929945346057) (lf 48929945346057)) (node (lf 9445602264933595545776) (lf 7822338327135587500096) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007363) (lf 2056280) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 90170288537626) (lf 3408193) (lf 3408193))) (node (node (lf 11476983971) (lf 1026906483659063324) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745161) (lf 136352864600136) (lf 57730333745161) (lf 57730333745161)) (node (lf 136355080093896) (lf 1103509465208782916) (lf 136355080093896) (lf 136355080093896)) (node (lf 3449251) (lf 7231889378995314442276) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79790579942186610048679940) (lf 105562445430848) (lf 130854232637528) (lf 79790579942186610048679940)) (node (lf 130304007577741) (lf 837764094731173932) (lf 130304007577741) (lf 130304007577741)) (node (lf 941365585509941392) (lf 9150621011627589025888) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303956185273) (lf 7674755336560062316552) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14026940553) (lf 8412490000317058220056) (lf 14026940553) (lf 14026940553)) (node (lf 1531963) (lf 864793390150582330) (lf 1531963) (lf 1531963)) (node (lf 104576584816600607743361050) (lf 1130496974890811412) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3277079) (lf 96766955749396) (lf 3277079) (lf 3277079))) (node (node (lf 85232590831888008332066826) (lf 774704903854850076) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1859779) (lf 8412724209487914467392) (lf 1859779) (lf 1859779)) (node (lf 130307766132933) (lf 1044925281758674980) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391829) (lf 855785094605422618) (lf 3391829) (lf 3391829))) (node (node (lf 88255274378863047984037892) (lf 136349911810076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829979607107) (lf 8412724216084984234060) (lf 58829979607107) (lf 58829979607107)) (node (lf 1941613) (lf 76974940848136) (lf 1941613) (lf 1941613)) (node (lf 3441023) (lf 8781695104366632828964) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1155211) (lf 125351037190155) (lf 8560289157077627813956) (lf 1155211)) (node (lf 7449468971) (lf 9150485875051465343020) (lf 7449468971) (lf 7449468971)) (node (lf 48933972369429) (lf 15435907174) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056429) (lf 6493929530858903093260) (lf 2056429) (lf 2056429))) (node (node (lf 14161240211) (lf 8412616101106624823320) (lf 14161240211) (lf 14161240211)) (node (lf 12685107373) (lf 8265096210403906191418) (lf 12685107373) (lf 12685107373)) (node (lf 12913153249393756454942) (lf 1130500273559961622) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3408169) (lf 7010510426915794632724) (lf 3408169) (lf 3408169))) (node (node (lf 1279072873654419468) (lf 837755301054070812) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 125907840344261) (lf 918844281186779208) (lf 125907840344261) (lf 125907840344261)) (node (lf 13208400242012121219110) (lf 1130514568553513002) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3318163) (lf 11140792358) (lf 3318163) (lf 3318163))) (node (node (lf 15436464295) (lf 900825483422728232) (lf 15436464295) (lf 15436464295)) (node (lf 44535388872717) (lf 1117004866230616140) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503584176538449985582) (lf 828747002958528520) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 954848892238331932) (lf 1044926379995103270) (lf 954848892238331932) (lf 954848892238331932)))))))
set_option maxRecDepth 524288 in
private def p33378 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44f417251f98fb61cc28fbc0c3064d47d60688c94a3e70afc8f8d1570cad47be8cb8d28a30b064c68546cb8f921b2a853d185054d1afe30b867b214e1eba34dc6bf0d3547b606d91eb808e028237cc07b00ae06cc8ef82230df247a63e48706a3cf35b465491df01a21bda8f2c6cf0f8e1b228f1c681007a00fc0c65195886646528f0c6d30161477e0d981f6a32b01fc8ca51dd803e08d28edc2910469476621791d7a21e36428c4c081231132fe49b89410bee24e235bcd470d6e32fa8ead10f1a35474e528821f13f5437e02090dea3a3035421586b2a39f00fc03551cb810a10cc0634cbfa36a465c14a8673064e07e405d80c30352068401181b707e234ac6948d37239608e411d8cbe8d6f0a548bb86b68e331a0433e8673068e0c7a36bc7b70db91ace05886d705521acc38c51c78ba2340a8e2c07900f634428d3c04703c9369602a91a68d6f1adc3a5c29503f11ade340867f052a01fc8e182671a8e005400f8023233e1adc8e380b5018606440d480a501420fc40c483f302e634a400f919f002a1a0433f82952386099c03d91c51a4a36946898d971b2203b421884d50ba20f943a5815ea39b1ea43744da5841e08e48e58da5233632a28e5c5d11552342c8e4c4d51a85471e14a91a2a38b1a0433f82952386099c3398327003e467c01180c3035206941f88cff19f233d46818d050472174426a8aa88d6f351c011829500fe470c0f8867306160c9c06181a907e21a0433f82671a5234dc33986690ba227b44fc8a3314aa192416587290d6e1ccc17284d51ab608e46cb51c38ce606fc11a51c187820e528dfc67306660c7a8dec3cb00dd46ee1488326a37316c40f551b78f921b928dac6810cfe19cc135826f01060a448d851b384de46c60dc8234a35f1f24368474b8dd21ea43a551ad8ce646ae040816ca3531a0433e8673063e0c9c1458346a34f03b48d2c0b10d5b1b4c35686dd0261468e3398326a343011c03f868101ae0794050806b003e052c0c4919f834245aa8cec0ef026d466e0a5806aa3330fcc1f051978ce607be04181eea32b103c1f750f1810a43c28c9c03d00d546463ee879f8f9e1e7a8c7c147026d1bf637e80b10d661b5a8c6c673063d4626339918883df0a4411841e783ce00540f7518b8102462607b8170a30f0a948c2c0b10e2a1f1c3675183885a37268878dc8a30319cc19381a9034a45fe31690d2a2fb19cc8bdc0b5016e0c9a8bcc29522ef06dc0fc5175802e008c0f250c5808643128b9c0d700dd45c6323916f8d321afe3ec86bf0f971f2c33d516d8c5a186c1c18498a2d719cc8b4c08102e142663209098a2cf18b4311832187521104255431f8642030418f472f8c7a0df424c46bd8d7a1cba8b2c2e50e621ccc35f86b70e361ee439482bf0cae081c165513da27a1cc28b1c63d0cc5070e0e081c30c6d45861829124a2bf18e42d986608d77123c3b286590d761f0a8aec0950845456e0ac8178a2b319048a05133a2661cc28abc7bb0e3b1f3c38e46b98f7a1ae43a0832aa28b19ec28a91450f9945563c386bb0e860cb28a9d0f30049454635f873ca29f192434d514d8d7e1cf4196514b865a0b348a4c73d0e4f1f6c39351478ebe45163e78782a28718f4239811b09354506335869a8e3f1c7c19686b90e8144fe3ec913d8fb61c6a89dc2c121eb19ec87a871ea27307d416547b38f66185a3b0c7bf0ec11dbe3b787db0dd51cde3bb87890e6d44de3ae91358fb61dba899c7db0f7144c635c872b059944be30b87730f7e1eca896c67305ea0bdc15c822ea2571bbc894c7bf0e3d449e00f80210a85449604a818aa24718ac30e90aca2430a3c11747858a22118e3de87bf0f09117622e80b908c5447e31d8498a23b192418882caa237004c0108392a23306ec0dc9106a22f0bd4883808303720a44117511581ba01aa889c0f3024144461ad83eaa21f021421d835b07e144365f68bfb0b362fc2333c69f0ccd442e090801f03d5442634f85c08def0a9c37b87c70e290be633982ff05f1441e33982f8a20b193c332510386061a3a880c651075143fe3d486dea1fb0ea42c4c5810b1218da87dc0bf004943e62aa90f78cf61e3c87ac7bf0fa143ce0dd81bd0c6d32c60428cb121e310f41f850ef8c9e1982876d0ed0be2154c2948ac6a1db17c455f50eb959a43a617f8b2ca1cf111406350e58c4a18c425550e38c9a1992870c4f70a2929be53782ff15c5437e1e9806ea1bb19cc59550db8b8216ec32686630cfa18da86cc0dd00dd435e1e8806ea1ab0a3430343eb810a10ec1f550d38c4612aa868c67d0a45433e28c868ea19b118405a8508a19712ac32890c8a17b02141aa90bca19310d41e090c786a60ea285dc4352175431606f90c3879e01ba860c43507920ea285fc0df079e01b285ec40d08660faa85dc3c908c142e633d832b0f9a1f3c39f50b78fa242d635c871f057d42ce32284bd0cb142c6183868ea15f18b430f90ad860a1a3a855c4e50cde0f6c2f190a989b219ec3b790a78fb61f2a2ecc66f0bc60f6c2ec50a58cae153c851c7bb0f1b1f3c3c650a18c5a187c2f8868ea13f19bc27283db09bd427627084daa137114c22d80c6a133195c34c90978f7242563ed87d8a12703fc0b550918b5a12e432d508f8c8a196223bc47508ee0092846c5e514a1422e338830d05c508060df828f0401) (ReplayFast.packedGroup 6 0x30c06080bb00a619cc11a924d2476008c0d68cb91a1a01dc014820524f702c437e86cf0ae21f1c360927aa51710c4942917f034a0644029807901621b543d4877d0b8a4a246988d370d2a135428152898186030405d867307ae0fc40118235241517168bf81a5221e4a0a164c6690ce61a541708b111656135426984cb0b9e17146b682c90d7d4a0e33992831a614a1e2e88b0aa50b45fc0d292772362030433980d10196034c6858d311a86351c6958cbd1a7649348ca8d29250734dc17085d109aa2c2a8bfd27722fd1bf637e81f6a4ef49dc0d38cf6a50310bc907527f8ba235f293cc28300a6034405886cf0f8e1c541555277a4f249dc93ec1a91a6149ee1d483ab00c51ec63e787b10c2d49e61638d26a4ef04b48bf52758ce60c341888b10a4e719cc5ae831715b149c60298205005a017a937d10f243949b606180c10c091c5e3628716a4d70ed46da5269877636d26b0cd8b24763582933c07b00fa482a932c27d04e6363a931c27d04fe18246dd525fa21e371a914c5d11b8d46c68d8925f1a4d00ae014802b198248a466d5261850a362a92fd25f0186030405d81f900460fc469b525fa47a055c097925f0ba234a292fc0c3018218246a3525d8186030430451838862460a92dcd29247634928d8d1b124ad48c62e89230a4b302d406082b4a4af462467b51b183420b1c698477f9b1e0b1c67f470d8efe1c326a7c6731a9e35ec04191b0a4ab4954691523b837248ea92ac2e11b15494e0dc826aa4a30a1c6b1524f81de4742926c07f0ce6093c118524b851a1812924d1e50161491e0238251248b06e40f252419af60b846c7523d81062c0a91dc6730106093411951f5809647d28f5c0530196023403091cf8d8a1b328e1c07b044146a61458266a2cb45ac078818ea1bb0c3c19550d3850e08d2581c673160518262c98608a1871f74399c7cf0e651c2e3d4870a9ad301fc06c825923d534fe3de8740960706fc1478234825f04bc581923a9a2b11042844ce38e1a003c3bf86b099ab0a240fc4b218cae2c5633d87bb0f9e1f32581c317190d2bb639087018f5a1c02422c013007a063c0b747d99a7e33dc09f8c948e631a0433e814b06811aee05a91ce83e7119c25b84e30d7505b61449176825f19cc398812f247a345c09687d919c605b48b288f082db19cc422812d0fb2338c0f98171002605b4340861b0cfa18b46da849b160612246d78aed162a063c0a6852301ae430a576c61b0c4619f433984af095a2ca457683c30cc107ce096862d03e51f6631680f122d607ce0d190d2825f35a43398731063e294442281f319aa0684193828b05320a548c4862b0c46480c0fa8b210b2e16643ec812f11e11f6633990dd0c5a0b443ec8b2899ab19cc340861b0c5a33540c48979021a126c58141f38d0219fc8c08d15237e344c8d48d0d03a6080c0f98d0f04ce0a548e151a9a30246fc689917d22f2012c68782092336324a3ecd1510f721f6c3ec915909ea434a8b2c13d1b69454632086569ad346a40d08d1499af148c2844b758fba1dc63e787708e631cc466b866916ea1ca266bc6490cd20b340969241229e1f745bac7cf0e66489a398ca510cd21cc4644864522c904be8c48673066606848cf917d064e004c14c806b19ee04bc66b920719451cc68a88b7514a219a433982e50e621f6c38d92471b4234540d08327052a0a2c6b492451b19491e30d862d05a224f416081030216126c6155151990e19a417287350f7e1cac39887db0e3629448a8911d248b080c15f52438c8a195c165820b06554906311862d247f13d4255514da29a1cc23dec7bf0f7948f668b91891a011d7e3e7875ea4730ca491c831121b948ee3398b26a4730c3418b8b74a2a3489c19591510e6148de2cb923588861812919c5710c0148c68878db0a45f36c42178dbaa45b020433982330462007c060916aa45706b411950b7a16e19ea8c4c19f231148a6040867301e206040b75227862e0b9266bc13b19ad489621c8604a4471f6c3ec9158a4430b9490fc7310fb61ee432b521d9a22174468d521b88ce1afa90cc4450c091c660f9829d0e31485e21c80c6a42b06841935213841e3522908c2990c094606078919e83e707cc14e9181240547d60db81e4a3df335c68581751979479e33982d1063d07ce0f99181853246028e8c1a5026d352e061860483e707cc6a58d46a35f1c1469441f383e619cc55489ed14c2080c0ad867314c20c2c33491faa30b461467b51a1a21e479a0f9cacf1a8e07cc4f68d4ba3de1c1688782a98ba234da0f9c673063e0ca48be827500ae465c1018209041607cc8fa82a9193e352c6c491a121be330c8e88d808d6702c48d78706855301ec13a80570d660aa42fc871504461f1c38251f5819a47d465e91a11a49474603b91d0a41b035c0355173807a45ca905d10f1afd1a9e02b827901621b3c35387152415481e9018d47240e47d464a8209241a483e8878d36a41b015c13c807d085e02c436786a70e2a09e4905c673063e0ca415552098406082464c520780ae09e4339920700d602d405b80d701be0c8c8da8cbd1a760ca48cb807723a208ec69452078d02004c01e8041007e467c8da8cbd0316349466b8d0b02ea090c1018942a40b052403546c58f6e1b12901c6b71a4d480602a8130a3ff17446b651fd885e443c6b651fb857e)) (q (ReplayFast.packedGroup 6 0x480c94080790d4e34aa966d2bf259702ac964c673258f0a2c19352bfa58617d40da92bf221e48ba961d2b51a8e484496152c5a422351a961c1b51a614b0692e92bca57f353c95ed20f036a01e402984a71a0236d40768193027e469295dc673064e34c295cc0d925594ade04283f0a56b11049074afb949e29442fb8a5895ef09e41418d6695eb19fc04383fb083e19cc57b8afb0bee2bd20dad20f015606d406480d1019634ac65e807f08824ab4959cd272563129c957c2c719ed4ab614480c6a55734a49268cbca53b332c9268d80836b443c0da4dc58856356e94d8dc899f302141f8835507de19fc1448d351ab6031a0dac1b51a6d09f668182c71ad906d667c81b505c219cc1ee8b26836b33e413e8195241e01e402980b10da21b4c3e487b70dca1c1c3a486dd253a06d42538d0301da04c409f8dc4a53b33e413e8079032a014c05886d30f6e1b749078441253e4a6c94e529f80a64a7c0768131027e375a954c2890c094a76907844119f209f403c819500a602c436987b70dba35cc0d982c7253e4a74952c60122ff014c2b886fd041208348bf529d851a4a7294fc4a71a0d4a76220860525394a5605c80c5056506d6170827d032a01e4334867309ae13441ef85d1036933e6887920f252a4a7c67c927d094e020c5819263251b0b1c8fe4cf9a53e0a140ca920f00f2014c05886d30f6e1b7467c923d1b07129c67e80ed026204fc6c14cf9a53e483c95092a5241e0654142807900a602c436987b70dba33e46b9c053094e33ec0768131027e35ca67cc083050a014c05886cf0f8e1c541858673094e1dfc1048cf9238b4a341194cf98da61edc37d86cf0f8e1b040298023035a06e40fb8571058e459c67c83ab23894a9e09c8136854f082415352a58106483c0558287254719f42208509018e038429152a19ac6129c941529fa41e4a546c58083160635e494ec4a7058e341a6b0c6cf0f8e1b046c58083160635e405586731ac20a1c93882350272007c16381371a0d4a56222929525370a5c302529984ee0a046b35295888a129c1ec92859ac64a0e1638cfca49b0a1c9265229815619cc8dd51c78b9a1afa8e2c02d00c534d60428d34a34f0d546adc0d9084534d621980e1018d3496014808e99c702e415a46a784121a9a662c0ab2345089e0298673160608d46ba81b90502089c6ad475581a2032c662444b8eaa112a2e2c6810cfe19cc0418231046a031c0dc85c48d8b08e438c460985320c9a21fc43f0c09171606d826e87c7020c1498235004610fc1f843d985261812113c0b1040a00b436986c500c502ae06080c323620f8c06580d3015632e468e91950c0a4a12055c3e301a234ac34983e3019632f40698d3b232a34dc2e2923d1a5249b46a385d10ce634c405582e106962c2c69a83d9082a2bda055c3e3019632f40698d3b232a34dc2e2923d1a5249b46a385d101a234ac05591b1238a34c494182e11a86069c67b80ed044e34940db8259234d089e029802d0362338c11343e38b8a030c06083e3221e18249424dbb9a0e36ec07682e102c50f8e93683e30352471c33992952452443c91782e116222c2c2fc8d46a4534a5493680c1018617141f181a924ba069c8e391b1247a47140c8805301621b443e486e50e0e1d246a3910f1a5e03b494c81629a5f3404681870587be0f9a1f1d26d0b8a1c148e3923d07c61a4e8df8d2e87c734a46a38d310ce60b845888b0b221e089634a9228836b2cac112822707c61a4c0da52979a0a135468151c78b8a030c060920f035249748e38609252d498e683842f1a054976931923d1afa18248d751c7a4ba483c0d391b10b8a48f48e281910186030402980b10da21f243728707221e182494a929b02ba00240768227238e341a94dd20f252a06a494cc2e11a61497692e926d252f4a046a3527da41610bc6c5525da41e06a42e2923d24ba49f4947d1af251d49f6907925d02b205cc8d885c5247a47140c880b50176014c05886d10f921b943838749252a443c6a3927d1a6e0f7c2e883e3044a0fcc0458237014e32f294ac5c5252748f4694520f9a861354907525da4ba1712948cdb7221e13546d8528f9afa09fc6dd45038d2a140a945c13b02614a2605a80c105654a162e2923d23624986097921d1a450f9e2e883e6a4731a5426a89c4a35f09f493041b5836a17ac35f43df84fa0b84005800d02c60f7c11347058186030430285c50d6e34c48d785c5247a1adc8d886810cfa19cc6a38d0b1a520d0c170870515bd46be6a385c50d6e48f469891af247149ee36780b0a4ef499413b8d7c8b8b030c06086050b8949be21691d4a2ff16146cd45c5a2fe06942e28d4f9a9e0a0c1428d6a9a9f35e41408dba8b8b351c942917f034a49dc8d885c51aea36dc68f8d4f1b0a0b849379279885e497a937cd4f1b0a06cc8d88d1f00f2064402980b10da21f2438382270ba2497a6a7d1b11a3e01e40c880c3018202ec0298673046a008c0d681b907e2356c6e38205005a10bc93d45c5a50a45fc93785c525164a2469380c124f208241028d4ea4f310c40c8805300f202c436787c70e2a19f434081a506864a3c34a92791a6e135493a528f818202ec3398d7d1b1e08c4946c237054d49e603c843116ba49e426a8d90a51746c468545c5a3621714685526f88624a148d8928b025e343c93791b10322) (ReplayFast.packedGroup 6 0x35e4104800500c60eec6eb400580f2014c05886d10f921d2437281b5004e0014000802907c2057c6b08cd307e605cc11b80a899f334046a7807900a602c436987b70dba1b443e487490e0e1b940da910f19f235cc94f92a1094e0b1c6974d5b9a8e35f48878d5a9ac301e402981b5041249d48c34cf99a0206d40ab83f7256a2c0e92a8cf8910b089468081b51b1e367444280831606359c3bf8d611b2d1dfe253877e9ac3065403c8053050a02c436a87a90efa3582680c0ab0ce618246808d8388864a6a680cd8307bf06540c983df094e34026c1cd8b0886089403c8d831ad60f6413a8d851af9360e6c582771b06362c22186010c0a0a4c0018585077a36226c5c22500f2363c0ca844307b24a6c6bd8d67253236160d992a49b070b8467c400380f2358c10492330005356e6d88d538ba2311a67cc1b515ef19cc58648858ce649045864669989e311c2fb8c4286a32bdc6a3434f818a468a112c1b501560894144834f084a0d443028d47085e19a407080c7112617e4442466999f2370a1a8c4250856109c6ad434f844a0a240558351044a0a240558673064e0d3c1128289247a06d403c80ab00a6360c302925d01621b4c3db86dd0d2219a46a98d848d2336cc6a380e11a6a1a440634d538ce6354a6c2cd8b1afa360434a80e11126031a6c1c4410886360c6c2822707ee36de33982e10d2a2c426c2c443086a37426c1c4351b01354e1708b11107e1a5406380e11ba10d3e112828901560d3c1a8c19525750d3e1a7822501560a248d1434f86a2089414481b500f202ac029925d01621b4c3db86dd069e4a6c3348d471b6e443c9518691869236c2334c289247a06d4055867307ee0fe4170883f25450fe60298d8287ef19cc6c28dd9221e0b849438dc6869f01e40298351044a0a2492e80b10da21f243a4923d036a19a41fb83f91afa351c887834f1b610fe6112923d036a19cc6a3869516220b8469443f786a24aa41124351844a0a240558673064e0d4422083de86a3089491e8443251e06d403c80530cd202c436887c90e9237346be8d47221e11046d88db7069f17446a98c4b07ca0d3c1a8869107ee0fe435f4dcd844a48f4221928f00f2014c05886d50f521df40da86732432140c6e682e1161937362208d8487bf06540cb8db6844b02ac33992c7044a34c21a4c08324fe2212113c4351b6508961128425044e492c88784a724c64a346a34227844e460c93c8dd8844f10949254225832a01e402982250882492c6a780b10da61edc36e8d732562089611381b5015619cc1a4924b044a35d46b78d790d2a03845888893018e0b849284225832a01e402982270692492c6a780b10daa1ea43be81b50ce6443c1ef8dcd05c22c2c1128b109b9b02ac9078dcd1b0a03846e9520f832a35860da850287bf065403c805301621b443e487490e0e1b940da86731ba235846e480e105c206cc1ef83e1107e058411083f3011605cc11b80a719a50d260ca8227036a01e40298673017e03142218d4f01621b3c3e386c90d8210d46e68d6f1ba21a5458882e11b024a7491d8235046200a46ab8015003e08dc938808d027204240b9812119d5089e1138447015619f41a48cd69ba7020c14380c68a0302141f743498882089e22381b500f2014c1138ccf0a0236dc6b58197221e36c49258d4f1a8e02c436786d10f8e1f2436086e50e92354c9348348999f10a4213925e8a03089c9258d4f1a4e443c03c819500a602c436887c90e9206d43398ccf0776374c28082e1162248bc6eb45018daa1ea43be86d10f921d240ca81b500f214046b04dd380f2065402980b10daa1ea43be86d10f921b940da800b02c60b846e98d60999f443c36887c90e9206d403c8673241e333c1708b111a8e48be1f3922e999f443c36887c90e9206d403c8d61199e4ad634a8c4ea4b70364063400380a602c436787c70d82018c00186fc844f06d403c80530cd202fc0628425044e36dc0cb910f088636c46a78d4701621b3c36887c70f921b2438387491aa60014006834f06a2496c6be85d11896088c1f286910bd60fdc35f525b8ce649341188cc7046e0fec0474d5387ce0f846be83fb249a331a1a4d10f1b6206d403c80530cfe0d24002800b0696018c0af8daf041a08140b98db91aa60f0c2b1804f1ad2107c1ca522f8d2a371a280c4470cfe333c34a850108920f845ee920b249a107a667cdc71b0a0f8492683fb199d089e02981b50886109403c81951a9e02c490c86d50f521df49178227077606542128dd38a06374a90cc6d10f921c1c372819500f237246b083df243148be0ca84251aea140c6bc4227a41e089a90cc6d10f921d243728195084a02e405f81b500f237246b083e105c20fcc1fa83fb02c2370466981730092028a113d10f0daa1ea43be86d10f921d240da8673044e3584170839f15d1089e0ca8425018a02fc0da80790a06089c6e383e71b09483e36887c90dca1b3c3e386c1032a06d403c8053000a002c0318163040a0b8492d46a79ac6493466041b58156483c0da86a70192034406580d31a6234ac65e828b00fe34ec8c2c437018d1a9e90786a7230a48bc14a92190d6d48be8c286a7247a4ad40da8d8f221e4a6c93b922f2579461635380ab0ce60a2419392b50d4e0a2430280ab19f206d491792c08d4f483c0ab92c30bea4afc96684a7230a))) (q (q (ReplayFast.packedGroup 6 0x584000812f01560d3c8c48063050e0a941a48d7f07c34624000812f0ba24a121a7c0010156348c6878227010648ec14392a31a1a347c102869514b1018e340867300c5089e000926082c3089c1a780c5035a48f41ef8673017e02ac0b043df800204bc0558d1d1a4634d490e434f8002089c06280bf035a02ac339834f06a310d468e4227817e06b400080ab0ce611040068351247a46bc0b0822686a30004220800d035a353c06280bf015619cc113834fa31205c400f8235221e00040979285054a0d262e8827c854b341c1638d78844f034c21280c5017e000409780530ce6348c887921d1a3648ec926823100fa343465c8237016200b41fd91e5011d08960cc8d071a0606d62e88cfc835b0a3491a4063810246b40b880f100c6031a0b0c171003e3352031c0d9031d016e00080ab0ce6345c6be808123ba05c2006c199033a34148c48d1e800302ac0da800101920344069800d00c61d546c9807f232a34dc0d68d470d6e359c21a88851af61744519805b041a05845cc41ad8532485a031d2cb001b00040688d2b036a0004031800d01a602ac1128289044e1a42006c1ad05c202ac0da800101a2032c0698063001a03241128673107e10d49564225835a06d400080d10196034c031800d044a331c6a38d6b232a36c42e88a33035a018c6a381b50002034406580d3001a331c8ca8db10ba2016c1068b99078e36e2112c1ad036a19cc1708b0b221e0aa433981b5035a0b840318d7913ee06d400080d10196034c031800d0ce6016c1068ae9078e37720d6c00101a234ac00080cb255500363398d931b66374494e82e1161617440064161878e366a031c0630872492c00080a781a234aa031c00101a6032c06880c90156364c665828d00fe002e22180c6800306d40558225000210940578063035a351c35b800b02c247f4442927d0412029a0d6c06300021094908406380c634c20b1d27524e5058600083e11ba210bc006d10f1b85002e8ec8d9c800308940da87050002002c6a386b706a200341fc80a780a6016433989f7147228cc2fb821f0ba24682006c22500020f84055800d014e221469440a781560d3c000400da4523602005c00100070a6466240018e0a0f8411281b500f2014c1ef8001247a49dc05886d10f921b943838749000605840b18db31a8e443c6d883490ba20f9c1f2800b001a0fcc0af822302e608dc11d8cc701b6029a0b1c2e115ed0586000923d1afa018e11281b500131a0433e8005a4ea0d0c939400387c20f7c03c80530e0a0894000923d24ee02c436887c90e0e1b940028009000636ca004c29707c206d403c867305c220fc0b18161001203a40b98221046e08ec11c922519d6332c6ab929b009602e40504005a47a3604001c439253500061f083df0e0a06d403c80530006353c05886cf0da21b4c3e387c90f6e1b0438a86e50e921bec00280011b6635ac6a3910f041236c48ef83e70ae20d2c8648dae800306d46a7867305c22c2c887800123fe35e2000c3df00f206d41708163000203943398b110156014c10491df00be1dfc09c81371b7500161f083df00f2014c0018d4f01621b3c3e386c10e0a08940da80ab000a36cc1138d6b1afa443c2e282091b6202dc0d690c91b5e00bc9358062835b02c436887c90e9218ac31185710b2e1bf41e38cf8800b0f7c03c80530006353c05886d50f521df436987b70dba06d40028d791ae6140a002c3e107be01e402980031a9e02c436787c70e2a1c140da8209054a34a404181ad0ae2001451c877f8ce617dc585830f05550016382820900f2014c05886cf0f8e1b046e480052192018c6e083b51bad0a966c08dd1035a15c433441ad810602c436787c70e2a19cc37e81ad24ea08cc11b82a48a07140c6ba400387be089403c8443000649943bf89211b0a35aa490c07900a602c436887c90e0e1b942218705044a06d433982e1107e058c0b0800902e6088411b823b04724a94490477f87c20f7c03c8225000649942218d851add000e221800307b235f2001c77f07be110c382827707b2482c6b18003075601e402980b10da21f243a48443044a06d43028601016e45fc67cc45f001a4662490ccc123da35223bfc70507c219cc6b78d811b660a0404182930462065411b8d608e0b0f8411281b50156364c382877f1b3a1adc6b391d7086a22146bd85d1189628cc10682051b3636341e38b9900ba24848f38c49199f0afc581c64123e1221614885c48eff1c141f082251b2617d421c92c48e0b08940da807900a6363c0ca8d8b1b3a0a1405886d10daa1f243d486e50e0e1d243be91d70efe48f43828d7a8eff363c6ce8195036a359c3bf85031b2d0f861f084250856109c6678dc91b8a484488784a704fa36c21fbc2c71a050f8611281b51a020f841fb8a3507f3082490143f7844a34041f08d47015619cc1fb91bb1af50fde8878d91036a354a1f0cd01036a01e4029867307c248f49478d5b032a02c436987b70dba221495a8b0d07ee0b841fc48859a020f8491e81b51ab6055c58143e187be34046a78885036a01e4029867307c2351c6b58d5b0cd208240418571214e1bf411b922a87c334046a7807900a602c436987b70dba1b3c3e38715110a06d433983e1256a313c586830f055608246b98d7487c333e40418d011a9e01e402980b10d9e1f1c36088851b92) (ReplayFast.packedGroup 6 0x1a3a13ec721035b1eb438841718be2099a0b0c03d02c104c638586e8814f0d14343833c811b3fac1638f3480c71a4c001400580824452001c003000a0a0403191b122d5018e8c480f1029e06b2006c077019a090c019808c800b34c469b80a70006089415391b100060014340923d00c608940d681390552066402a827d010219cc8d68171031e039406b806f02621b7c3d486d507920032154d2570005003603e800c835b09f4340806b241a02d40d642a781e2052c35d916a854b09b414dc0d90569001605380032312188c3168cd5003e00148b542938ce6434a140c0011949029e0538d3084fb00fc04086810ce621120d6c18f2359029e0019189014d04be0ec90a4800b068c2554003800a48f40018d8324c1000e6988d37000a089400180df25260b840d6812e844306dc0f54191836e07a2001c0050cfa089491e81911a520b840d68003044201bc22085230a120e8c06081fe844319f405a80b919ad06b633f8673007e00f48f1804323de10844b9897907b625ba058c0b10daa1ea43be84fe8323360c002c0051a15058e02190be800b0014698405b8c921afa015c04100dd002e570831716f1002626b84d10d7d001669b800b000a069c0534005800a0022005cd3700b64acc002c005001600ac11280d7007a18ac3118163237a165a015c123016e1a040c582251a8e350c26a9239005647bc01f919a82c7351c6a184d50cd1048e04186810cfe19cc8d9823080b70014005829b0012089402d807f01ae1104063405b9a4e001494c805a8017001409182931a9619fc3408083052619cc1188235037209bc11280d70015048e0918d36825f0f2403741239a4e4ac4004405b80ae065403c86810cfe19cc1358d2905c206cc6958123197a08ec0668a6104420f743594009800a0894097803d0012135402d8dab02c30524906412f8d0219fc1358d2905c234ac8e481238ce6297c11d8cbc80571a0433e833f02c5003669d84270162035469540059a1634c469b81ad001a030405d862b0c4619cc0b08005046a008c091827d0055048e339800d018202ec00282350046007c00a8231046e493491d821d0c4605840d680790322030c30d862b0cfa19fc316812f083e0a9c2cb856907520f1433084990502048c67b82c71ade2bd435341238d02062c18b89e102b247bc0b1873102450a066e88cd31bba0fec886400582c206b4339928505c20014152427d854e165c8604161801a069c0d680b5018202ec340867d0ce60894001823502c20d0415a40039a52350c26a8db7000508960008c94801b000433f8673001a020c9268287046a00540d682251a2e346c6498d0f1a4632e406e80c72546089c153828106a2347c20f8d2107f61a542ba8bf2844b06b4339800d01060a1c11a8015000208946538d4701ba031c9518281252219a2112c079035a19cc0068083050e08c411b924d24760654113822504f90a9e06e801523790a0606e83a100dd09f6000812f1951089e0708435018d089600680830ce60a1c11a801501ba031c1cf806e825f000465b842f193a015c097416181ba05820dac0e1230906b60068443050e18120b0c015240904be0008c9d19563264646828100660fec06780aba492023a006c00d1a62029e9578d2680b7135494b82c71ae900be188896a8057000464e82c71921003669481ad1a62129c9308d47001a0b2492f400d85c2129c33985d123922c2a001c0031bb100162e88b26800736dc6a34001a21e00140558673001a02040b8801f23b6000c0008d46804f1ea436c4001800204bc1548d288007000c002400d800a02ac33991bb000a02ac3398609044d0016698910f000204bc002800d247a089c8c48225000a003491e82270ce60204055817101e2039402d80a7231246bc02980271b92340c6748d7f027601ec0159281016100ae02986ac804f0014006923d044e19cc04080ab02e203c4072805b014e46248d7805300fa009c01780b0804f0004097923d02c2014c36987b70dba009c2e881b4804f1b4c3db86dd00a60f7a006c00500b6353c0069189069e016c0028d4f001a462413e80051a9e016c0068027005600be2178d46805748b411b807d0ce60204055817101e246b40b980a72312014c05886cf0f8e1b24360802f054e00ac67d8cdb011a04ec660805f04a2484a153c07d00a602c436787c70e2a08dc153402f99fe0b1c6b34027a3120f84152400d8002348c1138d131a36343c03e842f004e066400684a719e9009e068800100a602c436787c70d821c541a4820901a2020c3398027003e4712013c0830002014c1f2927100be3434013802f037200941a98d1887cb02ac95343dfa51633ca0dad28b19bd05860da8d06800b110c94d844300b605848c48005069f066467b400580b6110c0b08081231202ac053867302e203c4302829301ca4a64029834f1ac633ec66d8d6d00f604ec09886df0f521b5400280b0869f110c300844300b605848c480a70c0a0a4c94c928300f606cc8bf83f7000b016c000812f0d0219f41ee800482c34a640008d1b1a1e05842538349858e33d20b0c00107b234440d9807d1a2603440068d1f24de4a92031d26524ee35ea02dc001025e06b40318d472462018c02d82871af9018e0d680ab0cfe05841a4923d0512018c1ef8227088e02141f783f1234e4ab21a4d10f035a)) (q (ReplayFast.packedGroup 6 0x365e7d0850f1f45364e32386989b2341141d890549b1f0a1c1594d8d8b4e2eca6c5c5a10b362eb26c4d2230f713616271836b21f1360e851865686bf11e4252835f0c6d360629485529afb0fec1fa8e749af72c548474d798d3e193c1698424908b2114764842f1d89211621388449aeb012c0934d7388ce42aa088c6fb0d6500e601c81109adf020c14880c69adb039c0768e709ad703f48b4441986a6012420c80a50bde0e62361c34b0cd21b0a6b3c48915391e1e02a91a48dcf064c3c386e702b9358e02780249ac3135c2f685ef015109ce13981b10472088a6adc0c5017207ec00a806e9a5310ec6944cf783420bbc67b4d578bae0c2c10e82f2856f036405242b1856e02dc15845f9a2521d0227dc4fb0bf21a5a6a9c317211e425c8a04d4f813e063a3e6c7cd068d352e22290d48f9b1f342914d498a4e153a6a1c6cf0f1534ee350868e825703c40b441258256004c0924d378b6a1ce269ac365091934c624c86310acd34be14883249a571a8416884249a530d6c1d44d278a46147c1a387cd06810e6e39287a087230e4400b839a9a4b036c0524d238e0e0afa690c6e90d65347e27b84e10a2534762f08cc49a370c3c1734d198706127a68bc6a30a35344e18882cc9a231abc36e85da9a1f11cc24d4d0d8712135a685c7351a0f44a41604d0586160bd2681c365093134061c1911e99ff14f40124cfd89ee137267dc7730ec2123a67cc6410cb133de148832299eb1eec32c4cf3823e1272675c53d0a76009265ec4ed197933a617f868e996b138c65a4cdf9a7e0cb266dc11b0935335e086817c99a71b743574ccb8cf6182c32c4cc7962a19523bac6d50ee9331603e807b196d330658a8658997b01e403b817a99731dcc3de8658996f14a42ed4cb588ce137a657c29105de4852655c01303c932a68b08305018e01fc0c54ca78092028a652c501256e0d54211419d809607aa0cdc19b032632920cdc19d1e4a066c7b4419d833206540ce8f26994b065c0ca8f36994718ec0f54c9f807a028a64ec19f01ee05a264cc5f10841325605c80b70c09324e06e8c918086435a647c19f231d164605a82b28b1b16342c88636991b150c31b4bf385160c92585c0c1026d0d761af835d0c6d0236046903695ef10d41d44af588e612623cdc25f0f352ba6398877309b1297e183826c93ef119c26c4979834a0c92490c0e1056922161e183a8908b10ac76347dba1ea0b0a3ebc0b506391f5619c868e8fa703bc0a38120834f069c09b47d181c2117a19bc3370d1d1f3e18d80c68f9b0a2c0d481b48f8f06a43e347c988e61cba3e3c29921cd1efe01181ea8f6f0afc38e873f06551ed687981ea8f6748043d7d0ff0d25098e13182610d1d1eb6011839488971c4c22546078532181a088c48902211eae88c81e4804f009c34947a98d3e0b6a3d1c443218d1e76355871a8f37105c0524269832603b4900426584d21a34132479786a60f0c1cb4791a1ee154a3c7c0db082a02923c4c353072d1e1e36b920086b319ec388832c86af0d641ab86368f030a64192477f8e4e1c6a055c07701551bf602b86fc8d3719ac34d477d8c8a48823bbc5df21d91db603b91ea8ed70a7490347658cd642623adc63922091d66025910a8eab19cc88b475180ee349237cc27b0df11d3e33891fa8e9319c49134747809607923a2c66b229d017e029805e80c3014c03045dd8cda17722edc66d0bb5175e33685d68bab19b42ea44dd8cde137226cc66f09b1057603c815c811f01dc047422380f6088a0afc07902bd07de02b81f68d2f19ac34b42e38ce20b8a26fc66f09bd136e33784da8e7719bc84e42e98ce20ba2173c67105cd0b9633882e48d3319ac34c469d8cd61a7239cc63921dd1cc63df87b28e571efc39547258f7e1e3a358c7cf0d611bb63e786ec8d231edc34847158f6e1daa37ac7b70de91c4e3e3927a8e231d1c3a2470b8e8e1ce2383c7470e491c163a387128e071d1c38146f38e8e1bca37dc7890f0d1bc63c487768dd31e243b246e58f121d4236fc7890de11b763d687a28db31eb43cd46d58f5a1d3a369c7ad0f211aae3ed86aa8da31f6c3ce46cf8fb61e5a238c73b08e11b0639d87aa8d771cec3c046a98f521aa235ac7a90ed919a63e486688cf71f5c33d46b38faa19ea358c7cd0cf51abe3e9867a8d5b1f4433d46178f6a185a355c7af0c2d11c63ad84708d531d64238400f8d6a003a353c6b1001d1a4e357800e8d231aac00746698d52003a333c0d723251996326915e8cc7193c8b1466181064482304c6390ccd171631c90e28aeb012c889456f81be42ea054c07f0151029603f80a48ad318ec2b443ed810a0fb211ac083046908be041822e8463020c1184233810608ca17ac67305e915b631c8660893718f424d40a380fe028a050c07f0141159e31d85668ad718ec2b745038c7615aa26bc63b0ad9127e31e849e893318f424c449d8c7a1272268c6390cc9109631c866285f719cc17d42f78ce60bda179c67305e50fe6040909282d702040b54169810205a20b7c08102dd018e1eb80628527020c14943f7828e493a1f8c04121b10fbe06f90de87cf000465b43e5800232ba1f0c00119550f7e0008ca88743000465143518002327a1a7c00119390d260008c98868b0004648433f8002323a19ec00119190b260008c928553000465a42a78bda) (q (ReplayFast.packedGroup 6 0xc1c6a7517f9c12082c7055171841a08547bd516385fa0d0a8b0c209040a3f1a8a7c5ef0ad5426634590988dfb09d437e514b832606548a551318c6218d40e4512185fe0bd288fc03d01ae01b287dd0fb07513e3622183a89f033e341048f80a22f070c0fc511586021a3a889c47906c618da885c015024117f6111870f0d8217f2882c38f0096135a881c3070316063c0789168a1f31abc36e85d4918b43e4462810b136943e6084810d12211dbe3dd878d0a9905ee3b7817aa1eb19cc17e868ea1df17ac20250ed8d46440a873c03f00e112461b58767092218542a98ecb05811d9e3b390e38e0e0b0a86fc36b21b314a42a650938c1e424a86bcd470532180a86ac68d0316062402280a49d5314e4754509d8bd6022c81fc6af0daa102a7adc4e109ee13627abc3070be2027c1354f4386ea0e1c0124f2386220cb2771c4650d7d212e0fa8ff085671a8439c408d90960acc3fe80bd01760c9c05e801b03f202fc04280831176023418b900f115e18142e8903e9dbf032c01480aa848309044254ea98b62159a743c64b0a5e1afa43ec4e9062e21f241ac2431d51203635086628223044428942418ffa0acc41a8819101a222405e807f0106006c04084e702b219c47ad8e871e46090433d870b05ca0b1c0fc8f569dbb11542914ed78dd2123242fc7bb0fcf1c7416042b3907e1ff43f388b70566212c42f88349d1b0b0438387c50cb1217e76b80bd003607e419d830310be22862f7863b0d1d217e199885f060601fc041801b1142067476e826c90bf01fc0408187101a2026746885f05c2202276ec81d0c8a177c45781d90a5220742d490a49daf0c0c768c07f010609ac13285ef1da93b3e2a78ecb8da61c82742c10905810ace159884a8ecb0c5c3b248098102202442f42b3903242741594e838cb2370e3dd88598e3a0afa159c2370022006c1598dc31d0a079442c42b3817a08dc059807f0106020474188131ea6090c1598f589d0b01fc040823f04723a12764c5290a9d3a360418f431d1a05d476e4e8d80fe020c746483f817a02ec042832700051f9e3f38819860a3722400c3db0ba91ffe1ed84d88fe312c43f6c467091d1fae081818c8fcf0b443f380190022048468747e785a21fac3f38109021a1fb23f3c7e702161ffa3f5c7f10fd613c427188008fe300641688011024202f400d81f90ffa206416880b3002201ac3f847eb80320b440088121017a006c0fc80b300d61ff43f587fb0fe33b6c6f58ecd058e082477183331dbd1fae00c82d100220484059806b0ffa1fc43f582c10e461ba4766883f08ce123c09f8dea8fe30064168801102421ff405e801b03f20b443f880b3002201ac3fe80bd0176020c04083271d923b2c7684ec981023b5c1638ecf1d913b5e6f9813f1e293b3e0ac8ed69d973b3c1708eca8fe302043f882c102b21c6c7658ed723f20b1c17250d389d61ab285fc3db0bb5424e2478f2185823a06383876690b301fc04180811d023d4c11d8f5490270044407c01b03c9202684982c71e411ff605e80bb10b21ff44098809064e203a7f5c02900bd203e00c80bb026e3e3c1688feb101d20264098859109602ec05e831d101142ee15a82649013202484ec80d02b222227f5c14710bd204e4258feb1025424e0408f409fd71ff442590930d423faa84ccca304d9424e05d8019026e3e8c3fe88b69fd70c5c45e4fa385a2371a7a3c6af0da615327a1c08301023d0a792c26b017a02cc15a4ed580223a4600d81ea9b9b3da432b4db38ce21ac243ec6711b65200e4018f468ffb02ec42c884b017a37343fe8801064e3b2442fc07f1012200e77181751d211ff605d8dcd1a1e216442580bd10060c743fe8813861a217a3fec12d0ffa0564404c0811e8d1ff632286710ffe1ff423384e3061a0b3439487330f621ac484585c91011200e05d8dcd1a1e2164425812d017a200c351851f09ea0c9c43e864510260c5c8ac8ec5a2621f7a43ec08102b23b1443e83171e8d3b160ac84e708ce136c3bc870b0e9222ea439cf690599200e6e688591096343c040880302b23b14439810d1da93b160ac8d0f025a3c9418b8ec510f9200e322867110061ffc2708467095e423c3dd871d0ebe1ec435882bf091a14942ef854703960d9426b88049ed31af43e24f3787e20d1a792c64502b20b9489887349d8b02042578f4e9b9b040c425812d1e4a2164425812d1d8a05646e6485f862e217a6e6c0bb003204dc0a38dcc9e6b118420f4ec582063b1418b88129e4f13dc26d4f259d8a3b2618b88929b9b02047a2485b805201848e7875090b3212c00c80bb026e04b403f80811b9a216c76488590d0e062a764c0bb017a01fc040831d1d8f0c140c54ec58c8a0b043bf82cc90b3216473ac305068139c603f80811bbb1a340c5485990b2191403f8081061a0b3439481871bb31c746ebc10305813746322830d2295216e00c80bb026e373442580bd1b921a1c1838305063a216a6e6c07f0102051c0c3485b8106371c42d8837061a403c10f88b09b9301fc040818a9b8f193c2124dc58e621f7a6e1c2371b8302f405982b29a4334842464dbb8c9e1a842124db982ea3a626cec2891b3936de33585e50bee45c26d9c5e5043e1f2c8fc82e29b631a0c33e8daf838a071c31b4dab8c6e071c8834d9d836e07ea6cdcd25060e028a442c3531109) (ReplayFast.packedGroup 6 0x138c91e535fa6be312c56593658cde4d8e2f4936183ba42da9afc4e309d230d29aec4e309d226f288ac67322294d6e27184ef17b94d662f286b2a6af1f8c9aac5f70c8e1a5a9a9c4671a4133d63d88cf4a6a3138c27784e917a54d3e27184e918754d360ab82f6a6970774982534982d60c9417b534783a628a29a2c21d196d4d0e7908494a68307644f94cd5802a335299fc1d314554cf632586aa99ff15ac2b4838d19fd4cee0ec89e6a67316a451753378c661d5299ac5290cda192415f87210e361b4c35584811b014cce0ee8dc39b86423a998c1dd1d054cbe32c87bb0f1a1c746c0848b0589437e2d390dea61b190c986532d83ba0afa995c4891b014ca635786dd26494c9e0ee82c4a647178499153258a5e17dc2ea4beb97d617a42f38a8a97d72af42f58beaa64717942f18a88a64312bc98fc10d26294c7602380a2a6370c441ac50e3a1c61e5298cc29d04cd4c5e2579315a1263a32989c31125614c462f185e117dd455e8ab8654a61f072c15f530d8b36195a985c7230e0e1ba433d861309254c2623392aaa60f0bcc0d0816aa60b19b429485e1260743dc2a750f98cda14a42f090f8a60314e497fc6510c6d4bf6920889e99d319cc6744a458b5a168452252fba53a196297cc5a7133d4bde95b843308454bd69798ba1097e249a979c4b9097a23fa978c0c3064933ce1c58cf2a5df0c0c69d52ed8f421c9486c52eb862249e2974d1bd0ad54b9e1438234a5cb007c0108235018a4ada962c0c101864b12971c0df00dd4b860108017024d4b7e18582ca88af115c06352dd82160b0296dc6390d3e1a3a96cc479004907ce08581f2996f178465b52d78b52295296ac64906221a62969c10302ae06321b1c363256d4aae336852f0c861ec4955513da27a0b8a968c67122754b3e24992cd8dd21e4a581cb0305814b2e95b836306aa159a0e3c1c7037215a2962c23500464ada65cc641095e32e494d5273a4e61f7a961c4af09662e8a960c4af257f12cc5d2479d8f3a0b0295ec37f1d514aee0cf92b581ee05aa959c1cb06ca135a958c71f05814abe335926aa5571eec32b52a98f76196a89bd13709251b862d786e0a54f1c6c15f52a58bee2eca951c5f718b94a862fb8c22a53f043408588cca53b46cc3dd529b88ce3d6a94cc02505764a5e23d8636a527119c65a913709194a4627b8d888bf30b042fc832ea51f14a4097c5a9025d4a3662d8c65109628fa6c8cd911c8d4a2e2f08b5ea50f005c0f552858c321a3a941c2af04dd34ee31c8d3aa5030ba489e82be8bbb14bc2fb85dca4ff0e04211527d821a49ee42f908e8fc31b743f08698a4f3337c8475277871a49d60f184d6a4e71ef48a8527193be0434616526f83960b12935c6b10f764542688c66d1a2149a6187874ea4cb12b425789a0a4c712b42578baea4c312b42578bbaa4bf193c31b525d8ca216fa3b3c7670929495e0df828f046949560868ee8a4a303c4094524d837207aa925c5e113a1350669e850f1a8149262f08c1ca48319b42f085291a2148f6335864119812c5658a865aa2e319b4660509d89e642726a9c6491aa51df6338877c8eef17b43bb46f58b361bd284cc68921313e068b88f809097168c425520b8bc2482a8f3c03323cd1fc627187f0a1bf178486f4d8d8b363632373c0ed0dcd33f62708cfca477052c169476d80521db2870c4e121c148e60e081fca46b068c0b54d818bc236026cdc3110e8932c606d8d9a991f03dc647479b81b61e6a3a8c0cb0ea100060008cb0a3ab01e403e91d4a46719cc0b780212356030c95b81a1000548c60d18962a45f1a7c6e3522b85a236ea41fc673107d331603c807b05d1206e4568cc50cda177c41986af00ee01ec0d6824903a6206a662c66d0bbe17bc44f8cd3198948a61778342a44f16bc2b652238b3e07542f48d4885130a240ff5221803e004c0f5521d803e478e17d91e305e5486607780130042343c1cb5215836e07f2909c1a90a11483e0258128a41b414483185d12021482e1b78d80a40f481463985e717e948162f185e117d9230646188c10966232a6dccdb91e9d362e499890d06de24524cecb8f021a26725d5cbaf1b162eaa64fc0d7193d07a60dc81e88257068c09540cf819e10ac055515b89ce456a901c63706ae463e2a080249f1b0c9c19282fd220d16162c28f8c8cc306fc330496381fe45a24a8c0f723a1250e4a181d303b2258a4a1c94303ba2542301c0ef231d180630080c50c051dbe2f3854c8deb190c293876f0cad077e36686f503bd47fe27184670919425e34b90970cb11bf60d786fca3fb040c68751fb831e05aa8f7c69f0a45039e0739200a3db0c040c451eb8c6212728f3c243011d1b8629c85668d7713fc35d86e08fab0cec3ea51e5843e422a8f1c30102d5477e351851ea3bb17a40ee82c523b73b2c2aa4d899b1245428ecc243214d1bf610186fca3af47c416046c58d8a0d42031c06307bd472627187eca38b14a42f0854e9c7714e42b44e2b9c7638aa8dec5c10b7e14e426b51bb8a4e15328d9c71d058946c63208696a35f17c404f8422a35b0c3c8ac4da5832636928d3c1d9057d37f642f865a9bbf37ac6ef81751bf946960ee85e90aa9468e270869aa343042c24a519b8f3a0afa8ccc203040a38e28c9cecb057d461e1888745230b0cac8c1c7110fc938ee1018e3a9a9f))))) (q (q (q (ReplayFast.packedGroup 6 0x2e9261dc60120c6504495184671875212e2b481cb0992212c91bc651246d212e322884b27ee500e42c87dc909728bc4258c24a7ef309c9508698a7d317b400b809b071a241262fcccb18be4fcc7438c649487500ca03941506fe16642df808106f219440b393e908ca0dfc1b284c927ee4f546658c2d27fa4fe452184ad177d290e5218ab9281f074c85b53f9a7fa34829fbc08106f219440b393e906fe13249fb92c127f2502e60b84b9172d4fe69fc8ccea7f7305c25e8918a7ef11941b2940f0cb61eec38e8c2f057e4fdc91e93fb15394fe69fc84b9281550562f6830109ae504e92281e505720bca622cc5118922ab46db8c44a8234b04a07c65b0f761d7c24684e9281b138c61b5403a8060bbc1bc808106fe16fc328816727d2158c9ec858b2261502e50981d314e9502632282caa807500ca03c081280b14f429d93d8a807500418c8165010217b426b81e50046241404a80c7074e0e7c2df54018d4a4e4a9ffc6330a7a2fa29fec4e909c630e29fdc5e5267d4fe651381d315294fde9b881d3144a138451353ed86020bd49f682b927b14fd609391eca7e730e42338c14a7e330e460a84e309254fbe19688590e7d44b605d912c9e6b01fc04280b3017e3cd29f6c08127c54a4e2719292a7d74eec17953e98c76480a9f3c081017602f419293e2a7cb020400d8be8a4bb497431b508589ee17dc1ed9084a7c70bd417b808327754f86040808305ed4f6618093bb004a4f2e0b38be89f3f3e7c2878f9aa7770ae415d8024a5ef020403f818ca1df13846264ccb8cde19b46244bf98f8a332a482d2f7084123ee21080db08c108be143822e91671f2c89a909e91270f6c7ad48678c7619cc15c853d0c6d132643386d5099121c643885e30bca2a42438cacb0bd62fe236acc870bca2b3a264c867099223ec57a838917ba1b5444993cb18a11b56337838307120d9435786d5116643bc482838910e24f2a877cbff15a22f0c1ed844921dd22ce45993cb191123ee47d8af507122f74627866d0d5e1b541c1838906ca2ff4482c3db080a11245e048fda286241247dc7eb1896138435687bd15ea0e0c480908e90cf2bd41c4886710d34eec2f185e51519219e57a84c911f621a447e886707064f649efc44917354f66335886709d60d94180903f010e062c04093cb1899219e1c48bdb10ce4f2a47ec3011eb60f6c1c4886d27962fea434c8fb15ea0e242648bd707060d9433583010cf61c1c43488fd207e021c6eb818e91fb11245dc4869871221a49e58bf691f72bd41c1838909924f6447d8bd911fa13ac91e53dda286248a47ec4bd0972450c47e53db8a5e17dc6ab8d9291f713841808f5b07b648f425e84b9228623ea9ecc6410cd62f5c35687bd0cb2240625e84b9228624029ebcc470bca2aaa9eacc850bca2b329e9d3d30bc6179454753d3959217ac5fb534d843a4d329e8d3bb0bc62f629e3c465278d4f3e1ed9190899331ac2648c36a7870afc0e98a3089932bd463184c906024f0a9e5c38f07060dec31d867308e6343c08b93cb0c9e009415c8636a79714f429c90faa7870e249e6866b0ce62f949e18c6907b6139469d86a10d5e157c36e932518ba19342b653378ace4cdc2b544c9a79a13241b2838907064f343358be5174a0f6c9e553c3956e2f9427293c2a79b179455b529d88ca1262264d3cf0c8217b49e6866b0f761ee43cf86b1212a132429c929c89934a8c62e91b109924c929e7c66b279e13945f253cf8cf64abc24c87070b3218c424f850324df040c93753cd8cae166469853cb89ca1abc91e92af0daa4f261dc8404a25b03040d4912ca57b17b495e53938c7617b488a5185a5aa0c448c24f5b89c219b43e591350d5e1b7427b8cfd1eb6055c30a860f0bb61a6c10e9392a78f375c24e53c582ae137a9e1c66d0bca19ec3888c6b1e462d8a3f5c66b0cde312a0d6c6ad0d5e44a40d682c30492021c3f553c194a64efe0e982bea6a719bc9a953bd89d2138460252038ce6009415c9202a7772fd42f58ac6a7730e2424c53b786aa0faa9dacc730b4e2ee29d9cc730bd22b1a9d8d13b0c163a329d7c38915e94a761c485ed1a1a159c0e58599199d3a0e94e865a97af13ac2708bd698ab2ad462a81dd1d06126c397811b174612fc49453ad8236127a9d5cacb0bd231da681cd030aa54ea668386eea74f13ac66053a589da05e29c7c1dd271d4e8e27584e117a94e860378152a73f07740ec89eaa73b13dc9aa539b89ee366a4f8c1dd03b227c20a1c05d02852fa688382f5052208ba5eecbe909c213ac5ee4be997d2139461d4fed9fda0824722539997be139461953978b4e27fa4f4c1dd13d14e564c384e11311376632c849d1bb21eea9c9c30b05ed4e460978a30a71f1ab49c6d1290e4a0b0c9bd8552a71712641b28d82a713428c32a49f38c8a04bc4f95387809a0e529c2c5a721494e0e1b2810326fd4e060e98a3aa6ff438c6c0537d8ca2480a9bdc36502061272286c31125d6143419691830e894de6081849aa6ef13dc3b987df19fa34168ac81571a094dd615090b8a6e7302c2728bd0a6e32a4c2708a9493674dc427084e713654dc660084ed13611ae635c8656a6df0c443db4d838bc2360c86c5191a64a46449aa536d85421eda76bd0d91dae1e4a4f2c1dd03b227929aec4f126b94dae27184ef17a94da687b90d8a6cf) (ReplayFast.packedGroup 6 0x243268539060217b49f492bd071a15a42b38f3502ca0de49ec9413036e1e042cb450f89924ef43f5850f10d21afa287c4c9071a055c28793bd0c261b549eb84f718762dd4425450fa77a1fac35986f1184e311c61d8c8688d7002423588690a1e19b42d78409099205cc16f810f0cf61c1c5d380790a6a2b3c9df8a588a6b19b443486b10fba2f14336867b0e0e44ec5da8a8d155620c432484670a692ed615f8be103a6119c27b90ab143d2e9e33688690d661bc45d38bb5185d2e9e33686b30de219ec38386b10fba16bc5e28ba718762f869df8a34978b4a8496a8b50976b2ff48bc8c4e8f57441c69782f488d700249c9865f0b6a17b479a850f0b5e1024264830127d21eac0ab846b0c660ae40f284d706f24eea3d5d3e900124e4c32f85b50bda3cd4264830127fe1eac26b837927da4eec180910717d20a4400f8979224a4e849fa446b88d62e7633c86130daa4f5c2f28c3b09ee2b14378935688d719b45ce84e90d661bc42358acf174f13a461d8aaa88d70ac45d38b7914b211ac5e04ba78cda13a43e586d10d661bc42fd8c3b18852e765218a9d185e19b43e586d10bf6308a521c4e1180d143e2878869081213243f5810f0d7f1ac464387dd0d7e212e6cd8b728a1f102426480092726197c61385b50a1d1afe27b8c468a1f0ac45638b7314a22ee4235c2a1095a4072204cc6b0a1e2ed420480090cd6318c521846b0cf61f2c38386d106022ed4425864d0d7e4ffc559d30f0ad1290e3358bb5001216bc23587cb0da2212e61b8be518ba0f6c992446b899211ac609450f98d610241c693e9001210242878c630cda0c042f693cd0d621f749ff85af0f564a8c26b837927da0c2c6c98c5c871b17b4180933706fe0e3479a884a91370a848c344098012132479384090d424e4c5da810f1136304c0ab8c370d661bc43508467213e3a1c5f089298c9e489a44dc6a11e4e30447d189291133042c89d488d8d0a1ce235fc6850ad91026287840918c63c9c9e686b30de21ac43ee8157186e31ac5b18467196a19248e392d48a1f503420444958d621f7434b448d87462e4a235c4ef17c9076e21e83ec8063042c3f84009891a00240188c4d19964f4c264810f0d661b940ed846708d6125435f888d07b642ac2878405091244ea446d3d30d5a44a454793bf14411afe264810f27a60e8c62f4495a7a61ab489493c1159111ae0ed84c9021e332c9e986b30dd2119c24781030de231a42358c8883b713246164031891a00c4264810f27a2076c24a84af01124f445548bf90e0e1afc15f488b8d0a15aa35fc1d3146514de0dc822e892b132460341db9e4e2a8c3569129278500c62468009092a076c257866f0992043c0188d7a88d7055c8f641f38a72140a018c66f0061076e6318bb508ce19bc264810f0f962f94322888b03b60e8c55941db8cde1acc3788467213e01e435691290f961c9c0b982df03e61b9c35f82bf22760b3c29b81db00ae11aa445c52f0d5517ee6db85f70a5e355a29ac66f0d5a44a415f80370d661bc435f853708d5125624a840909922f2c337810f0bf60f6c29a8aa10d5a44a415f81d3145d17ee3378a9b0d5a44a499f82be8a6b0c047ad449589922f32235c66f21561cc484f81970a6a03a40ae44098992304a087d351178900262468008811319b46bd40318bbe191444c400989920c04521935100621fac180840927a61acc33d87cb0dca1ba437d87070da200245ce8c49111622345568bdb18a212b41b384491a42125481f8511080a1854234846b021e022421684f9057e073c11f86910bae17ec8f040098f96425435986f11912002444d8b8b895a498244dcbc3251a2eea004cbf717fe3d6c32484f70012173434b44098fd612bc20485df10e24f44320889988ce19643dd871d0ebe1ec415f91ff0a4a4aca204c4af182900c618084c9148605cc5da93510fd60b7c35986e50dd21bc45c58be7174e31b444d889927e630e4632923706ce192485586bf07b610249f881970a6e14d4018810702bb05748e6869297171fac95f93511af5290e3f58bc514862f2c6148c0b1716302432084b9198130a65e58c288f0b1e1432c4c299852305425c8d23172d30a66148bcf112630c260ac7eb1af52f2e5e585eb0bc62a6a5e5cbcb0bca2a0a521cbc50fd62f1c60a8c17171a30046088a4307b6191466086b3255e1b941d993c8a51b0f6c94d526186ce4d4a39dc4670e7548de5f393f31872427c6324c89987632d45ff83db191145e6233909ea233005401183929e4f19bc3368c34978b3c9c27584e117893c9e5e384e51801348e91e84b916fa2e2c4498b9099530f6c65c47eb8cda1faa622cd2317f130ee2338f26976b2ed42f185e5150d2ed65f185eb1569290e5e385e31821212e18093ff0bda159c2b4837922324f62309cc270bca2a72246c301091a4ffc2f6861306fe135c3d5809b00960632309c5ed060212349ff93e90f56135ca0083790ad216fc9f493ed06360c641d38ca8891b17b4a0093e9280e290c2b385690602504c8bc8319246e0c2c1bf8365099212349ea8ccb185a4ff462f8c4508ce4fe42569261176a29fc6db8bc2891b17b4a0093e9280e290c2b385690602504c8bc8319246e4e4c19a830b06fe0d944258645187612bc27486590f761d7c8ff848d27ae184c6604c3ba51a30ec9fbca410b5a)) (q (ReplayFast.packedGroup 6 0x429c0048e871af52a9e23387bb0f721dc484a8d0509b52236853888d1552312c0ee8ccf0b5228ca446c301180a18f423987eb00123a1c8a190a70bae45e43208d0311b642cc3dd87b90f3e42549ed8aa70ca22fa40b28137111945e63f58aaf0c8a340a602d0a70a2219048bc84af143a30128bcd0a70a2245e49de8aa90bd248f28bcd0a70a2219042f08529025e2894274923c9a0714a46814c05980a14a40978a249a0707742f4919b08ca077415f87210da6340a85ad1931b01429e85384e10cde044456486ad13e242d2892c365093d429e0888c4c9eb717844f44e718b522962288ccf50fd614447ad935f0bc219ec35787070da639c47408aae9eb714445508c2b26724d2a67accf51eb5428e99a90b699eb0444634811119ea2b327d1c6490e6133d667a8111159213a46659360956707745594ac98bd217845644f5b80123cd60888c789d0317a40ee932726563112738c4af09d2311435893530a964aa26abd2ed1aad09e625e891481ab035413c90a699eb04446164c3d8b3616a451e4bdd89c6486a5c5c64519e92da69978485090e4dfa518cd8109120b1250ec5e90bc22a6a4f4c65521463b2244cce810925224e1b7836b170d21de6138a9d1726077415f87210da63b242d58a2c822304440048c570222318c0888ab70222077443b903f182521de0ee8c370bc219b427190b68d3b4d3c60b45d78602007c9e543dd943a139451843158136063a124d2a318d504460048111245609241ee8931062a30f42878c1a87bb0924004811124561a8431c8893062a30a41ee43158d4218e400490f5062a17ca1eec66d0d5a1d841ee8c1d006224ca1eec91d1132300a124c1110d4218e400487eb0d3a092444983dd277a0c545eb43dda4561ab4894876110ee175c1ee8d0f0206341a2ebc03117150f769968a9a849309242708c3913d240fa124c5290bc248ac35083dd0d5a175c124846700b509262f082488baf44a42eb90b503ba4b7446d45d78bae2a4a34ec7eb001204445b493ab18961a745654b698d4217845b483dd062a2f725b4c5e10a221ab485a8b4383ba4d024f4c1d913d1224e2ef911490ef4cb455445d783ba42d2288c4e909c2302a225c15703110c5631c91150c9e1f242398af519e615b468783770b76045c7389202822300243f58111168a0c549d1844b187e21dc63d444b86022da45b68b4311262d5a18ac00902222d143f5844b0a220c542eb48778d621f749cd45d7822200245a28fa28a230024088844b168a0c045bc8b4711262dca225c11100122d1422543dd8c9e2bd42b6836507b9112e3f58f3487bb166464441ad83ba40fa088c7eb00123a1c0888c7b16d60c5461f411180120c04743864f0fd63e8c79a8111228606b418ac4f709c20c4e35887dd1b3509269b08a9c835b13845b98a6d16a207749a585290bae19ec3578f5b0b32174438286d307ae15b41248d810d0a021c1b28420822300247438fa30fd63cd427b84e1035a24e408884b10976309c3e48bb8835b1fac0048e871f463cd489284f709c20c4c0d688e5096204420d6c52909c2002474383010a223d6c2eb86f10ba230ec0ab81ac862713dc270831311ca2a743e48111097629f2189c4f709c20c041f986af1eb61b4c03e83dd06262bd41b281dd1b010c4e358873f122a21dc1968313062a04448a2832f09760a8c225512589c223e45b98a6d03ba1abc35686d30ec236041b28af500622d4279acaab188e077479a93dd187242da79ad03f18723cd4603503f95ea4e0c6874fa38fd6313c567869d89c24d822ebc4f709c21ac43e587dd226a1b4434e8c3b0bae0c2c9a64f3582161f6a743d3b30bca178455f41ad83ba06b26dbc4e926e136aea018d9a8fc31f846abc5290bad34be2fb8ac49a4707645e24be98ce636ac5f44c898cda4da262fc1dd234a0924382879498a3046404d818c987313a45214c2989d213846014c15a286279a5f5c66f0cda2aa25f0c1dd178b464c7644bb783ea15e222bc1470311113e2278456976b124c96690d8948f074c5234ba786ca2bd25ced14315352e2e99688e296eb0f6c2024b4fa6c229ea3b1c3db06de47fc949876302ae1b749a29106968b4c8c5f54ab38cda43dc905488d9a2a12aa418c18903161fc602281268f07159c02781e48a2319b49ac44c9887a1402204c4330a010e3689a84da801300241c682b300120e3420484c90d424e4c08785b50b5e0c0443487eb0d621f743f888310f0614445cd88931781144625685108f0730bc4498c068a23112433d87070d621e0c288888d06ce4d4c235488d985e13dc6034831984e2ee45c58c468fe32fd45fe8bd9273a2fc235fc449172514d6024818c8a1f042c79087f088d72f84555438d88d60024264838d0a6a043c29c87eb10d219ec383888d15650e3628787eb081213241c6810f0d7e30bc627886908ce3a1c64146bf8fd621a4264810f0d621f7418086bf1061212e7a185669063310c2fb92d516b11afe7ad84f707b64d546cd8b44871b143c23584090bda4fa41c680810d7e0dfc41846bf89921fac1c68157173a02044258365169e0de40b386bf0fd617b467f81cb216d2d3e27086b10d661f743788b4f185e119c9a984ad1d0e2eda5a7c4e109ee30ec9aa92a125aa2d3a425d3e90bda20c6a0285668d7f13242748c068a1f11ac28784088a6b) (ReplayFast.packedGroup 6 0x47c08b849905ae242415c910f03da413c7eb888107b63132484c365190a19cc9f28c4d26fe22040ee937d07b613945688d2f21f1175e642863d060219cc48493e50bae343c23991430206047c24c82d706ca4df49bf860103ba417c6978ad092130c0431a849919e60ddc9f393ba92030024180867325b617cc34f82df11bb2bd420985228bb70f5c2ed48db816e02d4192488191022a3a416c5290ba916762ce8c809057169c2d48a168ec34ccc563448d89ea366a16fc2df1d0e1fac24687611056321c9b38c468ec32b3c32087609057077462284e316d220a63208c4e891b30bc6138a9d0c8207744f4859b0b4e123461147619556138c66046dd980e13945e6437186220caa1afc5a9141d05761b7815c85bf0d7c16f8ac90dba0dc46168c4d26a60dbc5fd46dd8012332c5648621060219cc6168c4d09c6119c9a986b306ca0dac37486f1091e040c0c4818f02ae136c65a84f507ae1b74342841b08aa2efa36ec68f082e148216fc009060219cc96d85f300120c0433992db0bbe0b7c3f585110ec2309a16fc009060219cc96d85df0a5219b434f86290ada166428887f30dba138c23382df1dae0dac02d8a808dbb1b7455547f38b321d8e5e281dd26751d8662384e308ce20a216fc4e305bd1b760ee87f303ba19b48518b9e86bf0d7c36e83711056332c3b18bf718920dbc8ff8761168a1ab23b1c35f0dba0dc44158b45060220b43b18bfa91030754510482d955a2acc5ed482b86be30b436ec009060219cc2fdc5f325b50d7e1af85fa8c2f1a8c29145fb990a2b346168ccb15920c0462684e308ce34843578c8b06d61b742fd8bbf07463202263c1dd0c9242dc9968dab0e0e131c30b48299a420dac5a7435f80121a7c327856d0ce618e4288851f0a46128431b835f0b022bda3f9c36b21691fa667d84da8b8f0c040b2912c871b0e343e5452da3061a62295c64d0d3e457a288c69f1db90dc61b884e309ca2f3a1b8cc0909de2f6a0aec36b1711022622c8451018d00260ae80890012315a088c12d059d02260ae81110012022463a8371095e12f460d914312610dc6004811102ba022463a8abd148e370a044c15d00120dc42888635011213ac29584bd1852450c24c92f306fa2422295c08909c2144431a837102ba002429693a3110233cc322852a8a5b14b4044452b8a564eea044c5110c6a0dc40ae80090112450c3f484bd25e6343c24c87f3023e0dcc9dd408980123a1c1b8815d011212bc60e451182ba002428880090b8e3a1c33687f588e62a8a3f4c00902ba0dc43fa86411d0e45c22e3c15d001230a41b8866d02ba002418088290b8e12bc25c8a97171e179435886af0fba1b749ed83a31831171e33687e9011217942e38a968fd319b43f48aa49053308425787f58cda2b0c3f4c5e51af5171e2338cb90b8e2e2a296c15d001230a2295c3771bb114462708c3e86e3002479a815d82ba318c0ae851105760ae431a83710a5614b424d84990206046c08f836513e620a446e8025097e0dcc53c452d8a5605749998ab68a5704440ae8c6886e333d40ae8c0085bf19b49b0415d8a220aec15c863502221fa40ae82df0936126408d811f06e2240425e83730fea4eea1b8c8b11276009425d837317750b7e3f490a705be13849998aa885bf429c0048e8717f21c1c15f81dd17d635ea0aec7e919ea05742578a1d18562a6c33593bd26c1057667a87e90c8a05cc16f88db0fd6279c5548acb105a20ac54d846709ee2e2c32c852b0a5a1eec3dc875f0ee242548ff848f187645641b8810702b9279e3f5936291b713a49988a9a82bb06540ae47e98a220aec15c863513d6279c8a188db097212f424d84990206047c1b289f30fd22a1c46b49f383ba4dfa46dd143148627cc27084eb22f2236c542864118ce1f2453b49f393e6190432c87c30df62aac27b851293e714a42f089f2948714a42f0866d271e13848bc86411a05279e4f585290bc22ad42578a431542190409789e6948717843368a4326c12ad64f593331b6e2ad25f1c3a500492ad62f0808895473a0424d4a8786e600924f5ccf50a2218d40888acd0a52178433681dd271a43bc356469d89ca2f8a288c69d0a22044400489eb1e4e30d46328ab50bd211cc9b084e517c6191462a48b38cda139445949eb8d3a450c23989eb0bc219b42888c4b154623743228c6714f21f245438d0f09ca3a06081913a98cf169c25f8d8326f63a32625c1ad0d39305e8c9854e982b194431b8be98a7e463a4f5c511022231a234ec5110d3a2ad40ee8cf518ce333c2d48a3e8d3b2fa429485e119ea144434e8641025e305c60a84e313d628c62f0866d03ba1ab48948725146130562f0852927212fa629485e119ea144460a8641025e289c2f0866d1982138c5f44c17825e289a60accf50a221a72600c69d0bc214a4320812f0cda4e7c8518a268d3b17843368c1715761a7435691290e4a3a025f4cc01154607745b44b9d86ca4a72446c37709391446853888d09c22fa425e84af0a224d945ce88e28a23429c5f484af097a223427085e10a521444320812f189630542eb830127ca19cc46c863d08e6343c24c811f06ca1bd49be88e09897178433793608a23429c5f484bd111a13843378511189634168a188e6989717840ee86ad22521c941628d8102064492602d14311c52fa644684e10cde))) (q (q (ReplayFast.packedGroup 6 0x3f862f791eb09ad3f0e04f8c98905b178441649b3a6ba26ca7dec5f124ed3cd62f090d89a1b17b46864f27819a479a76bc69f0a3d31562f78c54962319ac5884b338ce62cca764d10f00053ad615c921c9a4f1a8c6934da580f23692758c04122a53ab615782ad018d3a7e27286ac9ca700fc0364dd9821a0b026dbc04d0725337e66f86568a2713b42894c118b5a29425c8d2c3172212e46084d85990a178c5fd4d7989ee1d12697c0932505344e02180709a0b01fc04284209a070c049f34cfb81ae029267ac53b06f6159a59fcb3f168213bc5a44cf389c64d4a65cc305031d32ae2338492994b04d40a94c67861a4fba632c3eb0005315629e81e10ad131460c7818b01e235d255acab516f5312e31585669893046c28f81872462126a123c21f048d30ee7ed8ebf047e404259fc4e309ca2cfa38cc3a10e320cf2614c1d7057d30660e9936c962319bc3388b10980b194494b4c018102020c8834835a00a20d47de4bf9a2d2062a5c4c08517112fae5f5900b1d6208fc7e64beb97d608e41218eac97d73a7c11d8fc297c30c3c17241ef8742000c0f7834897bb1a3c8b2818a9787087c1714bbba02e3ad41218fd28e33465c38c823b06a11e0e31981bb0f052e7e0cf80f7026d2e660d09168972f007c6554b8f8316063c0408b3301e24604026800317130d540124a7994f22bac2598afe94f312bc53c4b6987d614ec1aa84d6969f3ba479586c58276383a148c291046907be0f786c49667008c00f9169233e030c571d2b700050d861b083ec95a3391c80e82091fdd134e39987b109a60b92564c29503f52af622083a8957319246894ab5861a2cc2559c30f06592abe099814c955b0afc3bf8d12951f0c44547424b8bd6092a4fec9fd061a28424f5c9eb1c2e45847d94a7f83a6085a53cc4b915cd1f5e05b87d694eb29e42578a748f1f01243c74a7b94fe2ae42568a9e93d729ec4f54aa9a052394c1048ff293eb0c4418b89f4954b190484b4a8789d62a1a547c31715c52a1e2248516950b3fbc7eb82051c8d0b9e187914121860b9a53dc20f04063882535ce4b204208247f84a3188ee009408b849a945728c4515940a835704d40d54a43813e107a518cbc3186212b46364a2b896612bc5d449eb9fc2458471849e9857a0d5a4f3c04d024d24f618b8ad6924b2f042248bfc92031cac3ef48dd81e603d431b45c78b8e3f841068e3090ef500c96a47cf83ea44723b1c30d165d176e078818a898f112426345c78416085471044c786ce12b483b4451a4e646c21f4c5070a390c6618c87ce85bf4d6c9b9405b801207b402d86a30a463a1c22a88dd05be1fac1f493b508a212cc61588811535114653d8b9113d22e621f4c8dd07d2169c259876287d30024351852308aa20ac5f08a7c85bf07b402d8e8707d2321400486a30a3e171c27a852308aa237440c83010ce64b6c915864f082e15b40c5818f0b32055c081808906320d0c14e8451098e0b7c54d44c783ba0b0439086d30e0246941b583b5043628aa228c7eb1722279c5cc43e9801207b402d86a30a3e148c74385c709ea1154228845911ba0c041f484c70c4230b488a8c4d082e119c271818b031e2efc0ab810306d644dc26d44c7860224046168157189a119c2718bbf09b60dac3b9872513e236021f4c0090d46148c22a88dd2456193c2b6859910ee2f8453e84b511c906b620f8ca507d243c202dc1ed0012016c263872f035a24942ed8a7b097e30122edc6410bb62362492ca81097e34120d6c1ed00b6131c004872f035a4ed44408bbd097e450c49e48d988e64e2a263c05b1d0e131c563866d0a522a7446c864117ba2aaa46ccaaf0c8a2f72263c05b03da3a1c2638c270fd63a1c4f48c46898f131c46c84b313d62e6a46cc5290cda24943208c0703ba4e1452144c78602002446c8dc908aa147427a85c7098e28c40ab87ab18a2291e1ce93ba9463291c0ee93351461291e33689e7189d131e60389250a5219b42638b50924b4ce45f048d991b22492521cb33098e2e5a492cc27096e24e246cc7eb11b214a425b89251246131c47c4925896e24944f5c4e31461236660385290fd62d442638c2e91af236425984b711ad236653a84bf11b1016e743805b159a32142948ccb189a322c2638b7693d3138c9b0405b80b627ac004405b93d2002434f8e8700b62a6c5358acb0c920c4455484e30d361fce27a851e80b7002434f864f0ada14442cc87f31556119c27185290cda016c540836b191127a600489e913d7450c6bc49e980121a7c74381ed0c9e1fac2b685110b3227a44f58bb903ba361462349eb80121a7c327856d0b32077476487950e0e0b142438489191127a63f98c2693cf119c271838c92030bd46b7910691c719442cb42df896a238a0f6c009060219cc16f863d03da1a8c34789010be524ee8ed82be92030b7c0f688dd8ce6002431e83010d462374347476186a60e520f6c1ed05be00243f5893b12021d8439785290c8a19643dd89e7093611945c549e78ec2194c081811b05ae24043c6871d13ce0d941b98d8107d607748278aab07b62a324f3d0450a960b1249dc2df03da196c498c7bb0e3a24268fe82c092034ccc2ed472f86fa115439784750a461a1420d90f10a3922060ee8cce8bb7169c53e45d7843a176a0f6c90105be18f41808c850bae343c23991430206) (ReplayFast.packedGroup 6 0x2bdc20f51cf8046008415e51b78bda159a86fc38923d63432853c66d0bc613cc3584d238bc2348a84cd3891e693f9e2d390de961316a47f34afd95fa139c271897095fb25cc2788afc92eb25d458484ed12e525d627384e112e92d569ca84ed09ce2d5261ac11b1a9d2f5e17f922904d51a765eb869d18693b162f7838f24e9373613680d90145351629e81e11a1914b6187852d1565041608282c09a670c3c8538ab29a5b1a0c2914c17800a0d1a5d0d1cf0ea12e361d8932e848318843458689010601fc600826b04812dc62cd893694f71884345801b0106004403f8c012132090250ac5e7182d27669568596939306bc15f49578c8a47ca3dfc04f0f7e0e5a47fccaf04d503de6a284891a5a040c99a814d02aa23fc31d868b0c7a04344ab818f16e2272407b89d91a9e026469983530731276631d863d03ce35746aa80490f2d03de0a68b71033e03dc345818f0c72055416a8683142a0d0c53d84a713b129ee310868b049e0bcc8b44a15839618e416a868b0d120ccc25389d9195e099a4ecc63b13a612bc69c8ba114f5274e9cf93811561272607b8a150c720b5434185230a3e4cdc06d850506322e624abcd2d02064cd40a68d4511fe1a0c4e491b7021a255c4e981d92621255e31c850b095e274c0ec89569393040c0a68639021a04b44e484af24ca216439489d90c92278a4ecc63912ae0b3c0fa83a313b127260868103029a04b40aa8b8d0c8a27246e6894f059a0c2c99b4b8d8c7204b434189cd0a3e4cdc27a8ec513c52726081814d02aa043409686451b9a0b34167830b03ea4cdc4e483a317194cde341868b0c720b541a181350266285431d861d0c42148c28f80e10a0a06d47568dd3255a0a3495982f3266e45a422b8942a66f18ec31c8ead03ce16e46ae4d45a66e23fc31e933f182618ec31c8d391a8a4d061e385c09d8b0c2c762533f9a5a040c99a933b894e053299cc34305a94cde6968103266a053434191b6971b18e431e810d24ca27342598b8ca66b23fc31d86391a8a0f2c2e053338c7618e42e053318c7601040f581b903ce1a2c344917307e209aa696c63905b234b2949cead068511c62f49292801f0d34238800ea65f36fc027932483ef09d40fb4b8d971a04344cd4d399a8234e2995c415194d2e861e083c71b7d274e31d86391742274a7a3c5271e8d4c9e34192b58a0e147a4d0c6390c7a2e5408689a0991317846445263a56a1eaa66fc64519bd29ee31c863d0c7629ec0ee8c1f24c631623c4c0430f114c9631d863d0f114c8e08589b8a63312bc25b892aa59b272c25789b6974318ec31e89b5095e271a50ac6210d1630043fe48ffa59a23fc5d084b314294c46086894e928f04344a34a15a5da18ec4158a14974323fc31c8a5691ff23fc2d485ab25da2e82979c3a324352e8631c8bbe91ff4b3431d863911fe12cc63c48ff8c7618e447f92ed175d23fe96681030c761a2c31e84af096e2e8425392ed11fe26740c7917302992e865d092ed87464bb25d0c63b0d06147c5d052ed8c7618e490d52cd8c7618f49668c1d0c7218f42d48c2ca59b18f451652c388b6148a95fc21f05d14ace47192a9874617025dbc1d9199d2bb63258bb694ff2bb453f45798c9607d49df85790d9e1c6a951c30d21160cac10e9318a53b13c489d52978c7a42c2949c1dd182d0fae1ed83eb20e540b611582f88f5b00543d64fe783b2305a7dcc5ef0ad13da61d8902c9c570c5c32285a322723da48a84e1b9f7238ac70d4fb99f7208241028fce9f733ee41078fe683df1a0433f826703dd4a36011801b002a0c049f54cfb807a33ea545c3fd047e2a2a941c0471a4949de5718355000549ce2398d0f093201343e950dfa1be12cc9c452619a1e48de0268498a4230c5c1714f45809a0482222c44524213a3e7a28e8e8def090c06686f6a43b17b42b54b718d16062256ecb71062e2b728c1c23f07fa2a327f9c64b03ea3fca7a4d1831e45342627886b0997734240ba8cba9d273d240ba8e929e8b05d47a2521ba43a486c52b521da43a29242cd8a4ea44f0c5c401521d8b4616a4637521b98f2167c640520b8b5631e20efc0330486077c7934ea784123a9a8cfc02d233d48065cb8120a3db007c09051e789ca27028f0c5a912a9476e46e8120a39b43cc0ce51b7894e147a8d8c6530b81467e107805e80c348cc1644029805201828cdc0b50186117a8cbc1e71bd9463e0098021072927a6011802113d145e68628522a2e301040f581e522cb17bc2b3443381be0f4c230917308ba10cc21051619f3e3e72585c5390b5e15a2147c1bf051e07e207dd0c303fe03ec5854127807e049a3d7c05500ae0b3a0ccc2cf033201543d74c17a3e6183460b515f8d3e1ce20ccc2cb059e06649004dc59b8a45023bdc6350c5212aa27fc4ff02be46dc3bd515988ee126289bc4e70d6144b627992aea24b47e417250f98d3e15b239bc73709b543de9f180f700492ab63248aac86270c4c878ca5121df178c50f4313862628045068a05279e282a762c6491d8a1d125fbd31118ea179c5fb50d98be20ac21a5c34b00761a4a861c1c303f942d62c58884881f036c219840f0146005c1f650a7a0521cfa685cd0b05c9428e2749316a12f456489f82c0a09f0c3417250298e660b92810d0f70edd402e96a89012239401638e8671278e1aaa7f9c30d0595)) (q (ReplayFast.packedGroup 6 0xa606580289a070074681518b88e649820cfc19f2315496e8b580f10d0248cc040802115c6063c145925aa657036c99544d38ce2134a9bdc66b26351f862f087e0978b17845e24bb58bc22ed206ac42b01a93ad60df8eb4971f1a045c74c5f8bd2317a362c13d0d89340e0088d029aaf17846ab46bb89e24c82073c6bb01cd4dce0f381c8a3b3450c0b551538096454a899c14b22651046291868508350d56024835508220e5219bc0cd23b10cc61988336a6e3047c08b8be8a6db17b422a936986fe106a9b3c3d307a246ba14ac29503fd47061a991c0a6cb1cac16553638be24452892d1250f9544e63259138a6c3024c071535f823a39d61c2849c8f9b1a8c18287cd1ce94d761b984988fdb119c3f684db0897040c225535b8a7234329acc5f119d14d5e2938aeca6a716cc2e2530d88be146a564cac904020bca809c10d09e205e237ac6f506ca4c343dd90050f713b06627815913c108ee8098ec10476408a9a8cc810bee321221cc43908c11bde10186f6a69f374c7c54f2d96a604344c94e7d81f20af2710cf2d1c4239f21aed1cf06b94d360f8911ca697149c3b7476188e6343c24c804d0ec145268a482caa68b191459052d983b242da42cc1dd10b1442e25e8cf8a14b1f943888ab29f671f2456a4f319f663f4c1638f309127224c5c9836917993efe084810b1309150e7e28543224e442a3d4c6a30f513cce1bf921c9e5b021c7108f2d04863cca7ddc087047620d27bdc01f0046446467f83969ee7090c11d8fbe9eb31a8c87a4f558d0e147a59ec30d062e2cf27a9c18b008a0622793c04b008e063211fc23f1e4e08ec7a9423f9eaa08fc7ac40f581ea4b627b8c505086a14725d5c0f102d5291602280a28b3b2eac2ce85a7148916762ce8c789c17076480382c4998f12bc6634e099ee2382470582051ef5382610782031c113dc67b98e0704123dc2716c04100e1386e70d90031fbe08147374e1b9c3638b41098fba8edf0dbc3b746118c224292804c3070311401e76585509f931a1c95a4f65a07a40441708f649f8b008400b81209f83042c08489b69d67042c08489b09d5f3abc11d823f1f920ffc7e54eaf9d5e090c80383ff20113abe7df83ff1f813a867e28eb31d4208e4757533f88aa108a99bc1a322d139d63518e74a66b17c422f4d47888a351a13ec4f1021a4d0a122c24504fa0afa997c37d093d44fe2f784d69a03189c6804f3da27e1d120afcfff058e3cf2098d2110e92088c098815ea623087c90852ff8be20022956c421253b036c05052758c7a1a3a521c5f11485403620893b69f9f0c141a14fc59f8a403411f8fce9f8b090c11d8fc49b1b17c42114bab975636345df4d8f81b2093c6c75265829a0b4a90bc0b703f1358e0db8d628f2f158c3cb519f851e05b41364d5b80de356c4d04ea586a63a928bfc0e122fd198601092b68b1f163c2ca863685f7448433082faa2ff0a3490b4ff19b5e08d27c0c0d1233d3cbe1e5858b1ab60ea2794c0dd018d358e1ab8d629e3b02e40374ea787a601ca66accd500dd17f613f85fc9d4b0f0c2c24e8f860e024c0c74e7f896e12f46064e7b96be12bc5a64b259d1e3b8256ecadd061a2c9258fcb6d061a2c7a73cc311062e2b6a538c31115b9296e73c8a5b062e29c273cc311061a299273bcf931c1a04fc7944ab5951e2ad2725c13f02823b326f1c2ff1bc53886710823f047239fa710ce7b04763cba70bc4af021a262248cd29f123135f66be8f189bd337a478e83fd1cf137a61ff83f51ced268600b83a890b7032c42d499d808a04a24a3c63b0c7a26844ce85a9128d284e0268128928f251c5094d9d840236741364de59bca3f6c7f882051c9537966f2820d040e385a6f2cfb3042638826f1c2f903420bca535ca6b1bd237941058de29bd3083410a8ea494d73acc7538de88b8f171c5354e119f0245fc70847838f06079a70fc80312c1386e103820d1c39384e07e81689083386c70f88411c26386c70f88411c2944ce06f8e52a1f72c1c1868b52a16327945044e1f9c36084410982071c3d384e1058e12a10b0374021806e9f6303740394f49802a008c1cb4f3f821a44ea459c5e31165229e23992fe903b0f042b348058602372215ac80507460ad440e85a3114d2016431880505693a260e587da9b7313bc6604d05821a4a72403c5ed100d22be8479133211521b66dc8ee8902f0e0c698480787123412402c5ad10391fee7a48d9a86470e0c57a42b5916e22bc05f80bd017602cc03f801d00320044041801b0b32205c87d87390d0a1a1c350850911764d24191886d1e7e3a240fd82b50ff61ff4403814d04d643942cf83c503ca140c402486d8f9221b279fc5991d171ce435082d30eb5205e40b85990e7222ee3438dc8902f205c05f864d115e02f405d80190106006c2cc856d11761a1c284934903f21ff48728596904301fc04186850d0e09b240bc59905651fee05e80bb063a01fc04088170ff6208418888029d1301fc00c80110102062c09448bb817e02f430248af8b32457c45b48ab85fa300244bc5f121612226045840a90873a2479f81751db12106106821504263ec2404c1751d15201e03f8081030e201c45592271085201603f8081030e2014404884090db1804453886d010a22ec44b88af210a2222914c083010247ce17e82f699ff17b467f51eb9a52) (q (ReplayFast.packedGroup 6 0x174c17f8b2e8ba71a1c3f987fb01c9173603f82648b8f05640868c088b1b0cb469f915089b7043460544d9a53e246408489ba885b2c9c2f18af8881f008400b812884af178495740e586060bfc0728687060e103c6878103046e136412b82c10e361c1c8fc87c5085a136c2e3899089b70b0438387c50e3644d48a8899316ba056428f84f509b6183c8eb442d95ca4544537425786060bfc18380e5081e08dc2168a6f1a1e040c26c8b11058244ec38d909504ae2b6c2d385e71f662b4a216c30305fe0c1c0728d0f0206103c26c82c10e3647e42c6842d0b8f2d6c5bd8159151e0b92216c0e51a1e040c18182ff060e103c26c82c10e364254588913b04ae10b43e48b6b0b52179c500442d885a16a42d68b36885b4e5c5044257856a166421686870d020c0c18380e5081e2bd4687868d064631542b4837b236a095c2ba8e2d05ba229c28f81fd09ea171c506458d85fe2c441838303132244ec2c6898b064626042d689448b1b169c2f389810f92260a216c303060e03942078d0f020610b426cc58d09b217344c384e513061f249d789810b4e262a2e6c4e709e62d043e493af166a169c5ab44d98b1a2c0c26c84e7132516364c884e716b513665ad84c59052475a216c42d01ca1a1c57a90c90a4510b6072830305fe343c29c8b1102064e1489d440f95ea0d94687810308e6193c8af922f24e60f0c1a984ab157a16bc160859916e61c843698f3516d503960728f5484c3056412ac10d16c103ce62a884a81db0f1c40e40e5860e0bfc18184f501ca2d640768ad7130a23d40ac81091e2903b64c780f315c1039609c82ff162213d4006830706060954076931f01ca25ac56c8afd15ae376432484670e36425489a86ab09b21a5c2e68ade81cb142c13080e481e7043407942618ca60c5c1308b4910a2213c50184c509ce05643b480b10e9e11bc23681d7039a19a2130c317021a3cf2072c2e1130e261423384e301c909760ec893a81cb19248a08dc50fba1ccc3b8921101ca1362076c4f50d0e0954283831f2356371c570825d01da2d6c5a48317021a425a076c4e702b23d7c49e846709b60434076425d85c23e3a12ac99315ca2d745a98f2d01e7119c271815909b603b6683877281cb174c4c640b18e6e0b9202cc30705fe4e32006c687001a148a017c04f0f2d00b6170802e801b0bfc1838fc923563d3c343800d0a3d00a603c84d5085a02c2006c00d00523af4079858d00520c1c34380ed02a60554099899c8053003403c858d01e604e4183802900a6016474c8ee9081e0954130825d133a4cac7d48f871ef23e2c0728fa1036200b43618f8080b30164081933a85c30c3418b8992805303cc006802905c2383c0a48f2a85c3040c00680f3060e1a1c096814d1d3203b664f8edd22e500a609c802904d243fc07682e10296379c12a82611c5e06c470c42e19ce609541308f0903623be2076c02901da015403c82e102963ba2170c3071bce103c130932b1cc238641a58e58801b1634079830705fe0c0c11b800d1f2500a60148147029637ea014ced3029237da006c5050a0e0b548af831f1f3a00a4253808702ae21b409c8f2b029a09a437380df07de1b6c1708f790d963e1c006934e805304e40a3814b1e56383c13486db21fe1b2c363875100520fcc1d588bf1f420ff48888fa8917f446c509458d81e60c1c17f83030b1a49cc7c9458d95ea462c68786870a3e1a2c340858c8197032c7f5458d822a11cc25290c906a622fc60a858d056a3eaa45fc115063e22fc8da81c31e4122fe00d82bc81e70c1c45f918b1a1e04840788f4f117e0c1c11b80f28b1b160445340f39a1e462c09080f301de006457a84730d161a04343851f0a46141c85e81632656129486488dd0a7247041f9808904e23cac7d48e0f1d3201540c9858d1dbd22fe7aa84a705fe0c0c18f8f550a0e141445f86870a460bfc18391ab024a21b403f840f04aa036c0638f21052e3ba47a78f9d1f523e1c7d682e10ba204244784f219e563e741638f7e8b1b1a2c340842f1f5a16348644f1589ce4ea40bc48bf85fe0c0c18f82ff060e3d5428284f50d0e1a0434583031e42232445f84730932462c687810302420b0438d8707212a1f1467c8d9b1322193c8af939b11b922fe09288be9d4f037c75348bf9f3a3ba445f830f1f7d22fe4b588bf06223c52790c9c50a3e141479089bb08e612648c58d0f0206048416080f30e0e1f149ca863727361ce484789e2a737160444253958c7e193c32c89e2a64711cc86584989e434a7c48bcf212391232e46581092645232e48b810d11954e4618692b0a71f1c74945c73f061a0cb2508c1d9207d28365058a1126aa28324d1c9a3134e12b44ca40e78862039a5b0d3a9202523b69458b60917f23b44b8810b117d23b6086810911d94e36582810d12f53cf679e82c0a14b42946cd538b89ae0f0c2b44b01960237644bb5389990e178463d538596d64e0e2f08b72977b24cc2f0893896732ce41888bbca7030c445b1531f86060b52934c1cb24d139e64e88c1d263e31e258fce79163d4dfe0869312a5f34be44e8537d862e1d128dac115023a0092453c63d114d091e2f28246976f16a45db41ef8ce607ba697c3051a5d2e3e3398b8e80b7151402d41ed8a8a07b27d1c66b1f45335e2788cd699ab037466a4719a36a1c6295cc07f2571) (ReplayFast.packedGroup 6 0x135a299c04703d514b657784bf11e5144e6ec8c1c89ff13c408687da89b716d43ad44cb8492318a21ec967151a2b3c8968acc88670f2c797858b0046356c05b81fa885343944714403816a030c23042e192863dd4016c02d05c225fa01ac52703b200d219bc2fd05e50a7e8288ebf202241247ed920d151509de55e90e484e728ac5f58a8115762a442638aa084d319ac85b4261a42e01ba12ac4f309de265a110cfc1021a23220efc31f03674eec3d5404f809e08820bcc0e108c104ae3428522815b4d4464540aba46204ac24d408f834610f4330916a80b318a43198596806b167c2a8400da77218c46864007800e0c1c00689df000e0034626803502b2001c00690e8806b095401a80591a1e040c17f800d000e06cc0ef4059801a001c626817903bd00d60038c2d001b077c02c800d060e0bfc181868b0d021a1c3468237015626cc13b8337015a00d40478b04819b4524196408f83be0cdc0bc80ac806b0984086846704e619bc3278dd90e461c1c38e86df0dd219ec39f817f20264724249832f010e03342568365006a100c6e3856d011e216c36686d704d20a7c2148147029637e2214cecd029237aa14fc12511d637ac753842284e704e4084812505a63b82056c33703be09dc18386870d021a2c17f805901561ce42cc89b712aa275c4bd830d08ce19bc3258ff303ea1ca439686bd0e561c7439987b10db21f943a082bf058230a4662908b0a6614c42978d790656041c139829f0e121c3c34886c1015a17fc2be4337860e270434386810d160bfc18380590156301c0ef82ff161a4e3c6ec4277801a0c1c17f805903be30dc34386810d1602ac58b89cb02b20984607904f0e6a289c3958ff283bf077c1818b5883bf001c0ef830316ed077e34386810d160c0c17f830700b2077c0558b5083bf0c0c18382ff15c209844c740ab8e72193c57a80ab13d20f0c55e40ab8c9e077a02cc303000e02ac02c8b7683674c4c59840598366003400380ab00b208dc87582c10e361c8c8fc86df04ee0564626427797c24e9463641b3800e02ac02c810d23fa30b2055c30300b202ac0d9817904ee0b0439186df22b509de081810d1a1e2d420bcc15902f1077e239866324e612aa0d9c6870ca215b42d780590156139c33782ff13f62c6c96c85e1164d05e6186914d209d02ae18180ab16b1050e25d814281571a1c17f87390b5e30fc5868a3503b2319a02cc30713820c1c00689cb060e001c4ef868706060c1c4c787390b5e255418382ff12f60c3418389d1060e076415f874f0e3642546bc8ec0800f001c0bc8059015612e46fe85ad0606283a0d8c64523ad001e02c9391000d05e60038059272202ac02c800d060e0c0c5aa8179262e2cec5a88059000e0034181830716aa1f2416087230dbe19c489d8307060606c44c5915b16ad06c62f38b4682f30034181830716aa02ac003805902f206561918b3a82f34c5c5a482c10e461ba436f81b122b62612055c00d06062d8c02c800705821c6c8fc800d060e272c8278159186d001e17f800d162e0bfc0558059060e00344ba8179000e12bc5824007860e0bfc98a800712e105e605582ff060e00344ba805906064c5c56b40ab86060bfc570847305fe0c1c006897500b202ac4b9866f24f612e44b687c9064625bc4bb85e7154502ae17f8307001a25d402c81b3000f17e417f80ab000e4bec3208b2e800f4ec495882770a92084416087230dbe1bec0bc817f197a144c28b81950852100419b800703bd02ae958827727620bfc11b865b1d061eec3e186ed0df605e40bf85130a2e065401980cd0852100442380aa836712e402c92b108e60bfc183800d12ea2c4413d81b3154509ee1888af2844736bc13241b385fe1f241918b1b05fe179c57c41b1895e4722098d0c5086503a62d88e3a81cf309c2f18bcc81633f5c80e82031fdd01660818d0f01620162072c52f15d902c60068303060e02c408180e51a1e385c5a840e5801a0c0c18380b116aa19c432280e5021a261c2338dc31af62e2c32c81cb0a8e14943dd898b0ebe34d489f40e5860602c48fe8b5081630c3493c830d0ce21914081800d060e08dc68789b325161c7439986b121160b9466f832d1ba21d0439e813d04d21cac36d82cb23d209ec0d982230b921aac23f80b1040e0afa058c0b102b22892058c307129502be16a814e801b0c1c17f82370a16003407285d3162219a418686cb0206343c2e1864501621b1c38e8733057e422c17281b101d2452c07384cb214a13fc4d880af090e11fc3d881310b921ac2265c30d0d8e1ccc172871d057e422c0d8864515661fec38884cb09a619ec2e48645061a14b466f87fb086215cc2fe40b18d0e040c68785c3061a136c4e289bb090e119c76087f30161136e0818d0f061a136c08687290e7e1eec9218a2e81cf19148a581591d6614b43fd80e71ba1170e0818d0f1622170c618810d13c5170e1868649156634cc29687fb0e7e1c442e389c30996134c33d85c313b91b2e07293910cd11b1e34387dd0fe646b2361c73f06591a5e282851e891b1c6c28f90950919174e2e980e5060e19a434b895914720564827873522520b046ec81031a1e28ba34bc9e1061a457c26d87291fe6313c0ac904f0e9e1cd40ec9129058237640818d0f184216bc61244db8e3a1ccc16082e50206056468784da8cd3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x62a366c4b70d9906360c68bbe8efb13dc8d143fb89ee1fea0c6c2e1031a2bbc5e08317117e1eec399894705c906361708959060a2bbc4b58bc1062e22fc3de877d160622040ab810314fa063404f8b9b07f615bc5c3496b860a2ec418b877d08962c0a4acc27b19be2cea3e6c15909ce1f324a3c99f02b22e6a48cc6a31f9d23c608691d68df31be4a0447cd8f9647e43a4469b90321f348ef42cd8c921ac434d87290fba13d416582cd0d3207c409685f5085122fe32286568fdb1fb45d6488b831e06248b9819f029909ee13d8b3d15a509ee186827a90a309ac8798532846736bc11945d3a31e174a37ac63d2159137e29386430de905ee0bd84de909f0d948d2484b89ce13cc5bf480389ca265239ad1a7142d0ff61fe84f309da2e021fec99b09d626521fdc73510062e0a1fac3fd10960fec1fa8eb6909741041ff8eb887fb3aec82683fd2085211e8cd8d25108b45a47634835858220be0818d4e905727a41ca473d860e1cf2152c2a504cd01b606e806c905306840c4458f9892336c08d849f0a46147c02484152462163a40ec5c105c2375201acecb0069200e2f38b86900317845dc47ed8bd229f23f0d35900b51e8e27184ef16fd1e5e27884ef13291e1e8cd85208eff0cac10e829d1ead183e690860f19811da62f892ee8ecf0764293933d254d1d4653c8af08e9f0c1c04f8fc3031a0f5c9e2474ba456240a39ec5f1013e09b2064c3db01911cde83f907509aa3db239ac5e717591cb63358bc082bb2e540ae8bae8e27155c31b4517a2aa145a387c5ed08451c2633790a88dcf0ddc24c46db8206475a36bc6a3060a0d1a366c10b1d191b2e2f188008d9313a427b87ec8d8317b49b446b78212475a330cefd1be2081477845958bee1f822c9c5ef252d163e0c48cb1030d15be3378e9e8a6b0c1c04f85f104dd10f618385ef25b510ee2f38527204110c61078e28885f013429a442b815a41c21cdcaef08922be217dc1cb1e650a7e98582c084e716d41c1856d0d0a34c2130c6790ecd091e2da888b0b6a15b43128502847718ec33988672531070631e88dd092e454a0cdc77f059d05d629e81b70ad1032679a839b1059019674b81751dcd01561708dac805b33548b984330b920a3c11d81f3005a17141708ea104ca0154130803f1e26412424f8d6720b9015621985c9047607cc01685c505c2164c66a9173051e099400a806f01be443c20e829e805b16542c985c9047610cc0f9814b22e6015400a801300ca1d2c06484650c6a335414781f904ca0304062849f0942443c8f18b1122d2061c743827305aa15b48af8685033615bc4d9841b05f610f401681c11006285c59d8b1f167219ec13d82a103aa1c141234273830e34ac13991df08c10b86170836190562eb4193c5ad14910b865df920b14ad0a1621d8360847f31a49608c1281930154009801508660324142828f047d0a162ca868d0d0e1a042b6858f057a43d416a423fa21e45cc0648055002a1d2c009814b0006163c0c781f901820af40b582f683830ee41d98ec31ee640aa064c055002a1d2c00991730296172411d843303e61a243458621031e0a3c13682f3221e05bc482823f1976250c6aa8d5d1ab20ecc4a3405580aa007c13040558476052c03780df0866037406480b5016e02cc8b981490b9200940e081bf00aa09942c981f3221e1074170858f0d1647ec14242e18d6e000a142c187047e32ec07b89431ab108fe66e8ce71ce633948c18cd880ab06fc13281c1093e164c0f984650942443c28e824907f201547c68eb480ab107428e826502720c9c13982d1087a066c17d8055005a3bb44018e930d822c7c2a58ea28337099443682e080ab10ac0cd8661083a099417d8e2100aa00b440182850d963abc6d287130d9208fa215c42b086210bc84046cb908a35b43c3402d84ca268c4a1802d1d5e3a7221ec51d04ca3eac75082fb94b63e7c70f427384ca3a1c20e851d04e61b2c17d8ea108790bee17d886d10060c5c34a8af914f22c3c8558b288d9714747d782fb10da3bb44018e93062e0ecc2448ae68d8305d47a842fba5f226e44b489dd12fa21f44e64249830e00248b4423b8866172402183c506a608ec03780710172052c36583a884770f1466a823b04920d4c02184330b920e9c36086cb00da02d48ce4249878a010c1a984330b920ea405f80c5017201b40a281fb1a1e3dea11dc3c500860d4c21985c919aa1b3436b8201157a0ea48608d290f4602fc06280c303f6007c0e08f7b23b211cc8a184ab1f1a193c17d8f7104760e242ce8f6520c240f4831920d0d2a2caa11dc0a70f5a327c62a86db156e2eec61d823b049202b462d85a116711b6e05391611f12296c7dd883504723a6a36bc6cd078a335402184330b923c74360c3530d8216542c9932508e61b2c08a86d7038600945c4808300fe0ad41328ea1241a20ba36bc6b724ed1b361e28d128d97343c36046c7800e09ba360c397072617b471d45c9808206dc2e482608d232b3c1508b788cd30bfc179466385422b32330c07b00ee01f475545d388ee12722e4d2150ba6172490a45ffa36a12722e4c0410b9117f692b826a8bf312bc51645d3878a06dc02081eb0a7245c22e4c1b72371171e2f8933e8b87276c2f189aa86bf2dac1af8b768afb01040f54573924203140bc45519a8e000a2a4d20f1426) (ReplayFast.packedGroup 6 0x194c15a859902da200c2f78c55131a33d4518416d84661e8c329816d05aa166429c8fb904aa315415a8ec508ee17bc2b38cf5132638b414086510382343a0b6c2550b3208cc3d18c55056a14e476284770bde33d47dc888b064e0b341fe82b504aa08cc3d185ef0b32315429c8fb919ea3b1423b82cd02da19cc4b742cd8c7a194c4c990ed05b238b4140416d84660c0c11987a30b3214e47dc81cb04aa222c193872d057e1c1c33d8a090b3208cc3d185391f72072c15f87070f8a1c6c84a83270c8a09547628c55056a17bc67a8477111618f432987cd059a0b64716831705021a642fa816c8f9b0ad43a847a3864e09ee329880284671e8c1938653115e200c12a863d056a1944239823b22860c7c13d82d71b4208cc578900e8f4722bc2cc8255064e194c401888b056a1e8c11d88468f470c9c2cc82550f9a22bc3298803111625d4004914311d223f4687810305821c6c38391f90f8a0b3498887a292a719149bc8e8c915f0c9c2cc82550ca6200c44587970f9b0954193872d147e1fd23d1ca7309ca29da193c255056a16642d685a7064e254c25f8a490bde315467a875111a514b62f89274864f14b412a82b504760c9a2fec5fd23ce26aa2fec4f309ce2f62296c7a30b4e095431e8653056a17f425f87cd115e450c29688f911ca24e410f865108e6343c8c58af5061a0b5c18f811706f6403c6d08daf00491f365888e87163624cc8a18c7b25f21f3461f45fd8f4617f24cacc73157e2c6c5be8b6a8f47169c2d68255056a1e8c11d8a488f47254c25f87a30d46169c12a82b50b3222bc2c7899512662cac42348af9622254c1dc83b30b4e16b412a8599115e287c4f7909d12a908ee29c865108e6462c57a837b0475254e12a88e9a3fa49ea423c6a31a1e462c2918117108d22be524888b8a722caa3d1c5ad04aa166419385391656294459493f7143e191487784b9274d17f62d68af1141e22bc4fd43278b4e0c9a0b6c65111c605b488b85fd016e4c723a8d1b51a1d183e4df84e513510d862738bd484ab0d8429c82550c1e2e4c1b0853904aa16643078fb903961d4459d8a17057e1c6c383871d0e4e1f1439f924306222f023a8c3610a7209542cc860f060614e42f7856706ca3ee40e5863b0c8a2b944818751133e370c96086a30a4633a41d28a551b6e222a3a8c4f1021a376439186e90926119c5cd460f8b323ee40e585ad15b2370a12ac255172609542d68a2c859b2bac85988e884ab183c12a84e31735095612a860f147e1cb42cc8b3b059a2f02307c4b30c1d095630784b3147e0d8429c859904aa1d4498789528ea312cc396871b0e0e47e433d87510d46148c3d18a558c7617b48db8a2b882a2e3c58747518ca62e445158a7500124c443a84a3f9772179453e495383e638ec2ef86850bda1e8c18284b30e5a19ec383870b0582040c0c48157147e254c53a4a3f8a461e3c65c49538ca62e4400492bf0ea1095630783610b3212cc12a81cb0e5a2ee453e8953133d0956259872d1c76177c2f682551e7e267a307c60f0396370a307c3610b3238ec2f685df03e60d9467987eb15e6183a519c4f109de26aa4fcc71b0e4e44724a9c5e509fd1f7652a8a3f13f2254c3ee8a3296fb087c4574b7b8c8a19b493e8e8d13a2040c6a78bed240a36e25b0c6450d992d761b38bec955b12fc25989108853077499688771b562ab438d85f509ea04b4393934d08512d6e5f48596859b0c441664b5786f628c25aac6710cda29825a4c4ef09ca2a4a5a0c30711412cf61bc91b6967328b42d18c22966f011c025818e966b283c2d18b6e96632cbc2d190f0965f31fc2f18bf096570e248db4b298cda30443964b0f8d4642b2586c5ef21d909e698c827918252bf623b899295e713bc5ec4af195e216b45dc8aef043e29f2578d1d313dd2b9e887936c95cb042c25b92fa95bf2bec34c4adb943213cc4a5494989de252256cc4b314592b4e2d18c829577140c318849895672acc2fcc5f9148129be5458a6e9567168c62e84af184503ce2f780f29523168c62e89d70d76308a547c66d14a929be5378a2c95172a2c2d18c2309d23172545ca4109d228b2540d08d13dd29e663f85e5158929be520932112a916862d08a170b462eca2d0c5ad0b42293a504cc870bc62ff211fc4b9047d2636009838f1412166467a863b056a159c318862b0c4a26324ccc9990005296e1c193ac80cf0ad42cc856707aa019c6754a0d816e028a504c2b50b3215ac2b4838f19d5280629d827693c7178c1ed932893bb249c2578910939b0dcc51849c59b5e099a4dccb670b4628224d9c013014926c651d85a318a5268e0a78153007e4b8a4cdc049031d26660318718932f49840124541800e09b21c5c38b093612641bb91b4871711d423b91b50716127a29fc5410a7d26563189371093514fe318853f132746d424d453384ce14cc13549918b5a169c52647a389661e8a3c2c64109c213dc3c2498da2a612724c3d09b0a45260e27884e3137d26060818e8712ff353c903497d8cd645ba425c66b0cda31da401c2e112f91e5e4258803133109563cb825516f925f645f87bb0e3a1cd639a8bac92eb2e8c2758b8492e70b6482e497186324faa4b7d3bb114d1f7618b8d7902b240a43ee496d89c6119c44c82c091fb23f45d4496b85b21a6a47ec4bd11f925661838947813e)) (q (ReplayFast.packedGroup 6 0x1adc4c2403980ce1aa40ca894111d6191432b87bb0e3a0b0441a87bd0cda00e42438a01268900e648380e70ade243a013c0370cae1eec3cf866d0a5234746c181d10f6203ac1a68027007123ae32280670cae1f1438887b90e4e1eec399871d0f1a1ef418382bf058220d40e5810325ee126c24f83651e6a24cc2f7838f254607c447588ef137f178c2b741f188ee18d44df822b03e24b7c33449418d520654439866d096e191403386570f721c9c3dd871d058220d409e80e715720b7c9a248ed861a337a46cc4b7058204f455c8dd1160d21ce03388558c8a1cbe4988656832b23e432286a900ce12dc397819515ae2d4c8eb8657062e04f443941958d5212fc0ca864500ce23645b5472f8d5212dc5a8872f0d5212f425f8195060e191403389410c8a2d7c476928e8e5f1aa425b8a030d5212f425f83070c8a019c4ff8a070e5e0c8c42a494184f61cbc42ac4cf0cae236457a885516d91b36115874e8d73376448a46a98d52019c47c88d30c8a19543dc87270f761c744a083110c8a0afc35c820328111aa635488e900ce191432a87bb0e3a4b7436646a991d21aa2538d3bf14051aa632286a916a129be13692e704dd296e88f90e7031d295608f811719d5287686f8d0d023e045c4038cea935f08247c444cda35e2e24521403b8c8a19543dd878d238a3cd43cf85e10f721c9c399871d0cda330499684cd0075215642a87b9212a1eec3cf83a306e60e145b393bb27b520b60ab90088e1b139c27289ae844308847e089148d9b4bac61746a98d9a23e2353c60120bd1a4e2f28a6c899f178c5a344cd8bc2423c3dc866d0c8a1204660427f969a4cb4533403b80763474294866d0c8a0b040e88b8b0f5e0d3407586a70d261c3435484cd099e20b465b904f04fe470a2ebc5e10bad28062f1890c8baf3d6c294909903960d942eb49dd8126031a4dfc477045644c24d2c9d110b2259a202c405134926c629c8a008c23194c0c6460b8c1618424a4c3ab129126a667f89938a762cf2446c47511190a4e340867f04de0a4c136498d8d0200f401f818e862719ac18946f784ea1bda4bac673253125c62748cc68c2319d43084949877a2e32423d3e121ed1e8e33890b68e9f4f849f545d78e7a175c7e147298106006405d80bd26911a7600b809d009a241224bc69d1e6a4e8c9cc4399809a0e621abc63706ae125c6db470f80ce2c8211fc653047d0df6033921f06f912062948d8309021aaa372cc1d1a12274235ac0672689168e65c80f11d8d104634d835fa2860b6217dc3650e9d073e6398b7b183905b66158b0716a647945504067935205b41d1816d06be073c52d8067082219b4322816d0b322acc2d18dc305f62cc22d1ca8b15663302033c65300ce4bcc0b6459b8d0a1a1c13344c389c62bca033c16d06be073c1d185a3228619140338b3909862cd2033c59908aa0dfc79985ed0e1e027c5cb80668987166c18887eb09862cc4307c4ef0f9642e485b909504222b7a2d1c35f039e1fac8a1816d0d460954291844707462ce42618b3109de44ec6bd86b302061224205c6e51972021c205459b95a629621becc27185e2a749888b0486bf183c1be85a302da0e8c68787a306be040c25e927a86fb05b42d1860f06fa194c3978d0f0746040c3f5910d22761394160871b212a1c9c35a859b102e1ca40968ab9189d205e27a8d9b189d1ca6991851c8d6b477c27a8c4f188e4d54621460f82da0c8c2d145fd915a347444f45a382da0e8c2d142b784b20ada2d1cb3916c21ad2261ca1f0b462fc2208ca510b4631fa1bec5df240e11541be840686bf2dc449941cf86be130c4ba816d039e17f41be910f08210d8630784f306c10d7e0b684c30fd6073c1af837d1326177c203d10f08350d7e32981cf12ea05b426186170b32205c1af87eb0c8a481c4d886b114921ca439f87bb080d205e0958816898725c42618b3909e226fa35ac9370b46234a261c97112ea05b4329921b167226fc6ec870709862b9c59844c38fd619ea203cc7b0622490a12ac6a31db9073e12a816d039e0dfc2cc91b70a7a3ccc2f689dd108e09540b681cf08aa26320e7c5fd039d101627089a6869728cc4a441cf84aa073c4ee88690fd605b41c185991a322aec0818e88839f05b44ee8a1d088e21a43f5867b0e0e1acc37287cb0e4e142c32283ab1af644ec15f87af1f82073c4db89ab13b6122420283db1381073e6ec8105153a21e45e684c3039e427404586b50696101a50ec7eb10d235ec96687eb10d235ec33d87071bb22a749df85f89327264c89d4a0b8cd62a3a4eec16d04aa25d42cc85ef102e11543f583a316622ce468289bf92aa168c4eb425582da09541e08af484ab09540b6897508aa481c4dc85a9145a34144aa49b9983a34144e849b18b5229444aa8a1f0a5213cc7718aa292eb05b44d483a3064625d24d4c16d0ca64bca4c9c103265d263695e8975952229ba4b8c3a302d925be0aa80ef02a525265e684f3136d016631a8629222e016247ec49b26ba46d2457ca7115b9202676d88091e81222e9b58bc909ca300a3ffc4670ffd166e4dc859b0b52282a423c98d03c9200e61284af18c11f3673f89dc8f4730f44d845a1802e02821fec2fd12e10c9e50e8a970bca306a166cadb09e2252212ac66b0cda4b5c425416d82da1682119c133140105b6119832704aa) (ReplayFast.packedGroup 6 0x12aa353c1f51215034635380d085570aac47583b5077640aa475ce37075a38d2155c2ab1c71239e17082a891af10542018bf8919b148c28f80e1086e117a463c93306d62452125c08b049520be18b88cc8d731ae46ef454d8a9a294a394c4d51cc5175e39485d7077e0ecc1dc8e56902f0ed46ef480983ea231a3d7cde91afa3c5a0f7c29103dd1e7e6f682031bdd1ca62eb8729076a0eb473447299cba0eec83d47178186467237ec5e114911b9601083968dbb29042248a1e8baf175c36e83af076239aa36ece65076e421a0afc15f20dd1ae6421820510111aa6354892a8d6f126440384768a1b14345dc46a988922432353c6a71c4e0ed47fa46a787760eb4712461183ea20222ebd07d20ee0ef472c44318862466470c82091f9910c67f284311f6d09d6026839680bf09d402f42ab9ed240ba068ce291fee0ec47fc405f81a20824155871700bd14de211850087ff0ffc42d424d849a14da0bcc43502f116461c4845c8b1b037c039454d94420f6c51b450da54a2f0227ec445244a147227dc44917f5133e06291f6898702b43534341868e0d04963828b0b21122e8af847f87862bd211fd2c1047e2e4a231c4c30db90df627584e509e626f21bbc94d09c6252a1b8c9831806139c4da432789ce13944d342fb8a6a1cf41438ff0854712e45438463212107460338470839f020c0b6c07f1e4900e68b9826e804f1854249400f804e19140338657001e1f143888f23190d009e5b9800f864e00e49d7800f004e05b432280670cda073c2718b210b1a1b520e7c58d189d05b603386450cae1f1438887b90e4e425443c8a9d185e301c4ab837125aa366c2fb84fb09fa447415186fc8073003c01c8e870c8a019c32b87bb0cda4d1442a89a50dca13c401dc471153900e60e7866d004e003c7438067064e4d140b684e30072450c01d86450cae1ee484a88170a3a11543088fe7096626520e7c66d001e3a1c0338327268a05b4271805b187d05b601c800f064e450c3228c1d00b60df201dc66d1d0e019c9a286450cae1eec39980090076002432280670cae1eec39981d10a1a05b2007c067004e003c19393af039e0bec32286570f761c746ec858d13c10bee2c68c2e84ff47248ff810305f5003e007802700ce09fc32286570f8a1c4442a848a801f003c13fc1cf0c8a019c32b87bb0e3a09fc6ec924a84ff191432b847d0f7619b459086e50c8a195c3dc866d0901003e0e78327004e00e413f864500ce195c3e2871102721ae4007847e84ff001c239849b24c22bd43948377277609fa245c32d1e4643ea242c08300fe09b201dc97100762c4c8f28ab08077191403384850075009e1938067004e122c26793af0d2619b432286570f761c742a686a916a1133e32288550cae1eec38e854d265a133a245c0270072450c0338b510c8a1a4c3368b2109c62d62013c32700ce009c9d781cf0c8a195c3dd871d0d6d073e1938067020b191441791d6804f019c01386450cae1eec38e8855099e360c5a888d7090a122c93d4027864e00e40339143004e027c3228b5116d63f9c6c1827b06ca171a013c3270072450c03386450272009c08284851cf5041632280670cae1eec3cf803922860c9c2eb81ce804f191432b87b90e4e1ebc3dd871d02e62d345a591d7057e009c08248d78cda191432b8b210f76178438e84ce918714bc2fb8aec864f191403386570f761c74336832710e60d2c9a285e311850c9e19380670072450c47388d70b1a2ff2473c0670cda039c9a282df0b1b0c442c6432790e6019c59f832691c3040c46cc64500ce475a0e8ca9523ca074246bc66d11ad121633685e1090a360a46bc5e309de4d12461c0e71bb226aa460c6530b7d222e8b98c9304dd20d62df8c54890b121459046b980ce194c01d86b90cf239e235cc66d00ce00ec4dc4497892e2c8213fc11b05fe300413f91b48d6f263c6ec8b508d5334249df89448a9b256c6ec8a66899f262c6ec8b4c890f19b4294854d069b2e7435543278c8a19b42678b2084ff0ae411591071bc62eaa0cac5ed237a487209ecf43227d041632286550f761e7c38e866d0bc2175c4b8827e807300e449c86a9096e00e44398c2681d719143368b20807303ac43980390c8a19b43548067020a195c3dd87b90e3a425448a813d0bca4d1424382c0827b235c47392d50bee0e8c470410581d621cc01c88d50bca23d4322866d00ce23dc2718b2081d7019c3548873020a065407541058d5212dc25f88731726019c07586a9007221cc25b86450cae1ee484a84bd11da074408283270bca19b4590864500ce195c3dc87270f761c743548ae705be0b0409e8ab8864f235c55092d50bee0e8c54c41058d52191401c8873096e03ac03388ed064e19b45908105069a1aa425b80670c8a195c3e287110f721c9c3dd871d11b2016c23fcf2318410d360338471111507460048afe820b2a5c52e805b16922a0a075c6a9096e21cc01c864500ce299c32b87bb0e3a29c201cc0390d52019c07588730c8a195c3dd871d12ae0b040e5800f118a17bc35c86531182230c074847f2556231a007c6450cae1eec38e82c112ae00dc3dc87270f5e1e7c33685e10a5234746c181d1004e34249a287b1020a139c00740eb80721aa4033887301d6065625b86450cae1ee439387bb0e3a475c742813d157226ea075c4b70c8a))) (q (q (ReplayFast.packedGroup 6 0x3c45cc48f1893e28b2477c4b3069523b60e98abe821f019c08742cd9b061eec3dc83652009043e166810f11da2c2452c48ed8bce2ff2166c10f01d631ea087c0eb059a481c47888ef021e23b2478d20718ae043c5f648ef976e2902397c3a318dd0b3616688f122a21eec33588ef12b61cbc476495b976e28b2477c0eb240e2fb495784ef18391cbe277872e91db2edc50f485f8c82255494789da8e5f179c35842cd8c8203ac39782cd22a21eec38e85138a262742166d207059921169038b20859b2c2416692ae8c1b32bc6ee460b8c16183459047b19ce231ea3c2c9d3057d1b6e63d8471159d17fe47688ee840b35746bb8205196511be08c899a808b0114522446d88e617fa231c63114aa1272216c8192136185a1e6c12902a90d0646e854884f32da400141f180a200920ebc5a31089066635183050681043e27592ae81d7043c075864500ce1fac1ee90f1164103ae075863b033217bc00790ed1a5e477c30b862b086e44fc7dc83cd08bd07367628b568333043c32280670cae1eec38e82c10206343c32286570f7a28945118463255d043e32280eb00ce043c0078199039a075c2f78d2f16d2195c3dc87271412019c0eb859310420a8c1c186450cae1ef413c84bd0972450c48141d78c8a075c36d8d1883af19145598a98839b0664075800f021e191403386530caa1ee439381cd0bde34bc5b48a090b26208415181f100ce191432a87b9212a1ef413c81d717b22ff442f8af8854744fc52a8fe083e3164c410863b07060dec1c793bb03e20a8c2ab925c8547208462a8a3084f3318c61b89bf17c9075e32286550f761ccc275842c839b191432a87bd157600245aa8869156e434c546419981d6003c478810f8546043c2f78b6901d6003c32280670c761e1489f86310c56189429c8b0f2186256c13c81390f6221e46138c0718460f6c32b92ab08da11bc0fa87b91f6a1c9c0eb81cd03311e163f584630546043c2f780eb001e34bc033863b0f0a08fc07487b101ce4d123d8c4af18c630dc9848c5c8f0b1a8c58791df0c2e45e421b845f079a0aa2151c0eb001e043c2f7863b16d234bc03386450caa1ee43938a09161e1fac03386450caa1eec2f782a306ca44fc29285390f0a1ec2151c0670c8a19543dd875f054626e23c2c0670c8a19543e086d914e2119c6178785179929c66278c471186310a4dcca7117b10a8e03386450caa1eec3af89b90f821b643c291ff186e311c4618c4301d20a8c5cd478580ce191432a87c10db2309c6098c0711861e1461180e90d7d28263158003227e3ee41858c9128120a0490491bf074126e662791ff185d10b6588864523ae35ec081900902ae10b43a48a0885bf178c643410f85be2b5408742df801e019c4dc93bf0e361c1c89a87c523be454427a82de9373477c27a8869158e2a3454e8aab08c60f6c4dc4971953a25c455b4ad581d6003c033800923be13d456a93bf0e361c1c89a87c522a20b7e5fe8c2f05be321c3ff8c4e95ab03ac004800f23be13d432280670cae1eec3b88ac7151a2a7455584630ffd23c6329841090bf0c5c6bc45c383ea30921a5c10d2126217c32a40eb90e60d2c03385c3184e039c07545c38c8a019c47886570f761c746ec85c291e321cc1a58ad500ce23c256acad513b523c632288f095ab019c0754899821a22646ec4ad3953a37644b345b1945a37644aa41f38b6207ca55dc64522ae4efa559d1f1277d2ac67eb8e47041e4072065cba101950a0e5108bfc819f0a0c0674aa39fa63fa410190169447288c2b78a389543074c4ab4a99956e12e453e492d895e24b2522c9bb148a02dc11a422d845a0ff2117c22f06660bca54aceff1be608147794a93841a3f92331c66314ad1bf637e8a508167020c03f80b3017a42ea035c06b21cd0016333800504d5198e3318b7695172fbc62083db18e9286e8798c8c856f0a247e74047808e0ada1eeca1b07b9043e434810f15152a460fa8a8e94ef29dc5244a8f97e2179c6374a8b96221ad24e1ca8b138613944d64a8b89e6139c5ed4a87878617024c3c2ad130d10ee1b7843a94ef179c50f4a2593de17ac50f4a1b89c213ac50d437786ee139c2788a2480d74b0c035495f831e257c0c44a75990a178463c49b988ce1c220aec9b902b925064a08bfa94e73a4c772476f8a4e1dba07ac02501ea03bc2554a71a3fe2f32533c6a912051836306930292bb257427884e71525281e58d85e914c5257e0248a0692bb2574271895e94bb30e461b84e318251f7e9c087de8edf0dbc967876e946f0bcc19281a185e60684883490b92162b32510c31706222b52210c68d0846108420180df2395281e0c780a5016a45a2500c0c525e127fe23c925e937b30bc9508c268fbf2c641868b648d33192434c93650fbd1256335849493773734133442b8b6e167421549b9937226ec60f493da1f60c4449e49bb86ce0dac5f749b986d20dac5e749a5934a24fa4d3c90d0bce24ca4d2c5a7126526562768bd293172af43bd49858aaa35241b78bf092b72f942578bcc929b02b486b492d896e24b24a5cc1d239230fa4a0c36f1859241e48388e4921717a463c487d959a32145968c69185a21f464549078bd224ca47bcff104c923d65ae8c1c91df30341b38bde91db0da41b58bc68a6f19fc00192770a6d239e2e088e691d72af41d487178e2e) (ReplayFast.packedGroup 6 0x2f0458c8bb30afe2ee235ec6bd12062c64161810b16622e4a018c6bd05a62c645d98a1703ea240c51f8a7d0bde2f043968bb90c021434297857f1d0a267c5988d2f17262e6c039846707ce4cf421e875d00622e922bfc52f0c921c8436c857e8d7b2c645d98bc105a2285c59d87cf0d7a1f9428692d4947f2f0451f890305a2285c59d82a103a64dba51fcb1917662f0459587210e0e1b6459a8b93147e2e948af85991672285a51fc2370e5a13a451f867a9673230c5dc4b3582722c64598c4730c9e2bd424d837b11d52cae96e82c123fa2e4a0cdc1f503364efa594c1f5142d2c6632685af0ada2f0434286a10d3e2c2c59d8ba5039636ac589c4f7173529fe0fa93bf054229fa584c5af22bd2c1e38e8dd8960b072c0874aff862e44e257cc9ed16d52bce55582a114692bc60f181e100492bb60dd8e7c95532aa45768215041a3f8a576ce330416388a575c0d31f3529a61058a568def1a1421141f78b32457a0d7c1af0dee080c0fb4127824e063a4f2c9e52162074c5344ae98d423f3a573c3d11a252b963438685056249646e9826c95bf16bc7dc4a97a68e2a5a56ec0090461021603f8085083d2b6e72484d51bfd2b66033926a95af2bdc2eb49b989ca26e201ac035234d2b5618f8002854f18ec1534abb8b3e149c2bd4ab3894a128487949fd824a3b8247cc8dd1ae9235647c89fd11a91b165a78e4b15661b146fc4ab39c9637aa4fec2a111c923e615088f893eb27d44fe4aa7818a338a54ccea723dd2a1e1058e3894e30a3c14482648dcb004c3724a61851619a22edc6850cbe15aa093c5db024d29565468449156d29161c4921c9463437c0754a2b8b72486c15449ed94920a8455f49e792423d5a4ead2ad08b911de4ca84770931273618385f1013e2f72032c0651e9926ee62a802503c626a24cac5ef0a7a078426b44778c623b1423b4971a1e60df24b4cd1f228e4722151c389054506760ce91ae92a332046458c4d17f626e4642419587120652231c55708c51a4e3498b7290632ccc418492d8bda2f72467c9d5021a3082446d12b02fd220654f810d12d1217e0ec930490b3025c07147b183ba07644f7478783ba0764467449d9f8a22321a3c6850d1a0d1a225c76d089510be08f842f09391db608f8e748df331a42758bfa8c1712d48d045cd89de10ea2e3c5270f210466182811889f72ffc1b78c30880b31a427d8bbe86fb36bc4dd432786fa10141938994808745cc0378043084516c68b9802b0b1f037c211438184564a3204ec09d0702171a240c63524c111c604185cc889727348ac441388ee23f21cbc043072d0cc638e873308950c5601d800e833b027c1838d4f033a062a04dc09b24fd059e0b39106855b0c1c6284199925a4fea01dc067007504160b38113031100ee2d8812f020a00ea0bbc413145500ee32981770d4600ec097863d0b621f842c782d90331095e0d18b9f095508fe18b844a82ef00ec097854500123a1c11f88bf06ca1eec3c68f350aaa21640bb81d904ae298211fc03b093e040c0d8419d81e2279a01dc5b1062a17c4097809f1d8e0674315861d007632bc1988f5680770674312861d0c5618c409785b1062a353c04f8ec701e202042f8803b060a194c2a2860b014e0ab4240873d05f608ac0b28471087e08fc08c844f0999120626f9152833b04bc2d88315013e3b1c6a785f10ca615140ce8caf23023d5c39e83330662137c6d68a87120911c604f85f11a9e3b1c0788471087f4b844f38904833b04bc2d88315013e17c4763808100760c143298545033a029c156919f087e4acc2dc8f94887f49b48bf843f1485067604f8ec71a9e17c41828c8f033a0cec85781ed0956068c68a44718272353c04f823702e63eac2e0936707560f9423884810c1717c43ea819d9eae14d40dc819c8903391c3b68ebc88e332b43b68ccc862b00ec2a28e87025e0024588864508e225c20f6c6232509046608c8314807704bc40c86a30b6200ec04f85f11d8e477c0d19103035a2f5c1568088807716c42a281ed0c2e115413d84b3007507b6097865b0f761ee40f68b1110b21514743864514c62a7456384811b6516c63d8810e89bf008c943444b8582112c1724257a2a21ee439387bb0e66190418b825709be1be417145a984c631421fbc3f712a20622243c1a30f0d0b360f3810e825f003c033812e84af14a41668656825f04bc4ab81d914b105de2388aca825f220424385a90be205dc097863d1eb2182c12b412f910217848a887bb0a521c74320812f0b6105de42f86411102360c1b2848722a216a42f087bb0e661c7433592af1a1205dc30583030d46428424c4177960a1d240bb82c090bf22042f0885e910345443dd871d234e2942243c5451d0e22044f691510f761c743c687b90c82121c56949ed910245443dd871d234e27b2305c60b09c2139c4e5460b986e13b44e045a98a8a28542d4860b143d285651187b18396255a305ca150c1613cc2f38a23039609a43d8460b942a13cc2f38a230396182a50ad1e11446072c50a4309800e0c22022c04514dd288e087800e93ff167c9ab46e78c7227fa202c37d08091ade1c486b6864f1384193447588ea1b9a504cd0104e5278e887800303524b224dfc4e3154d26e633689e2933719bc574417b89ce05ea014c19700510fae1f983ea846714e4119495b831e)) (q (ReplayFast.packedGroup 6 0x1a8432783870626128c09a813310ce3d0c42380bd06490c4e39c86870d0a1a84327915f09561dec872847b0ad20f8c3aa924500124c1a177c11307460e7439c86870cfa1a14350864f0eb60c4c1b182d3077a0f141c382ef0956439423d856907c648541bf42ef873a18ec25187fd0266009487982ee877b1a14350875b0bb6159c90a90e50ffa04cc0a48af106ff0ac4554431382261ce434386850d421d6c189837f07aa159a1bfc3e10396193c13987390d422c44342811322be2974343837f0aba0ef4255847b07c6257c51281030fb50f8e0e780f2877b1ce434386a1077a1d6a1f0c1130e721a1c34286a10eb64e2c1ead0e5077b067c22b82d286271ce435086850746443c089839d22be193c13983630626072c2b583c122c229021b1c7390d420c7a189cb110c021f7457d8fdd20d20c4c87785cb06fe24149239014862729741ac894509fe280a089c3a3073a0e7c3ad87390d0e19f432782730d42457c31d84f5094e128418981cb15663a2c8618509242602ec06081a324b20ef491d804b22a64f8c46e81130a4a15741ea83631fe2111c1f08aa90fba0f8c5028dab14710f8e5888a5d12aa0f8c7cc8f850b9645121f1ca27147a192c3ce43e19c2227d21dec14d078a01048b881018176068c0808024862712841d1839f0e7219f4342864f04e61a842b58f33078a457c327863b218613d452e850924b221041898a58869b0f0c74542ef8a7a4e2a146c0b7051a2762148c2ef05210cf620b93351a49094621a83c721f907864fc82c0832f0ed4018415b87e60e42091c3bd006104666788cef0d1d0356186877e819f265462a85b52231018e2cb844307b1018652c8a2d11a629042868a3480af04d493140018c563ef42f780010ace0dfc02b841522e60f84154803107720f9202bc681006601bc84280b7024609aa019d10f1331000608c80010ac609440f040018ce6046492b80f124664754340862f0c56188c31683f30bde08dc2d4837f06f2222c0308349069e015c06a826f067a018c019840d07c600041f083e7032e033a06ac67324ae0d3c02b8237082a093c1f083a1040603542c283e681ab035451a815b13f504663158fbd0d0203c42f7811904da35840b8900d1926018a0f0d10f193104662f781190ac6101a08cc3ef044903c631d8307013e04646a7894701e207849b18897125a2e6459980c1018614dc11a89e683c3353c183894701e202040f0873d15e20de48878fc283c3078433e8d4f060e251c07880810c760d3457883791f86444c17892c51ad50d366a78307128e03c404081190a6a4fa4675913f06f20094115834c83c319f46a78307128e03c4040863b0c4e18a43128fbd03c226a489f865d06fe30542df434da4b245a20f0c1e11a9e0c1c4a380f101022bc41bc8fc3069a4b148b4434d9a9e0c1c4a380f101022bc44c9865d03c204640b2834d0d4907863128fbd0c52353c183894701e2046439e8f5703c24964266892114c245a208cc1191032353c183894701e22bc43f2856306b63f0a151c673258a45aa08cc8190c76027c18385ef0e7a0a8c6a7894701e210fc08c8ceb09ae0dfc1bc8b8f004a2c3c115916911ae4b1420f443f9a9e0c1c4a380f1013e17bc21f47e59032264c18389bb1a9e03c44a3479d88ce04343ce448188ea0bfc890848127c51dfe6a7810305821c6c38e91f90e7e1dfc171444f861e027c227873f0e3a1ccc16092d305c9113e86e829d128e14d40ab9268813717c4227809b09991df632483170ef91e5e2768109111a3a122a9c2c321c61c8c2a980278dd2009a3c9c5b92436418a2d4c63b09ae19fc31b440b8f26040c2054491a4422cdc2d4883103d509860858261092116a62d481e6820318c431981008e9700548f642d78ca600ec16b473599d646da396cb3703c915fe4f8857e8bf74a241a1457f9496074c560427b802e08940b9c67322e601bc05c80df22f614da018c031177e019c5e08031177e09ec0188bbf22a21eec38e930f02e6267c0188bbf22a21eec38e80eb1606040c6a78a7d277e285a1a6c22904564fa404484cc82e700c45df81731446072c1a6895682e700c45df8173172604341a68b0317810d360188067177d05ce0b993af175907de89e82c082e705cc018812f177d00c65e0834d174a07dc018871b212a35e45cd403180621cd21a6d15f0b3200c45d68bb91a46285a0fbc031175a2f0431c8311062e2cec57786a105fa19cc2bf81f700121f842fd41f7977200c45d68bc106222cec2bf8a7d03ba0c5c57782fd0c92218c396899f0e962e940fb8b93069a042448182d11a4d0d3629481dd058627cc1a6871a83ef043416187210da607dc8e2474b80622eb42bf8a7d03ba1fb439684ed216d1d1646689188aff15fc4cf8bc106222cec50b8031175a469c38381d9062e2bbc33982fd0d421cb440084ff0cf62e4c29687968aff2f041888b3b142e00c45d691a722521a8418b8aef0c721f845c385e70ade2e6a018c0310afe1af62d785c48aff15fc59d8bb30d7a1d145e0869f16262e923a2c0311b8d1af65e083110d7915fe2bf874a8d7b2ca4165457f80622f0435e8745062215fa3a2c80d08e62cec24d810325611af65e080311726042c9898dbb16750b2e32482cb12021d122bfc80d16751436258896880632c645d98a1703ea00c40e586bd0a1a) (q (ReplayFast.packedGroup 6 0xc1408d8a2d047a0c5c52c423d80c2040c4699391141e29443508359178627bc57a87390a5a2b9c1f2411b81aa234c0358a410a1e28d206ac06b14820184081816d023628b48518a5714ba27ec33882c10e361c748fc873f2456283c18680d5211644ec195823d13dd0d660358a41096212ec1ac8a2c82db0184081806b148205b45078a5905820c4438d90951af228d21acc7c9006105b603592ff060219cc69d8a5714b20d642fc816d19f10d6603592ff0ce60c0469d8a5700c2290408d88d3221605b63dd871d1bae0186687806114ae003c516806b00c2295c2fc86450cb21eec3b8875f14821aec4aa830514b21b2451a406182da48ac0358a2d11a6042c030416d94b228b450786cb0d8205b452785b3141e296402b8359149210a46a789ee82db1b040b68057149105b65168a590b9a353c507816d13dd17362a28a0f143e29dc2e646cba6fe2552360ca590d8248ac307ca0f00d6183a360ca2d00d6290401884ad11a6042c48b8a348d23177c89d468189ca1ffa281c69f0a05197690a8a7088ef0e0c23b4105860204122f5c4f30bd512de27284b68c87138c4fb46298a722b7a27ec4e319550cee19d898688571804215422d817a08b214cc29909f9189e0a58f368c4b13c444c45eb8bd6222225bc5e316e901ae52c806b141e003c52b843b9dae13d43fd43e380ae00c2035c43b00d6450c1f1406b80d610ea1f1c3e3145910ee4aa843b14160f8c5168d0f020628d4273913a87c711f425b8a5724560f8c469462185a21a6a25bc4b709c628d2035c06b11a512de21d8a0b15b22962245c36700610f8e035812507c510ee37e843b077a2a0221dca5115020004877410992aa295c08488d887c7343c5168fc105821c8439186d30dd2457c2cc8a35239212d4018852b00ae14445278a492696287a035c139060a01ac65c81890cce2e7c362406b820601ac51683e314ae10ec25b86e9239228d21f1c103060a04e48af91ef23be16647538437146a13d428384e308ce46743ec92db07c614ac02b8511149e29243b78a1e87c7119c271803107c612d40ab87e880d70c1435181390c7a462c57a92b50a461a6c035919d02ee0b643ec915f09164b6c2af87608c1f29043fd84f7146910ee3e18a57096e423a1acca5900ae29dc33583110876293c29583dd06b110ee335832900ae29dc50f8a49087617341698621145917362b883110c9219ac30785cc8c43450c4aa84f30fe910ee02b8a77143e2924917875b07ba166489d843b1e8e040c1b288f08c171a843a245db84f631922e5ca5d11de304a2e1c52f0d9509fe3af877104fd163e2f190be86eb0dd475445858d2229622b5c8d511a515764c989ba8a772a9c3e84535926612d460e4525a23e01cc689858e8a1b304c52e836b0c15140e35087de861f322c1878b7689ff343407544c993d24e1a02bc5b500ad12764ff8d432375124e025920088db22a445e85f711610dde4ae8aa106ed115e29d84d686370c6c8b144438c764c0221fcb43149a074c56143138f0e0c4a203c57f1fb50fd6347862105e50fbe23a8996869713c41a543e781ee35621c5c38b09390f8e0c58f53067b036c19e43e1a23e049a1eac4c90812345a1dec63b16190e1e12a800e84ff119c13f437f82b21d22189c8df03a62342139c31304e60dfc5248aa1157d0dfe18982730f62255a189c06704e70ac433181e70afe0b547e3422fa79a318a0b6d32d0e3a1cfc7914101820205b4737820f1fbd05b610a82111c39040681a8e3d04263f42079c05701e63ccc0758101010601fc0b685ef0a8105b615a807f01063704750883682030f140b6805702020b7402b810102da07ce0a4814b015d0406079856b06463ccc8a7805701d607cc640868d0d0a140c29e863302da09cc034839f0792185c1898343045e0402189cc8106320402139c05705b205b6079816d078a15aa0b6c0f31e6603ac02b85ef19f60f14281853b073e0fb41e482728203332c1bf40f3878a03cc020801b0106203c00385ef02da45c431988ab011903ce1e4863b00ae01041d181010e6a33ac079856706460e74189437f94ba0dfc43e43138d0a19fc02080251566146c52e81cb0fd60c4c4a8837f90d2190c387431394ba21a464080670d621eec8a88a5d10063112080c3c50201053e099814e85df2ad47c7410182020e8c02b83c905de019c7ca42ef972e02b430085c91efa0bbc831825914d2408a177cb971b1a4444139c3f517f5040602b810102660b62080c47b04e612ac27a839f0042006400f85c90746010402b8601172e0b5416c917108da052c0808ead05de019c7d58313137a114480183638b8628ba189cfa509123baa177c601015a0c4c77682ef200229a48194313815a18047d742ef985a12247d34273803e18948b841139c522a1c735405782261ce434386850c9e09cc350875b22be443c02b82ef062612ac872846508f603b42b383e30d820f144348a5d127a0d943f582d30d661ba4249810302990c4e02b82ef0e721a141d1839d0cfa193c31d84a321860c4c3198aed0ad10c4e39c86a113ea193c33e875b0c7618dc189813305a50c4e29e87fd0cfa1a8431d8f430bb63ac457882b11c21015e39c86a10eb60b4c39c868502260e7434386a10eb6457c18985db0ace18cc8728c0100ae04cc578800886271ce4089839d0d0e) (ReplayFast.packedGroup 6 0x13417e8087004211e425580d9246a02fc33084df114245d205fc2fd066602fa06ccdbb05a22024018923514e6205c43640878c7236ec168864f005e0cfc404804d05fa00c457b83a9157a262c06184ab07f2441c17a83330cc20aac92382091bbd013624f8d29009a021c1ae8af70f5e107435340bf81b20bd48f9898b049e1682026c8f305821c8c36f835d07523dc452e817d02b207d448f402f8d42193c2b68dbb05a218e44428353017e02e40618441009a0cfc07a813709561dec23983f9005e198419c833305ea1b1454a88f3105e1ae420c8d3a81eb11ec25580f90e264862026c74b009a03d2068c64f006636ec168863901a2344c1a790c906a609ec13b8f4484f736ec1688d131bde3c147818261877600c2068c0331b760b44068824980e601c405c89a081a300c40688af71f8a3c046f783b51e09061e7818f05075a3c02048c4ef03b2179c1b7855280670244019414181f2301209dd28906350246350864f0ada16bc33283051b760b4431c809123be185c282850702761d8422f849101c2036c7e78bdd093a17ca09dd1df0a0e36ec18282d114b6185c01886a10c9e15b42cc863902ee273457a81e7030e017409d853503b2381a048c6a10c9e15b42d786650b320c146dd82d10c7202441248af506ca09840a0893284c318e4327856d0b320924018805d027612ec62b8a1118c50926018818700ba0d6409dca5b0d9604ec44b81e7157e074c70c41879266231c0a0cbbd04b9024635086650062193c2b685af1b760b443b0845d07220504048890d098e2452048c66508ba193c2b685af0ec200c425d8187183a2f3435f8090830f00c425d8391098e2fb40ec889304c105064958c57182617fc1ac81d904c100ce01986a10c9e15b46dd82d10282061c2dd8b31006224dc6118bf1096a0d9c08584ef2685061e0a086a10c9e15b42cc8dbb05a234dc23f893718de308c54781d90216438c4c241418d42193c2b68599028234dc6378d2318fd0506350864f0ada05042dd413b94b61b2c44b81e70f623862048c64f0ada16bc33283f306d21d8422e839120ed00ce01985711b760b44350864f0ada16ec598857b0276074c124814101224b844754141860a1a8413d82a6812315c413d80910c7215c4327827b21861a842b685bb028226c42558637157a00248e741419b761a842b682d1173e061c33382b3056e2ba48e88b9702810ade94480d90db90926019857b0ae211e42e68dbb0d42193c2b685bb060a18b4153847b0c6a18c41688b310c72092447c83570fe2135c6ee9169001212848ef42498d4236ec2b882b708f21734251864f0ada16ec182862d054e11ec1688249012302448ef42b7852a0ada048c505012109262b682490cce1b141594091860a185c96d8cb908be024419e45cd81860ea22bdc5710d42193c2b685bb04f62d02159c03108ba1aa40fa80310ae203447528cbf1ff904ee6dd82d111ca00c42b8813b1b760b44350864f0ada16ec5988a9c827701746dd82d10d42193c2b685bb16620c1425a810b0d960a9c09d91df0c2e141454c860b119a117c06d8c51052a382209dc45d14aa1732019cdbb05a200cc15985990b6a11fc09d8a9d157e1c0c472419b8e3604fe32586cf0af504ee6dd859905a2074c32581f5277e066c39087230da61c043749223043224cc09d813f12951276137860d04c900ce01986a1059f0f2c39c40339b760b443508639056616642da847f0dfa0b3c44b809f00650b3e24e81d9122a2f3432581f5059d12762b887031b16269c65f849c8e0707d432581d90a4e042c8d987990af51bf66dd82d1183a24cc0858c7b18e6230c3f38798859f179c6a4878b0f2a1c9c3818707059e086409d82c28dbb2e7c8ce81371366061a1fbc01f0026449c4ba427b9b7609ec18282d1221e000c1fb916684ef03bc13b88dc8d97296c1f24173869e26340b946c99dea3be41d68ef68d831f1c1a146b784f62b8a330c6610f3e083c1048eee8cb3210411e461185422ada0a0cf791c0e050476c460f964618444bd42cb9b560c448c38203059517e657390e7093d173673290e71e3d14569038c810a2a46ec3928bfb0ade313228acbef188231d44dc8c7c8a1f264c26f44b18a4e469c0ec859f1d9d10a66fa8f1907763c6a200c4f1021a009e0ec82c51c16009c39143dda31a3b22006c00d01d50d6625d84b518250cae4f5823c861b282459842938396040c518423d82fe05b4915806182da05fc350810913de03544aa806100d6290446981251d0a1e5c390808b08e61ce43698a1f275e12642cc884f149105fe52b811b91c20182084c06102060b040b680d500c2040c0358a41021228b408d8124821303544aa8061020601ac52084ed0e461b7c0bf808702da0cac186823d002a047414988d30ed20422186c7070e4603544aa806b148213b45118a5706b229dc186435980d6290437d8a09006228d436e90e114b10cae030810301aa25540358a4109da1c8c36f817f0df6012c11e8a1f0656100428a8a3509ee2962195c70701aa25540358a4109da0c36505867a847b03544aa806b148213b4030810314b219ac89d86fd1a8a1ada0b6c60f14b1035606a8a5121de2964335806b07ba3a04030411ba14648ac52b40d580c2040c0358a4102da27ec06a88d305821c6c38391f90f8a42cc52b9391141e))))) (q (q (q (ReplayFast.packedGroup 6 0x31e430080ad243616e46ab900303ea294a01ac0a106e611cc9af800701921b3468791430f92023451180a107060d940a0800708e618f41d18035008a0f0c34287392436145201ac7c9276e288c1c183650c9e00d464040c9811a0dcc0598750811b02841b9838308e64d7c003808d249a1d3a046c141070611cc9af863d0f6a02340998115078a0532046c6510c9e18fc3e49143276e2c440038141014202340e5838306ca05bc06489c317ee320401a818702fa141c0d54035956a0b5481b854d006a2a2a0c3c6510c9e32048a187c913860e0c1b2800702fa349c351833b068505f62e3817198b2310463e877d16390326588831500ce0d84422408d86e60e0c1b287c9003600649f083a302e20324046800e82e311cc31e817081930ad4327846d10de228c44780c9116105c615e8a1a828700949dd902c81430e0c239935f22861f248e083c501420fa40d2814d0fd60c9c9038e80814302841c187c908e64d7c8e083732286001c7488143003e47640ef87eb0c2e0c9c90387f4828711cc47e40a1878a0f0c1d187c9144602840a1801b017a11c441081fb064a1ce41998de5103d050e3e49143073e02840a1847326be104c239935f06e64eec00f822b23b20be20a1d17b258e329c6b7826481431f24511839f0746181c1e283c308e606a40d284ab0c9e02b40508a56828319cc3e48af5276e000c18f802f22da0e8c1e28a2a824f38b41544045824e011209dcdaf0a81049e00a837c82031be489d40fb8b761d6a07cc0251b92048207acad7006103664d2803081a30e0400440bf94ea361407893d4814700bc16c40a19c360a240804073851e0a24133405d824a00ce3338126805f08f401786a10c9a15b42d980331b760b440508031014601747d88d1300e6439c0388e2d0b1a02dc00a86c903f2061c1018f0f1e160eb4786405d8d4219342b685af1b760b441d28639017e160402e84730956343c3ac92370e960e9c090801911ba25d488789e303de2b8a02ec0a30d4219342b685af0b6600c46dd82d1024a034402e85351bed03466dd82d10d4219342b685af126502fe05186a10c9a15b42d785b3006236ec1688639173e02fc092833f01a203643b481e70a46147c0d3801302824a742c189330d7201744a18dec81b336ec16886a10c9a15b405180bf0b5e16cc092803101b23ba41ac84ad122103664938c1318660d6448b40d18b5e16cc018839101a2117447a842881a30cfc1d285b3094e18e428e919b026e11ec07c8250817f49cc6dd40a38d4219342b685af1b760b440818d0f118902860178033014636ec168864d0d4215b42d785b30c72028423993790bf207642cc91b30dfe086410d84731a1e1d6493085812412476a050c1d91b760b4409282210142224c1c88df51c5a3bd2050cdbb05a2088409280bf014219fc292833e817f1664018836b1a46309a050cdbb05a216640188221014204942cc8dbb23ba07648d986e305a218e40a182c50e421c8c36986e90eee143454c90ed232d028605088c881470764350864d0ada16cc2cc8dbb05a200c402e8bc51271028648a88c709e2009a028d3bb057900be01786a10e7211fc028408783b2074c5444051805e1a8439c83cb1b760b440518033024a021c01786a11a6e193c31c833f01f601440f38661251204dc00f802108f603e464640518c7236ec168864f0146021c0198125067e03ec02886a1005e34dc00380a1066602fc6b48a951db603440fa8317190503460fa8b22817f36ec16881250c72193c19f80fb173e183c6dd82d1024a1a8469b800701420ccc31c864f067e03ec5cf87390b3202fc0ec82c10e421c0414e821703ea320c91389d681430d0c05091d0817f049476d81f518dd028e6dd803305a2049404386a1005e1ce42cc8d370756034436282c10e421b4c05f8237014639cc32e83c3078e036449781f51bde3c041ff8f0281b339cc0ec8deb10b602442f38d491225028e6dd82d1024a0cfc350863904c6001c19f80a304be4bba05fc6c503ce02fa068c6a1059e00ba051c661040207f40ff865d02e2005450640a1803e48840fe866080a336ec05082fd00660b4409280870d4200bc39c8d370c9e18e402880a3245203441e583c3073a0e7c33083f71d5a036417b8669173e068c3bd40d98456363c0f840d185fa1a843278dbb05a20e7c1a1922905fa3ab41268de305ee18d412b40a3806600bc3508739010e36ec168812500a2028417e86730c720ccc76880d907960f1c1cf831904c6038a028cdbb01421a8469b873903ce014419980d880a336ec3508d3703ce028417e87390c9e0b4431c92290146014417a8b9f0bf6034406cc3cb0cc103466dd81e705a24a541438f290d8a02fe1898ed880a318cc15c83cb07860e7433089751b1e0142051cdbb0d4234dc0f380a105fa1ce416882f7066e2e7c3bd83cb0cc2352c3628313197e3bea050c20124720a5419b40878066021a017c033005e021e6dd82d10206343c110402f805e07f40ff8023018a0ea2026c0a10146001c0b8402f8c9e00cc6dd82d1009a0924017404d9f8a04941d48abd08e61c5a017c64f1b7600bc02680071b761a842b6804d067e1a8445085ba809b0b4419f86a10c72013409b80c3075204ec1ae404d80422e5c1d492950cc100be3628dbb05a200cc0688809067e00bc350864f0c72) (ReplayFast.packedGroup 6 0x15f203ec25303d101ee7dc813d0b7d01e63518ec7090e075a03bc09f197101d62f78c4b0779012602480750652003a03ac04900ea191432b8067009101d642b8075009200ec44f40758f761c74376804900ea20cc9df811a80eb012403c8077057e0b040e5810301d603c486f880b19ae21e2035c1250c7a476a024c08310ae01ac024883280d701ac041816c80d701dc03d82a103a60912024c06b00f201f403b807511222044024887b196a1de43798cd6809322d40248075113a1a7c035809701a501d60248895116a1a7c063807d00f601d43d387a50e161bc404780a701f2139c97e40f9916a18e4041807900fa01ec429887f1a36490441e84f326b22192053c5ef116a1a7c03a87a70e1618e40418ce9014d023e03c807d1106139c3f984dc80eb17f445688b500fa01ec2ee8b091149012606384ed010622d4035807500f201f403b881b01f2224442e8cbd0dde1bac36f817b225244d4047874308ca119c26e82ff10f613d432784ab25761e5c16082bf065e1fe408181cb053a127c099826f06a601240a140f980f201f465e86eb226a33f444340c780d6202a053c07900f6212468d885680d722d4041806b00f201f444a88571172221c67e84f70de21f8c6cd408f80f201ec8fc808f10a6224468d883c811f47e489a807900fa01ec67e82e9109901ae0358307011e1a7c05380f8811f01f403b807b0ce647540478cc302023322047d1d5166619cc04f9267052208d400180c50a0101ae34f807d00ee01ec03591d5245a330c6bf9195011e1482035c08323de047c063806b08b6435409d8181222201f403b8e9482771a340c7878f2506091c2f9411f818e01ac96d91ef0276060c0b8811f07a6457a0b8c301033d04ee888807900fa3d2a08fc14d0d8a1fda063c69f1dba01ae34f806b25b6206c8af811f054e157c57a80c6823f457c2cc806b25b6206c03b807b023e0fcc277876110ea209c430836918bd047e435869f0c72227c3f08833023e2122035c3011dae13d403c807b00d6209441188390c920b9a035c07900f601ac41d884d1136205208fc07900f601ae94081d300d5040697282a281f318e496d88971036031e43c84ef10d5025e91991d4810700bc45a4051812e147404b8083275e2bd49db80bb2316343c99180ef06f64ebc2f7806d000e11cc31e90c90952110c4b881cf00a1025e0418007275e2bd401a93b701760dec2f7918b1a1e01b4239863d157a129429c897111ba073c012408381f217c457a803501060d5420681ad0a39020e01a806d01f2343c04181010a0e2eac003918b08ea01fc0ef8481031a141404b80c715ea105405d852d0be2003c55a842b023e14fc16d8e53207638fc1dd9038823f194468780350c7a237408f91090519040607c8af5082a1472041c0bb01f217c4003863d083e433c0078082817719cc56a408381f217c420f806d23162bd401a80072646147c90c92bb0cfa040404180bb017a4d243fe410181f211d42f8803508e618f41f78143063e2ad4215865121e604ea07cc0350ec101b6239849b02e2450c053806d01930b6c00780c880db11cc24c835302e220645888473093203e408b8103014e00d431e806d22a60bec26483bd01d602fc080406d8ca211cc003806d085e045c40c8025093200d40538959106a1eb20b8c4730932045c003806d085e05c40be8819028505f62398353093105c668183530285047e00384730c7a194445382bd0376271207cc06d228600d4239883f0c46443c001917d249e394c25583450592278c3e381930ed60e82053c02f07ba2bd48a18d0f08e6193c1a98117000e01b421780350c7a034c45d80f90286454c6d7873d099218a4186406d88e618f40408d0f023e045c0c0806d0c9e2bd45c7835301a600948a98685027501b66878181022e047c0409143006a11cc31e835f02e219445f480a700da0a044538187057a06ec6d782fb0a8217bc4158af4814f001c687818106be020408f811702e22fa4053800f02fa06943398ab51b4106960408d0f023e045c5f48651030211cc31e88a7030e0af40dd8222830f020408f83a5277505f68c0831f05da229a053c0a7068e23fa0b8caf51a1e047c01a81711a520d4c8648a43072905c68a18b9f010200d44d88835039905be35285928283214413340d3800e14b401a88a10ec102860fa8c5c811b0b6482c40358746023405080d300762bd41c18035015a180416c879281a7023457a838318f22bd41c186451096019c06987c9240e0d9432b87bb0f1a125a090d25304dd034e57a838301420e1401a81410c7a343c351851f01a604842a184a511b9034e050808d08210286050808d006a0b6c57a87c908fa142c1d5800f098602b430084c10e2a1d5c9db905307820f1482d8e4d01a6109c22640c9863e0bba050c00f0142023457a838306ca332c3e48bf719021be490d8f468143023401a8af507061f2423980a117ee2fbc62c84eb26f244ec3378c408143315c49984bd12a5023657a80350699011632783c305a6134200cc01b003203e201acaf5000e1f24050808d144600d401788b7008a477c35185070a0a4a4a022c7c9228602340228383144600d40178bf71622270c1b283a31902486c7a38170808b00d401787c9011a288c050837307060d94239935f000e4f843a793bb043a08ac1d18ac91902)) (q (ReplayFast.packedGroup 6 0x1a2410640338062001431d8639041e4ccc1708dbf075a373a002c63b0c72207406583cb0c72375431d921b000a010c6ca8dd50196187430c85970b923564108823c800b032c344868b041200cc31d81e70082328c30f80430242058430c84ab01960824344868b006618ec0f38041194606e4002814b00d200e2019c05d01ee00cc01c80cb07963752019c05d007200cc06583c501ee18ec31c8d591b7a152c63c405d8072032c1e580cb0d1618f408c805d0d12010c345819904de00cc31d863904ed066608c86670195046601c80330412032c021863b0d161a0c31c86890296336467081190422292c2a583c519c900e606580430d161a240d78039033106be99880ca8333032c8b980cb041206640a580330d16063c0d781d707ce00cc31d86390afd075e0218cd919c2090c73941af8062032c31d86390c7a2b0454f888106d61e2467241998066082406580430c761a2c31c863d0d1238b488f83e104de232c1458276806718f42fa820b09ea06640eb8451035e00cc26c41af8416066408181af00d3032c03482090292010c34586830c7202bc12086c083af06bc10582090196010c34586830c720ad40eb87c7267106be0cc820b09ea17d431d803101ee06bc5528990835f066407b80cb008618ec31c8d951baa16f48b993310ae2161c6668d59035e35c20ccc209019618ec34586830c721a240cc803103e6052c67684b304ce170408c42678c7618f42d38c1c83e7032c3448e2d0a4a288a0ccc20b09ea18f410485f501961a2c341868903e60a2c676826700ce046422883d30a460662133c20903e60a2c10580cb00861a2c3418639029201a413382b50f8e0d0c0574267841207cc14580cb0d161a0c34483cb023107ce10582090196010c34586830c7211141a181f30067032c345863d0065082e104820b0c7a032c34580330196186430f828c8417032c13383c904120a2c133820b04f20a2469e863d091234e460942898516032c30c861f05120a360a484aa851333b431d863d05ae1f3213cc279051203dc672428b819618f40a5812485130f1406542798c76372c6a0831518ad099e105863d019618ec018813d04ce09e43c48dbc84f318f409e863b1b9635041d78c1306d60932133c2790195082e341851e8413082410592ed1b59082e1e580ca8413082c06582671b5a09e46d382091b5109e606f843884cf00c41078da3076636a2107c0cb0c7618f43c4420b9a5a032c1e480558c7618e42e086390c760152104c0cb1d4a0f2c6d1815b875a00c2065c63902fe056c065863b0c72083c1048c9b04164aa465942098c7618e410a8209255235da107c0430c76032c0ad86391aca082c9548d9882b7032c021863b0c7216e490d8cb31b3235dc104817e8197010c31d868b0c721a240ad85b9243608046598d9904f2032c6ae8267041e27ba065c0430c761a2c34481b7019509e631d823703ce010c6cc8d5d0472361a109c23d040b1ec4476415b8426056c2c58cb3047a083c1028d5c8427056c021858b1b31056e021863b0d161a240ad804304f2328431c8d4d042605fa13cc289042a09e2144c0430c761a2c344823d0422056c64b42798c7205fa106c0f70231082e021820d04163282102c0430c761a2c344815b836e0a3c065c53303cd010e31d804303ce032c13c86390c7a0a24102857f00762a5c1d1815a85130a2413c415b8c7618e401885c105c212cc6ea404384ea0a2c06582af14f609e431d86390b820b846d682d9051a3ab409a932708c2373c20283a502b61a24021428d874e09e2145c0cb14f609e4033827505160e9c756428b8c7218ec2e080310c7a4c9c09e8dd4851318ec31c83a305c109d61d18278840b18ec31c92a91ab9056e018863b0c7a175c13a814c819708140ad8aa70d121a2c0e7925904f20a2c79489210536467c1d180ca840b2a9c13c863905aa367c31d861d0d16186c3418689001e2ad41fa828f07b24aca0add2590c720b5431d81e71aa227945f9843f0622367a065c6390c7609cc11b863d006217041708dad1b9e334465982dd0762252409c8dbf040a056c06542798c7618e42dc863b0c72486c13c86390c0202b46ed428798e617dc63d427980ce18046ed82790c760c5463742798c7609e42fb827b862a31ea13cc63b062a31ca13bc57f19b1097e8b98b2484b317a49ba40a78ce6029a12bc1d92325094e4ab82930361011e0c186a316822464023811e84a30c1c227424f85623f1a126c5cb138d09261718b1683a32a740e88c1c827b12cc09e4187830e298a123c7670cea12c2122c23d14ce3fb480d42238cde0e3210dc1e7080d086611784af0c2506360d581d30319085e337913683f725bc1e641f994ba019c743934483e3096408741efa442043a0f4c30512b63b1a0ebc06905b107364e8834b183906b66878aac8357179456941a78ca625ca0d2c979108d067e4d78e0c822718d43d5408f811e044a0c9ccf5236a14f42b381c10ad106364b2834b1535061e2f28b26830700041de41818fae14da0bec1e7144505ee1828b0f03122ccc39641718c760d0209ec4b91825012602487b282770e6c58b4073a42a01ca08fc5ef000209e208dcaf316b1040608684c481f30ddc59040c785fa2464126928d0e59029e18092da812f042c3f3408f811e082410a8ffe811f2a4c81840838242) (q (ReplayFast.packedGroup 6 0x3c40d7807700f2447c112407780ea03c41de85ef005e01dc07480eb129a047a03bc075103211dc1de8047055a199c112407580ea00bc02382d90dad01d603a88190d36477c283833a80eb01b40178077008e0c14351820b021e0e4417085c102ba3e92023c621228601d4023807700fa024601b815c80fb011c03a914300ee0e4431082e10b823e92023c0750bde0ef407881af00f2011c04984cf08be434203ac6210c2e114c8ef807d0b32019c03a85ef077a4b2c2a883a3015901d6310861704aa450c03e806700ea02fc2238c2d18f232145fd810909de0764048840b1b0101d62cc836500ea09da03ec61700fa17bc1de862b01d901f613a91df09ea185c12a845308b6450c3108819060a09dc18a81ef021e137c59b81db004a06f40db807d15c61544311830b05320a1c9a085971b1231c203ec305166e20643518147023201f412d83fd03d2246213bc94118f109d630b83c1078e3e92133c66b0e12471c24a422d804602dc1164263803e174a12ec10d1a15094e0338450849b17c40a34243800e03da120d047208213547b0421184ba2afa107c14d0d8a15aa0bdce0109aa3952002c00502f505060028140841b00144b8420b800a1242104c005156507ce0028a1a83e300141ab41d7800a23da0e8c0050b11073600282fa80b3001402c41c3800a2c3a0dcc00522a506c60029362835f00147ac41ad800a358a0d5c00512e9069e00291cc833300148614187800a23720bbc00524050586002911482bf00143ea4147800a43b209ec005038504be0029116823700146d74119800a098a083c00521e5040600290ce81f3001486d40f7800a1a3a06cc0050c6d018601880610072072c2d6895680bb019c1298036807300dc075803900ba13fc522880708c5017601b80eb007203c4033803100ba2974004813d0cb61eec588800f060a2c5436a8187062e0cc204bc6130d610176002800f01d617b4587862d0c4618ac31785a902ee185a01cc03701d600e49ad88c1148900ee32286550f821b641a589db13ae278429785f70aed00e601b80eb006200e425986530bda4ba41b280670cb61eec3af91ff006500e611e8031006e019c07580390cda003c32286570f761c7401d813d030606ac07c403b806e019c07586450cae1f0c37d87bb0e3a003c61793bf153a060c6098d1f006500e6613806709660d2c4ed4037801e00c401c803700ba00ec04b893516c2308204bc03b155a19ac32080971222241c66080cb89c600ca04bc03b155a423c3dd809703a1017601b803b0ca600c447484bf035a040c06c81b0806f00c401d8873006e032c01b803b10e600e401891df09ea01742598c1c80bb001401d837124f6233c91e85df1aa63d645034037a28600e402e865305c200dc47380050db60c140d88103031e03dc58784170c2d03de33581f880bb0b3401cc05d007600e401880f7020e040452641078062041c01c805d01ee00c425c893119f1041e018803900ba03dc01d8a3b020316b442a40f78076032e0658a3b0b5a0932065c13d0076032c51485ad0399032e01d86bb13a1017601c803b0ca6017408780cb05b24bd4716806d00620e4422e8d908197450c01c805d0722194c01882e108ba170401b85d680bb001401880390ca617c40658c351a9e04f402e82e10b82239c44b8f950faa0cd40a38f57051e057a065c0390076194c97a82e10b82069a01cc03900ee019c06591510f761c740808107020603da083c0050ce601dc3518303031e098c08741018072019c06580770d460c0c0808103031e3a3c0f889190616133c6c484f52619040601c8067019645443dd871d00ee03de58282c280ef001435183030be2010c03b8897013e256434e8b3303d629ba065c03b18f500e635183030076019c065864512ae475c0e58103119e00e451140cb80ce1a8c181803b0196035402190a1006645440d887bb0e3a1ccc1bf810309362c0206ac0671429032e033803b139e45443dd87b9212a285439986410d46010c4bb80330eca4df418b92110b9e134a01bc03723623eaa02ec14b05c217047ca4037807600c425c80370206052c0a289a30c2e28ec2d681b0806f00c468784b300763072019c033005e032a019cb590196313c01b803300ba10ec07b405d989e4dec02e80d481ef450c52e40d5806600dc8a18c3f01960f8c6278c3f02020c4401983ab180e12b406a8c19155603c407b8bd8820330dc065832900663b5c08084f50236461a080c0f123de10f420480ba806f313c083850b006e04046274107820e313c0658c370d3e123448441078232041c6034119806e313a083c0cb0d3e248c0838c4e82170c449f74107891a4b72080d1fd262503de9ef84eb0a2d012660c823c806f297418880f70202243c361866b0e3a1ac41608107057e00dc0e585df0fde0c4432480cb0ff6033419684f913921d043958ab9009211a47d185470a622474585891e82034c4c0858c0681ef0c44609891b0e3e4b72065cc4d001e313401d8c4d189e019c8a887bb0e3a30fc2358033189a03c407581cb189e01a60338cce80bb1784623405586d600c2019cc4f138200cc5ac9313020604346878c06808700149ac4039a142126a019c02f006631340978c3e806700bc62689c100ce094c0808c06800b09d431d863926660b8402a80cb006644cc002868b0d06) (ReplayFast.packedGroup 6 0x138c4be4215842a00ca125c48b0c861dd425b421580da03c4023825303d2019c12583650429092e0f4845d00ce03a403b848b0495094e129827b8746085a129c571015a011c03380f100d203a4059803987b609ec01c919084970f6c1f5835b20e5085607483db096e1d3489a80b3017e4a6c03b408b811641320dacd7300ed068e3bf80ec83234b4403e40a3821e09e43ed407b95e201ea01ec1192275004e8fe8013005e07ba009d1df02060c140c481a319721a8c34b861700260d0c92d81c30f3600f499d80a30d35004e65c861701b61a8c34b83050312068c02388190632064422a8d25002645a20c8ccb90c2e036c35186970d3600bc182818922e60b6422f814d082e46240e141819cda1ca4702408ba0ae13547b140598782022c21b859900b2432432690f92199022e2cc80592192193487c875b08e6343c86584030c05016602c8385071e0b8202cc08b07120e0c8cd82a9056a43140c091df086e117c05b8059036a036c38c85da80b3022c1c1838903020aa48ef843708be02dc86485390b32229c64a805883030b540458383071214ec862837b05520ad42cc80ef15fa31540c0901d051638c2045c2e1006a08f43e480e9079e0014154844706ca1e3c03081d50116031c1298272811716642f5808b0ea61c14125829d042a29ac0c88de0855343241d181b905c108b637a82da83730e0c2c84163853208f2077c16305023e5415a8609045a0aa421a8353218e440468784731cee129c077851f03721a143518fd71c76014410942a982c63e54304822d051639dc25390bd0066390c5cf8ada81cb138427280e480630ec401842a3877200c214cc5a500610a562d5803085270ebc0184291876e00c2146c36d00610a2e1df8030851312b40184253805e104200ec01d04a5059e180816680b318bc02c42878ce2449213fc04700a109ee29786470cd6170c23387310f4109e601984e7018d09de8128f5d09aa409a13acc8900cd07ce26f922103e6041c15e425b889200c20b3c2bb02cd0956325859484a7008c1c54005800a31e210dc005043508b6002893e844b00141874219800a1be210bc0051901082e00284fa83f300144f841ef800a49c20f4c0050809076e0028940837b00145fb418d800a242a0c0c0050cc505f600288ca815b0014056415d800a4d420a3c0051569047e0028cca823300149ea410f800a4f4a084c00514e903d600288b681db00145bb40eb800a2f3a074c00517f503960028be681ab00144d640c7800a277a05fc00518d102ce0028c8a812f00145ff4083800a30c203ec005165901de0028c2c80eb00146c2405b800a016c9c98c7880d3001405f4067800a3212030c005159901762f6837908ad00ee15d87aa807313dc6094037a2e60fc4041400f958a0a845b74005806e0014191805c800b00141d18061007100160028a5d00ce00ec5888069001e29e49a2400f81aa001401b8067001d01a606a803b000a00dc033823d00d2003e078800e80d3019c45f87c10f721b643938075158e01a457f8ace80eb2c443228a5d00ce01d45938b211c561b5203aca5d0bca4d12034c8c314c900ee01b8069007603c407580618396018201dc067000a003e45f87bb0e3a003c033803b095e01d2034c00500ce08f445f87bb0e3a002452e806700d21ac410c818d00f901a638e866b018d01860338956801f019c45f87c10db208f44de8c2701ca308a006c0b90ce60602002c069070e01a401b809727d200c40348037012e4ebc03b85ed001a003c01c80610d46070c18280050c4e49148ef835107ca443c2a884b307be1744615409780d200dc9d7800d00ee1b5411e809701661eec38e86b1018f19b49df8aca8167019c45f409780ce025c3dd88be812f19dc36a89e11a1230ba03bc069006e060c0074069806e03ac0e5800d00661fac034800f008e1c345fe800d05be42da034c069006e03ac329800f0d460c1459b83d5012e01dc2b081af01ee000c4cc917b0149025e18286a319f632e404b814b0d35025e16c8c1680ef01a401b80eb001e019c15481c30ab615941828b370d46185c8ef86971a4a168c0c58cb9266e068c8fa8747018e45d41168445085a238c07a4069801a00cc38688710fd61ad2006c06900ee019c8a887bb0e3a19ac01b823d01664efc0068b03012e04344b340b380ee00dc019867900ce45443dd871d09c6085c0594069806e003c0c180eb039601a2059c00d136d01de06a803700664ebc059936d257a11541eb807709ea1472059c03701e217b403391510f761c74007803924de001203bc06722a21eec3b882530c8626f201bc0b302fa01dc3e4803680ef019c18a80e901da01dc9578c7a80ef01dc18a898281db0c5460e40e99d0e02ce13d807700ce45443dd80b301d20c544e78315160e306a074c035006d02ce03b803700ce45443dd831513a21c7485385130f922fb203bc00f006e01dc02386a31dba0b3203bc315006e003c4258077059a1f240fc4077862a31cc019831518ae0c5401b806704f645443dd800f047a4a4418580e91636034403b810f17da02cc0f58ca90c6a1db460e4077862a01dc3e48c1c81d30c54715872e81671ef4183831509ee4ddc4df806d18360f6c5e4400d857e072c006407d8432370a03cced5016501de27084af04fd01d66ec89ca808f011c03a85ef077a)))) (q (q (ReplayFast.packedGroup 6 0x16600c803d83de09e408f803c808b03ac08680d4806b192406640198032011401a82e10032016c036805880b70064022818d174e00140fc893a80b32bd41b28279008a09d400240539ede422426a9082808b343c9d78af5008a006402d8053006a158c2b2808300d601e40dc805901de1ea4093822c80f3023487382d91c8a0a2c82a406b803200d422381e90c2e0b6c18f81471f2a0a8c81d404580a6011402d8492808b006402d8053006a11cc036857521ce0b641408443042e16fc022405b80a6006408a8af506f6016c07a8af080b700640299143275e072c081811f0145014e01a8019032a00640298279020601d408f913a80a70064034805300b62874081809680b7450c00c896b0032450c0648053900a00640418af50abe00d48a1823b042e0b64022c1631f2900d61d18019006a1f240878217064600142dc921b0a4e0064002821303ce016c2a78d5f22861b4c13c86ae8033006468740299f96098470a401d93ca274c1fd843e8033193c00e8045003200bc239926105a601c4140875b034e16ec2c0858b00d601b4158832a803b011400c802f0102007434f87610a3e010c0698505063e1ada00ec02f0032020400e8079022a04742398cdb0c9e0e9401484ab00a602ac0bb8af480a711cc3278029095600bc00c8081003a01e41d291b5074e045408e8cdb02860c7c57181a70236142406080b524b201340eb4029805e0064040801d00f20e948da83a7022a04745f4800708e6336c022864f0fa604d40a284a71b8e1d6c07c86850cfa36c42c581bb2776384c0a082a5006615cc13892b7011638341308053063e2a144fa906d22c23d9c8338aeb0051007608e847319b6011400c864f017a007419087d301f5044e72f84d51ccd02f602280190ec1020611e801903ce193c01780810d3e43e457a91790a3e141415890b51c11020605e802f003202044f289d3087e1fec082c4f7006502f601782b0810300640f3811d008a00bc0408145029601bc3ad88db08663cc2040c01903ce38241a484730c9e0664097813d017a0e948da4045808a11fc39c404595ea19f401a80190c9e079c01782b108e601149a9875b03320f4419540458cfa00d400c864f008a079c01782b108e6197c0a583a303321962022c02f008a2bd200cc01901020c3200cc0810c9e24a42d78539074a1a1433e86871a1e44142b3856900320702040c64f005e020449485af0a721a1433e86871a1e064c2b481cf102502062398cdb275e28243278af51a1e49841bd811506421f4c6e3875b0d0a19f43438563020a00bc0408af506f611cc66d8d0f24c2193c50483210fa604d46e386870eb6155c33e80d9022e06642b18145056227ac08941179a1e04543a882bd017a0692089c01b10ce077c4fa8f8e81032bd41bd847319b6193c040875110ce327405584aa80cb21b46ef826100c90416242820d004903965a385e316e50266968813a812f08640c84093a57e019a041c6730126070c041409381da02240598311183205fa028c03900a2002202dc2d904350146028805b012602ca028c67303860142049c0330112001404980670cd617a40ee90b709c640fc07540938072024c33985f30385024e03384e5000a022404b809303aa05b204bc36506de2bd403b40938a5219ac2f4879080b71a1401c805a811300e403040838072002203fc28900ed014601c8272808f01fc4ee403980ce024c072804700a233dc0b28bf31eae00e400285e1006602cc07680e909ca4dea028c0e5008e01440418669043a08a401c800501ca011c04980330212025c033816502ae340c459808909c601da044c5291a220f5c07480891485020e0198083012f119c03b40838072024c178803302ae001404b80670ee61784294909f01d21cf40e5866f057e1ab438d84e30d56192404140978072024c178803302ae001489480670a520afc45981cb0e7a3e8c04b409380720014180803301260bdc10e80670a5225640b787a12252375c804409392b20394049804703520c0408980e50126026401c8005008e019c29481090066340c0da8167020a08740b786d10cde01dc27187ca813306a4023830101323c9c08b87aa836b039401c804702120c2c0198d03028606d41d28067042e02b41548252836b09fc072411785d62fcc1324105803e045c22582628127256407280470602062c0498a01020a117c28e416f8b1e03a2082c0e506023d4c08280471a060e740ef4105861600cc07280471a0600e40028301018620a44ac8f53020606f40da83ed2776050c17c8105022e019c10e82db073205bc120825504f602420dac30101ca3d4c4ac8033008e340c01c8023004201445f1839d01220e442ce85b70a021cda0b7c0970106082c272829e81cb00cc03381b501ca02cc05f84f700720014294864902dd06d64ac80bf00720014059815700ce14a403684f70cd601dc3248467225e1cea0b7c0e907b6266c233806d00ed00e6339806901e2085401981b502de02cc033824b042e02b401c80e8849703a4033807707b60e8c0f4824b09ee02fa0dac033042a019c33680f100d20c0415580e909ca19ec38880b301da01440da869506590aae2f780e909ca0f6c336856f0d661f2c89486f10da217542ec8615043a427c15f815703960bdc8d482a4855319b42e184e519a5094e04b80eb0c8e) (ReplayFast.packedGroup 6 0x1962004c0cd0036007c00a8be9001206fc0314009803218d400480ed0036007c00a8be900220724251920f02c9004605c80b5019a03ac06a80330a12006434386850012062405b8023002a05d48bb8f4902fa4adc4ea8010831302d41fc4009819a006c00f801517d2062407580d50d0e1a1405a91690322038406d81210011064605a801f22d2033407580d50d0e1a1406680b9016a02dc00f801b002a18140048b5b008e467c9b041898c6a03ac343867d0312062c06d809503e2128414280110065063611e8aa9011e059e0b382890229060e3d1813a83032494635417f83fe023419541198166046483b9065022a0a2409941198166039483581971c9d039608a8055023100e601c9078805f00bc072401d805e00720bec02f05490036017800c82f700bc107400f805e003a053c02f0505000e053800282ef2c24001400b805e002a0b7c929000502ee01780ba82db00bc2c241678a06000a0b2c02f24c9057e3148002819f033c001415d805e2b920acc02f15f10546017829a829f00bc553414b805e27d20a3c02f24b1051635e8002828700bc3494141805e0c2209cc02f270504d601781ce826700bc3ef412f805e28da093c02f144104963738002824710f4001411f89b6000a08ec02f270904660178b1e822f00bc4574115805e24f2089d0f90005044601790d8821f00bc46d41098a22000a080c52b000503ee01787aa81f31b8400140f59dae000a079cdc7000503be017878081db171400140eb8ada000a074c65f0005035634f800281a7193c00140cd8c9a000a064c02f1311031e0178b50817f00bc5a340bd805e263a059c02f063d02be0178b6a815b00bc18e40ab805e0c92051c02f16e502760178b6e812f16bc00140938b66000a048c02f0561023601782d2811716d40014089884a000a042c02f14d9020e0178b62810300bc5bc407f805e2b8203ec739000501ee2b187be80f3000c1a98c91017222142d78019072d015e02b800280ef01444da407580a226da036d06b1ff20b1c79d406ba2be000a034d1ef0005019e3ad8002806f00dc0f3406180321efa02fc29919050176011805ba77608ac3344053805e16141274029805e079c21f8585056200a401781e7087e16141588fcc80a30144273803280a3014460e823d185e00bc5a8831100a621dc8c282030d31014e0178b51059626f40018b09020a304a028cc2f005e2d442a2937b2492309a024c22113f9009e02a8026808b48bc001402f805e000a00bc25b156d004e47d845c80230044009801700720a4401ec1131c0500e683984d51ed5005e091829302f5004e00981230526396a009ce67052241e2008c1810e6e00c402940058c920c4408582070199000e00c80b300ee000c52e8011017e192401984f708ce099c0334003802e01dc01c80130d4600140c185ed00c206bc03e803d060a0a9c8ef9123215e019c0f6862f0066087c4b681f706ca0c2c28285a9000645d495b403d8072031c2f681af00fa060c030801305821c6c01991f902b2024a002c017000a00e4351801300ee00cc4b68edd00a9005e01e8039060608dc03b80e909de0044059866b0cf61c2c3838017011208fc03e40178022005a01ec07701d213bc00880b30cd6011201cc03d007209e400881ef25a2016a01ec03d0073012401c8050809301dc0a3805d01da0124030405d828e01f400881a301d213bc9688103105a0a1a02cc1f50d31004603a810900b201a406380770066004403e8159044a0972008c11900b2004202dc01100f9016608c80b30002093403481ef0652031c03b85df0c92016c29c92bd0ca201640b88dd904fa1c6c1b2828d0e4e4ba42d88f1105b2057c09c8f0f029a37dc02f811080b702cc00385df0c02057410b823d00e607d47c1405980fe02fa022c6ad225201849df823c8087006452e403f847a074c108403b8a6606dc2cd401784f207bc89d40118022042401c827901da4dec059401180b219cc17f88a10d4a016c16a806d00b6004401d803f002e0fa422a8074802f014400b8039003201d404e9251008604cc0a883cb01e60422021c03902d5005e1d18051000e005c3d5839d0a3a4304652401781ea014431982bb0572291c00b809d00f606f201fc051023e00e413c8f3f018d00ee008805b00a200e413c8007003213d401985070cde119c01d822302ae1eac15d80672156010c07486850a320274042839d028500ee03a8051000e177c07a85070022016c01c806d0032027401d80af007e04cc0a1810900ba0dd40e580ad01da21dc059401180a200e40368079002200fc0aa825f018d010e01c82790ce622840218109008a44ea01fc14f02d50046008851d00320144003805b00da01e40198467094e00fa01dc12924a200ea01fc039081e040c0358685039e054c01f9251036501ae01c82790ce62284021806b00cd004603680791346040c028803900da001c00c8133133a04a49078011023e020428f868504da1b1c11482268103014401c8279000e19cc348810080f30fa409a89a280db014401c801900b605f409282db1dc1016e02880670ce60ef40028013049a00648ef84f50066076c27e875d00b603a2035c00501220b845da4059803201da028c01900ee01640288083001200cc033866d0bda1a1403484e30d661bc428f84f50d0203a202dd1350d01)) (q (ReplayFast.packedGroup 6 0x11c7be81f51905011e95c8d9c804708f40328019185e008c0a28c7b03b201547eb80612089008e0228c6b007a05e47c8892501e61a140a78022807b014c0768093019a022406a80190d0e1a140a2823d18f600c4617803d00aa011c82240539906019c11e805d00da0a5c0378053008a01a2029c20100a603ca037d215040205b42cd80f280a71a1c342808b0076014a034d023203a01a4635406d83fe018a034c019051226f2032c019008a00c2031c23d00bb07d47be4013a192004a029c1e7087e014a02dcbf517fa17dc5f8404fa0c2022c0f381590f623f62026c09301d9011e568804f156100f680e9173006e3f5c13787b102b100e606e83f122e60572009c4351a52004a018cc6b051230ba016c311010500a682f815b2095008e69490c70835007e00f815b04c2390200fd0450062391a00ec48b04b6304a00dc01b1c8e00c486390448037056c13090c71c81005607f80fd01b100460118029157a14740118029157a005400d801d27762c440e281bb0c6a0ea406280c3015607fc0698d290176053c006806f003e0044016803d22c2297401c403d839a033a01ccb17045e19ec3d1870b04920b940ab803304ee08e455b402d80de04a40b4804d00ca45841328046803b008c01483a9018a2af406180ab01a634a405d814f001a0054037853d003e006c06c84a3005a017401c80d1025205340bd808d003a407201cc0d50a3500b601180290a7a34a405d80d301b200cc1d480c30946031455e80ab03fe003400a806f003e45a4016805b00c608c40e481cb0ac615840388869007201a452e8182807300e401e819700d901c6694841a80c7033c2f8824280b700b40148023075203140ff814f1a52003400a806f003e006c06a80e914ba016c57880cf01e207ec0bf405b81d23e44342853d002a08c40e4856308360294031402d804600a41d480c5018602ac0ff814f001a0054037818d00f900a6006801500de14f400f801b019a025c0b78c550d0a1a1c04881750ad2071c5ad81bb00520bcc0c640298d0e02cc0d080ee803b3e441308e30801b002401680df001a01c40118015003601a405c83a9012e00cc087805b03ce00747bb400d816e02d400480d701be00340388019012a008c00a801b277601a401680b90752074404b803300f2043c02d80d103ce00a41fc801d0842210c01f4095803e002406f801500d204a408780d080e3025405a80b7015a00b400c800901be008c00a8071013205240538097072e10cc0548f971f36056c7ce40a9822a0394291813305123ce41638ff6814f02e401183a8813303cc04ac02d0032002406b80dd01be008c342868701aa03a40908a5d1f2202540a283970dee2d1409d86710cf61c1c3c2825b047a02fc54680a704b22fb204ac00901be00b40748f910032035452e80dd0d0e035c3428121016a02dc05685bb03fe018c03d823d0162059c5514063802a006c00f8ceb01aa1a1426b86f7039604ec43487a2805b02e401183a900120054038801f017202dc011801b019a00b43028b5a808f253c4b08c19019100fe4e5825b135500a6011801500364eec05a80b7003e03ec0978add02d5002605c802300120ea2008c14b026604541448430801300fc00880290be202640048111019a1a3404b80b50032011c709809501c6063c22c810300c5011e00c85f10d0a022400f8015008e129c0b28129012a3772023c51f008d026600880290be2002404b81e7002200a42f880b7007e08c4004801b003e00545f4858b039100fe0088029021e1a3433f801b003e00545f480cd016a008c9dd93e301b2026422c803e813302d4095803fa5fe0fe2014c10f0022002404b802300360054014805b0be500a600886850cfe002404b80cd016e00a407080db08ba147c250820903ae17ca014c0230032002404b8015072a043c06680110d0a02242ef85990256297408c8099027600a408187a30ce2129c01f803102b60394728403f9b2e00fc6098e8f1a0a272a014c13702c900460048097003e0044251858b00323d2401480f70122041c07180a922ba02344ce814c815300a400480f70122038c04b80110b16128428e86350036007c00a8be9016e02a456e937281ef006400884a100521474004810f012e3d242c584a30c5a02dc00d801500ba001c08c80f702a2108c093811a826f040c04c411b9cee054c53340f790b203dc0748e7702a60912014c0e101b600a400480970022128c2c580e1020e03a400c86350036007c00a8be9016e079c0b281c902520584118410783ce0caa014c0070241004600c8023002a006c00f8be9019a02e40878ae301b24eec083811b027a002405a80b7005205040948011026e07ec093c0e901ed011e7438046802300440b280f2808f006452e8b110d5a44a4019801d057d00a601180150036007c5f480cd0172043c57180d92776046c004809700323d24083813d02fa129c07a8029017202d405b804714bd00a600c8a5d162202e40488e870d5a44a43c2802901c64adc0094029821e036c04a81190052458412d812682fb006405b84ab09ea00440798165020603dc00381850122038c0318459006605f427184e5018e2f44541889b143105f67438b112275018e7438b1114ba44ea008c68701d205f4048832a8013033407586850cfa1a1c004813d0236041c05b817d0122) (q (ReplayFast.packedGroup 6 0x16640fa8019018e02f40518dd90a5e066a005c23d002e002c4f0800700260c1c00a823d00ae17bc2b8807303ea05cc450401f85123fe200ec0191839005e11e801900021664028810d03ea37640f0871b190e14bc09f4015802a004463d4013802608f400085990ae200d2009c23d003e07d480580010b32004c2bc852f0145004e00f81f520160212008c0190022031c0098015801608f2009c0110055001e0038000802308f4293859f03b2008c12381f503b2192c24191b30f322aea005c01f03ea402a004c0930001001600c80748007007401940018032000c008823d0002001401280c6800b00140018011047a0004012806b01050016001801109d2000411e866b004a00da001c019047a0014048800300d6005400485df002e2f2a004c01900d6297400281cb04d20002001c00503ce024411e85ed0042004c0018177021202cc005921500122aa2009c019000a072c000802d018e004c9b7402d800a079c2f680150122005c11e4021803200140f385ed012208f403a806b002a005e3c18813172e079c069807d00ae19f40048289011e06b407c9214802b08f400281cb000200b404186110f6d004600a80050396000400b80110042044c311812280430014010801914ba00140e580010cd60afc38d87070e4e19ec018802e802f005400280390042005a01cc019000a072c15f871b0e4e005403a8a33006202f4086800503960afc38d872700620004335802f0fb500c611e800126f61f3c59740218032078c2f780f906a6015c1c940158032005400b80750be2001428781cb004202f415f810d09e21c6c84a8727006203e40bb92bd06ca020c14493428063006400281e318aa08f4000809d03fa007c0fa8aff1b2601fc18582ff27c618049288f06804300140e5810b0001005e00281cb0022000200ac005039600040788011821602ba002c005002208f414a83a3047a167c0008025013900160028015000a0334089823d000202bc00b8c56800b08f40108001000a31bc00f8058800b0044002803b01390016000823d000a0042010c011004200e400c80010cd608f4057803b013a05dc0af8a5d006100ee02b8162807300640108011000219ac2a2823d234e0a542cf9129013a040452e811d0d5900861888000802b38ec342807c802301ac0088021002a006411e8a5d000219ac057803782724b62010c019047a2974000866b004200c40af8c55013a18040fe81f5003e400a018c143281e0212010c011002b08f400b8000802308f4000802d0106042c60c81d9156e315c0af84cb01421a62000c7eb003201ac52e8001047a31ec0ec9389216d00060358039047a005401b80570072315400a81fd006200040698039002a315400881fd006203c42f780eb0d0e04d42ae8233004100c600c8c6b030211748438ffb05120d8a010c01900723ee40e585ef22ca004400a8a5d02e20afc383867b004200642f780eb0d0e04d4635855d03021174843828901cd00865578019223600848b991ea802b17bc066853902de057c07c867d0d0e0d4c09a8af1002a061c8048057003230bc018925513c100e600c823d00d6297456786d5281d00de02b805e806b02046418a7f159d00ae00c8c2e8017002c1888762804f0a54013402981a62ae46cd812d247d003e0078082804b07640854023a00e0afa00fc5f7047a07d405183110069001e07480068027031c0098a9c803b119c06a801d18f612346ec401d80aa189200dc2cb09ea03d200bc1050595004e150823c80230234003400f84b602fa006c00f04790026015881322ea2e5c020800d0049001e07986850d0e002400b828f000e01cc0a2803b029e4ae48cf4007801203cc3428067008a0064003858b0b7607f40098010800f00240268033000e011400b811f0032297433580671d0e1ab4894878509ee07fc062850901221664027901e802f030400480670b1607fa004c017028e08f47be8009033d005e00b800980120f2c03340178012047c022801914ba001c11e80170cd64b649bd80ae802f002400d823d13d63df400b80f30d0a1a1c09a811f009a19f40698019003e008c00e80488047488404f8f57024207ac04d8f270452258c0f9401f823e2a4200ec11f244200649078154802f002408f801b020d002600d80f30d0a01140118017003e3e44004801d020d002600f8f9101e61a1c3428045003200a421a846101b6002436381eb166e012c0aa80488053011400f8f9101e61a1400ec1450025005e011801b01e61a1c33e868500ce0114069801922e604c47c886f7002e04d4363812104d600dc01580410ab202dc11a81ab00420494178818b0a922c9401f401781e61a1403380450262006400b81e7008200440f2401780320114079868500ce04c47c8802904b6005c00e8083047a0a8480c4029808a03cc342806702623e448b986f70052051411e80b1010e056c7ea4029808a03cc342806702623e448b986f70c02016c014402380ce01e40338019003601ec195401b81e6011400c814f004605e47c88039003e006c0a286e51e920e4401e809101e61a1c023846f0999011e00c8a1302a900e60a78038807b01140bc8f910122053c00c8fb10092006c00f819d028a0e42011c063047a047c0268c6f009a0a74003809d03b24dba003c23d007a008c0268147029e024407980070d0a) (ReplayFast.packedGroup 4 0x10012000c0058013001e000c11e802518dd000e02b80018016000c000823d012e001404e801b1905001600880150166000c00080970016045c00b8003000236d404b800b013a000c0008097001600640068007000900460018001012e002c008828918b900660018001012e08f48c282cb006613dc2654015802e19ac00180430002025c0058019002a2cbc98d809c8033005c0018001012e002c04e8005800a4dfc4eb40178006000404b80138016320a001c7eb047a000c0078019003a004c0818c7b26f60c4460c897f157d004e00c801d0026000c0078c7b002e27b400f4017802e00845f64017802e094458d402187e6122c903829e803f31ec11e800f040a4dba00ec0cb0025006611e8013000600042cc805503b2006433c82570aa90066013898125b1004e015801d047a003c00d80010b32010c42f8012800f001c5a04017800e06c200ac0072725004e00c8c268023006461140038032004403b800f13a2004c144800318ad004e00c89d100ee376439186e90e361c9c84a810d09e2123c232802918f500460008599001e08f40028055080200944f0400f815e08f400085991a46028a005c011001602bc00c8013002a0c1c00580c7047a15c402b85ef01e201cc0fa81730246003c22e801f0105005611e800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33378 : (runProg 6 (evenMask 217) (s33378,get4 s33378 0) p33378).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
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
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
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
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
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
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h16 h26 h27 h28 h30 h56 h64 h80 h84 h90 h91 h99 h107 h108 h109 h110 h117 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s33378 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4092 u109 109),(R Z7629 u108 108),(R u1 Z5 1)⟩,⟨(R (R Z969 u67 67) u91 91),(R Z5116 u84 84),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1940,(R Z5761 u109 109),Z1940,Z1940⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6771,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4628 u109 109),Z7834,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5257 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2141,(R (R Z5866 u56 56) u120 120),Z2141,Z2141⟩,⟨(R u126 Z3199 126),Z6918,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z436,(R Z4845 u117 117),Z436,Z436⟩,⟨(R u126 Z1536 126),Z5545,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2425,Z6200,Z2425,Z2425⟩,⟨Z3512,Z7099,Z3512,Z3512⟩⟩,⟨⟨Z683,Z4979,Z683,Z683⟩,⟨Z1751,Z5656,Z1751,Z1751⟩,⟨(R u99 Z2642 99),Z6476,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3757,(R (R Z7421 u16 16) u80 80),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4188 u84 84) u127 127),(R Z7695 u28 28),(R u65 Z32 65)⟩,⟨Z1044,(R Z5146 u84 84),Z1044,Z1044⟩,⟨(R Z1975 u110 110),(R Z5778 u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2953 121),(R Z6808 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z294,(R (R Z4684 u56 56) u120 120),Z294,Z294⟩,⟨Z1193,(R Z5276 u127 127),Z1193,Z1193⟩,⟨(R u107 (R u99 Z2226 99) 107),Z5986,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨(R u126 Z3303 126),Z6957,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4879 u109 109) u117 117),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5577 u117 117),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6288,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3568,(R (R Z7173 u16 16) u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z745 71),Z5000,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 Z1797 99),Z5687,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2674,(R Z6536 u28 28),Z2674,Z2674⟩,⟨Z3805,(R (R (R Z7464 u16 16) u80 80) u108 108),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4400,(R Z7742 u28 28),(R u65 Z64 65)⟩,⟨Z1086,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1086,Z1086⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5826 u109 109),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z3019 57),(R Z6840 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4739,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z5301,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2263 u43 43),Z6052,(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3351,(R Z7000 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z561,(R (R (R Z4902 u56 56) u120 120) u127 127),Z561,Z561⟩,⟨(R Z1655 u80 80),(R Z5600 u109 109),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u121 Z2548 121),(R (R Z6338 u16 16) u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,(R (R Z7294 u16 16) u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5033 u56 56) u109 109) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1845 99),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6628,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3862,Z7507,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z163,Z4475,(R Z7766 u28 28),Z163⟩,⟨Z1119,(R Z5231 u117 117),Z1119,Z1119⟩,⟨(R Z2081 u120 120),(R Z5846 u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3118 u108 108),(R Z6870 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u71 Z370 71),Z4779,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1461,(R (R Z5518 u56 56) u120 120),Z1461,Z1461⟩,⟨(R u62 Z2351 62),Z6126,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3430,(R (R (R Z7072 u16 16) u28 28) u80 80),Z3430,Z3430⟩⟩,⟨⟨Z623,Z4930,Z623,Z623⟩,⟨(R u65 Z1703 65),(R Z5634 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2599,Z6400,Z2599,Z2599⟩,⟨Z3710,(R Z7354 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z897,(R (R (R Z5055 u56 56) u120 120) u127 127),Z897,Z897⟩,⟨Z1893,Z5733,Z1893,Z1893⟩,⟨(R u62 Z2777 62),Z6717,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3884,(R Z7578 u28 28),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4108 u117 117),Z7638,(R u1 Z15 1)⟩,⟨Z976,(R Z5121 u84 84),Z976,Z976⟩,⟨Z1949,(R Z5766 u109 109),Z1949,Z1949⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6780 u16 16) u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z263,(R (R (R Z4640 u56 56) u109 109) u120 120),Z7846,Z263⟩,⟨(R u71 Z1161 71),Z5262,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2151,(R (R Z5871 u117 117) u127 127),Z2151,Z2151⟩,⟨(R u126 Z3204 126),(R (R Z6932 u16 16) u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u26 Z452 26),Z4853,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R Z1547 u90 90),(R Z5559 u109 109),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z6234 u16 16) u80 80),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3521,(R Z7114 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z4984,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1755,Z5661,Z1755,Z1755⟩,⟨(R u99 Z2647 99),Z6488,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3763,(R (R (R Z7434 u16 16) u28 28) u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4228,Z7703,(R u1 Z36 1)⟩,⟨Z1051,(R Z5151 u84 84),Z1051,Z1051⟩,⟨(R u7 Z1986 7),(R Z5784 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),(R Z6814 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z298,Z4704,Z298,Z298⟩,⟨(R Z1206 u56 56),(R (R Z5288 u109 109) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u107 (R u99 Z2235 99) 107),Z6008,(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨Z3319,(R Z6972 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z491 u90 90),(R Z4885 u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1606,(R Z5582 u117 117),Z1606,Z1606⟩,⟨(R u57 Z2512 57),(R (R Z6304 u16 16) u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3574,(R (R (R Z7192 u16 16) u28 28) u80 80),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z751 71),Z5006,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5692 u127 127),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2681,(R (R Z6554 u28 28) u108 108),Z2681,Z2681⟩,⟨Z3823,(R (R (R Z7475 u16 16) u80 80) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4411 u56 56) u120 120),(R Z7746 u28 28),(R u65 Z68 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z5180 u56 56) u84 84) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2041,(R (R Z5833 u109 109) u117 117),Z2041,Z2041⟩,⟨(R u57 (R u27 Z3031 27) 57),(R Z6845 u28 28),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨Z334,(R (R Z4748 u56 56) u120 120),Z334,Z334⟩,⟨(R u27 Z1359 27),(R Z5308 u117 117),(R u27 Z1359 27),(R u27 Z1359 27)⟩,⟨Z2297,Z6080,Z2297,Z2297⟩,⟨Z3372,Z7030,Z3372,Z3372⟩⟩,⟨⟨Z580,(R Z4910 u84 84),Z580,Z580⟩,⟨Z1659,(R Z5609 u109 109),Z1659,Z1659⟩,⟨Z2573,Z6352,Z2573,Z2573⟩,⟨Z3663,(R (R Z7299 u16 16) u80 80),Z3663,Z3663⟩⟩,⟨⟨Z859,Z5037,Z859,Z859⟩,⟨(R u99 Z1851 99),Z5711,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2726,Z6672,Z2726,Z2726⟩,⟨Z3868,Z7514,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z185,(R Z4540 u117 117),Z7786,Z185⟩,⟨Z1125,Z5241,Z1125,Z1125⟩,⟨(R u57 Z2091 57),(R (R Z5850 u56 56) u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3124,Z6876,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z392 1),Z4814,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1472 u25 25) u30 30),(R Z5524 u109 109),(R (R Z1472 u25 25) u30 30),(R (R Z1472 u25 25) u30 30)⟩,⟨(R u62 Z2360 62),Z6148,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3446,(R (R (R Z7078 u16 16) u80 80) u108 108),Z3446,Z3446⟩⟩,⟨⟨Z646,Z4935,Z646,Z646⟩,⟨Z1724,(R Z5639 u117 117),Z1724,Z1724⟩,⟨Z2608,(R Z6412 u28 28),Z2608,Z2608⟩,⟨Z3726,Z7367,Z3726,Z3726⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5065 u84 84) u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1898,(R Z5737 u127 127),Z1898,Z1898⟩,⟨(R u62 Z2790 62),Z6729,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3984,(R Z7588 u28 28),Z3984,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4119 u127 127),(R Z7650 u28 28),(R u65 Z20 65)⟩,⟨Z983,(R (R Z5126 u84 84) u127 127),Z983,Z983⟩,⟨Z1957,(R Z5770 u117 117),Z1957,Z1957⟩,⟨(R u57 Z2942 57),(R (R Z6791 u16 16) u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z284,(R (R Z4647 u109 109) u127 127),Z284,Z284⟩,⟨(R u71 Z1169 71),(R Z5267 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2160 u58 58),Z5964,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3228,(R (R Z6937 u16 16) u80 80),Z3228,Z3228⟩⟩,⟨⟨Z462,Z4862,Z462,Z462⟩,⟨(R u27 Z1560 27),(R (R Z5565 u109 109) u127 127),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2475 u64 64),Z6248,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3531,(R (R Z7133 u28 28) u108 108),Z3531,Z3531⟩⟩,⟨⟨Z705,Z4989,Z705,Z705⟩,⟨Z1759,(R Z5668 u117 117),Z1759,Z1759⟩,⟨(R u99 Z2656 99),Z6512,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3780,(R (R (R Z7448 u16 16) u28 28) u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4241 u56 56) u120 120),(R Z7728 u108 108),(R u1 Z40 1)⟩,⟨(R Z1073 u117 117),(R (R Z5165 u84 84) u109 109),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1997 7),(R Z5788 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),(R Z6829 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4716 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5292,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2255,Z6020,Z2255,Z2255⟩,⟨Z3325,(R Z6988 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R Z515 u43 43),(R Z4890 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1634,(R Z5586 u127 127),Z1634,Z1634⟩,⟨(R u57 Z2521 57),(R (R Z6316 u16 16) u80 80),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3589,(R Z7205 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z817 1),(R Z5013 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,(R Z5697 u127 127),Z1831,Z1831⟩,⟨Z2695,Z6580,Z2695,Z2695⟩,⟨Z3835,Z7490,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z87,Z4431,(R Z7757 u28 28),Z87⟩,⟨Z1108,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z1108,Z1108⟩,⟨Z2058,(R (R Z5837 u109 109) u127 127),Z2058,Z2058⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6852 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4762 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1439,(R Z5312 u127 127),Z1439,Z1439⟩,⟨Z2304,Z6094,Z2304,Z2304⟩,⟨Z3384,Z7044,Z3384,Z3384⟩⟩,⟨⟨(R Z596 u108 108),(R Z4915 u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u1 Z1678 1),(R (R Z5614 u56 56) u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2584 u58 58),(R Z6362 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3677,(R (R Z7306 u16 16) u80 80),Z3677,Z3677⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z5044 u56 56) u120 120),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1860,(R Z5716 u127 127),Z1860,Z1860⟩,⟨Z2735,Z6688,Z2735,Z2735⟩,⟨Z3876,Z7521,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R Z4552 u127 127),Z7796,(R (R Z191 u67 67) u84 84)⟩,⟨Z1129,(R Z5246 u127 127),Z1129,Z1129⟩,⟨(R Z2105 u43 43),(R Z5856 u127 127),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6885,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4822 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1490,Z5530,Z1490,Z1490⟩,⟨(R u62 Z2367 62),Z6164,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3456,Z7084,Z3456,Z3456⟩⟩,⟨⟨(R Z651 u109 109),Z4969,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1732,(R Z5646 u127 127),Z1732,Z1732⟩,⟨Z2613,(R Z6434 u108 108),Z2613,Z2613⟩,⟨Z3735,(R (R Z7398 u16 16) u80 80),Z3735,Z3735⟩⟩,⟨⟨Z917,(R Z5071 u84 84),Z917,Z917⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5744 u56 56) u120 120),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 Z2818 126),Z6737,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4020 u109 109),(R Z7595 u28 28),(R Z4020 u109 109),(R Z4020 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4152 u84 84),(R Z7689 u28 28),(R u65 Z28 65)⟩,⟨(R Z994 u28 28),(R Z5138 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1969,Z5774,Z1969,Z1969⟩,⟨(R u121 Z2949 121),(R Z6802 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z290,Z4665,Z290,Z290⟩,⟨(R u71 Z1175 71),Z5272,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2183 u108 108) u110 110),Z5976,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R Z3233 u64 64),(R (R (R Z6942 u16 16) u80 80) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z477,(R Z4867 u127 127),Z477,Z477⟩,⟨Z1581,(R Z5571 u127 127),Z1581,Z1581⟩,⟨Z2488,Z6264,Z2488,Z2488⟩,⟨Z3550,Z7147,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z722 7),(R Z4994 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1763,(R (R Z5683 u109 109) u117 117),Z1763,Z1763⟩,⟨Z2666,Z6526,Z2666,Z2666⟩,⟨Z3786,(R (R Z7455 u16 16) u80 80),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4251 u127 127),(R Z7736 u28 28),(R u1 Z44 1)⟩,⟨Z1077,(R (R (R Z5171 u84 84) u109 109) u127 127),Z1077,Z1077⟩,⟨(R u71 Z2013 71),(R Z5821 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6835 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1279 121),Z5296,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2259,Z6040,Z2259,Z2259⟩,⟨Z3333,(R Z6995 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z546,(R (R (R Z4898 u56 56) u117 117) u120 120),Z546,Z546⟩,⟨Z1643,(R Z5594 u117 117),Z1643,Z1643⟩,⟨(R u121 Z2535 121),(R (R Z6330 u16 16) u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3596,(R Z7268 u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z843 65),Z5019,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1835,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1835,Z1835⟩,⟨(R (R Z2714 u84 84) u120 120),Z6596,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3858,Z7499,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4460 u56 56) u120 120),(R Z7761 u28 28),Z141⟩,⟨Z1114,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z1114,Z1114⟩,⟨Z2071,Z5841,Z2071,Z2071⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6859 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4774,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5513 u109 109),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2316,Z6114,Z2316,Z2316⟩,⟨Z3417,(R (R Z7068 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z609,(R (R Z4920 u84 84) u127 127),Z609,Z609⟩,⟨(R u65 Z1695 65),(R (R (R Z5629 u56 56) u109 109) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2590,(R Z6386 u108 108),Z2590,Z2590⟩,⟨Z3703,Z7332,Z3703,Z3703⟩⟩,⟨⟨(R u26 Z879 26),Z5049,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1876,(R (R (R Z5729 u56 56) u109 109) u120 120),Z1876,Z1876⟩,⟨Z2743,Z6708,Z2743,Z2743⟩,⟨Z3880,(R Z7528 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4579 u56 56) u120 120),Z7809,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),Z5251,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5860 u56 56) u120 120),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 Z3191 62),Z6896,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4835 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1498,(R (R Z5539 u56 56) u120 120),Z1498,Z1498⟩,⟨Z2411,Z6180,Z2411,Z2411⟩,⟨Z3500,(R Z7091 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z4975 u117 117),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1744,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1744,Z1744⟩,⟨Z2635,Z6448,Z2635,Z2635⟩,⟨Z3741,(R (R (R Z7407 u16 16) u80 80) u108 108),Z3741,Z3741⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R Z5111 u84 84) u117 117),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1927,(R (R Z5749 u117 117) u127 127),Z1927,Z1927⟩,⟨Z2839,(R (R Z6749 u16 16) u80 80),Z2839,Z2839⟩,⟨(R Z4047 u127 127),(R Z7623 u108 108),(R Z4047 u127 127),(R Z4047 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4096,Z7632,(R u1 Z6 1)⟩,⟨Z971,(R Z5117 u84 84),Z971,Z971⟩,⟨Z1943,(R Z5762 u109 109),Z1943,Z1943⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6774,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4635 u109 109) u117 117),Z7835,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),Z5258,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2145,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2145,Z2145⟩,⟨(R u126 Z3200 126),Z6920,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z440,(R (R Z4846 u56 56) u120 120),Z440,Z440⟩,⟨(R u126 Z1541 126),(R Z5547 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2427 u43 43),Z6212,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3515,Z7102,Z3515,Z3515⟩⟩,⟨⟨Z684,Z4980,Z684,Z684⟩,⟨Z1752,Z5657,Z1752,Z1752⟩,⟨Z2643,(R Z6480 u108 108),Z2643,Z2643⟩,⟨Z3759,(R (R Z7422 u16 16) u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4199,(R Z7696 u28 28),(R u65 Z33 65)⟩,⟨Z1046,(R (R Z5147 u84 84) u127 127),Z1046,Z1046⟩,⟨(R Z1976 u110 110),(R (R Z5780 u56 56) u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2954 121),Z6809,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z295,Z4688,Z295,Z295⟩,⟨Z1196,(R Z5285 u109 109),Z1196,Z1196⟩,⟨(R u107 (R u99 Z2230 99) 107),Z5988,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨(R u126 Z3306 126),Z6958,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z488,(R (R (R Z4880 u56 56) u109 109) u120 120),Z488,Z488⟩,⟨(R Z1603 u127 127),(R (R Z5578 u56 56) u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),Z6292,(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3569,(R Z7178 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z746 71),Z5002,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 (R u99 Z1799 99) 107),(R Z5689 u117 117),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨Z2675,(R Z6538 u28 28),Z2675,Z2675⟩,⟨Z3806,(R (R Z7465 u16 16) u80 80),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4404,(R Z7743 u28 28),(R u65 Z65 65)⟩,⟨Z1088,(R Z5176 u84 84),Z1088,Z1088⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R (R Z5829 u56 56) u109 109) u120 120),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z3020 57),(R Z6842 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4741,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5302 u127 127),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R Z2264 u43 43),Z6056,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3352,Z7011,Z3352,Z3352⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4904 u84 84),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R Z1656 u80 80),Z5602,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2556 u117 117),(R (R Z6340 u16 16) u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3618,(R (R Z7295 u16 16) u80 80),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z853 65),(R Z5034 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1847 99),(R Z5707 u127 127),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2720,Z6656,Z2720,Z2720⟩,⟨Z3863,(R Z7508 u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4504 u56 56) u120 120),(R Z7768 u28 28),Z164⟩,⟨Z1121,(R (R Z5232 u56 56) u120 120),Z1121,Z1121⟩,⟨(R Z2082 u120 120),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3120 u108 108),Z6872,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4780 u117 117),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R Z1469 u25 25) u30 30),Z5519,(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,⟨(R u62 Z2354 62),Z6136,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3433,(R (R Z7073 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨Z625,Z4931,Z625,Z625⟩,⟨(R u65 Z1704 65),(R (R Z5635 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2602,Z6404,Z2602,Z2602⟩,⟨Z3712,(R Z7357 u28 28),Z3712,Z3712⟩⟩,⟨⟨Z909,(R Z5056 u127 127),Z909,Z909⟩,⟨Z1894,(R Z5734 u117 117),Z1894,Z1894⟩,⟨(R u62 Z2780 62),Z6718,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3885,Z7579,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4111 u56 56) u120 120),(R Z7639 u108 108),(R u1 Z16 1)⟩,⟨Z977,(R Z5122 u84 84),Z977,Z977⟩,⟨Z1950,(R (R Z5767 u109 109) u127 127),Z1950,Z1950⟩,⟨(R u57 Z2938 57),(R (R Z6782 u16 16) u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z267,(R Z4641 u109 109),Z267,Z267⟩,⟨(R u71 Z1163 71),(R Z5264 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2154,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2154,Z2154⟩,⟨(R u126 Z3206 126),(R (R Z6933 u16 16) u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u26 Z456 26),Z4854,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1553,(R (R Z5562 u109 109) u117 117),Z1553,Z1553⟩,⟨Z2454,(R (R Z6236 u16 16) u80 80),Z2454,Z2454⟩,⟨Z3522,Z7120,Z3522,Z3522⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z4985,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1756,(R Z5664 u109 109),Z1756,Z1756⟩,⟨(R u99 Z2649 99),Z6492,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3775,(R (R (R Z7440 u16 16) u80 80) u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4237 u117 117),Z7707,(R u1 Z37 1)⟩,⟨Z1054,(R (R Z5153 u84 84) u117 117),Z1054,Z1054⟩,⟨(R u7 Z1987 7),(R (R Z5785 u117 117) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2958 121),Z6816,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4708 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1207 u56 56),(R (R (R Z5289 u56 56) u109 109) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6012,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3321,Z6976,Z3321,Z3321⟩⟩,⟨⟨(R Z492 u90 90),(R (R Z4886 u56 56) u120 120),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5583 u117 117) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2515 57),(R (R Z6308 u16 16) u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3575,(R (R (R Z7198 u16 16) u80 80) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5009 u56 56) u120 120),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1818,Z5693,Z1818,Z1818⟩,⟨Z2682,(R Z6560 u28 28),Z2682,Z2682⟩,⟨Z3825,(R (R (R Z7484 u16 16) u80 80) u108 108),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4412 u56 56) u120 120),(R Z7747 u28 28),(R u65 Z69 65)⟩,⟨(R Z1102 u30 30),(R Z5181 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2053 u56 56),(R (R (R Z5834 u109 109) u117 117) u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 (R u27 Z3033 27) 57),(R Z6846 u28 28),(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4749,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R Z5309 u117 117) u127 127),(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,⟨Z2299,Z6084,Z2299,Z2299⟩,⟨Z3373,Z7037,Z3373,Z3373⟩⟩,⟨⟨Z586,(R Z4911 u84 84),Z586,Z586⟩,⟨(R u1 Z1666 1),Z5610,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2576,Z6356,Z2576,Z2576⟩,⟨Z3666,(R (R Z7301 u16 16) u80 80),Z3666,Z3666⟩⟩,⟨⟨Z864,(R (R Z5039 u56 56) u120 120),Z864,Z864⟩,⟨(R u99 Z1854 99),(R Z5713 u117 117),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2729,(R Z6674 u108 108),Z2729,Z2729⟩,⟨Z3873,Z7517,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R Z4543 u56 56) u120 120),(R Z7787 u108 108),(R (R Z188 u67 67) u84 84)⟩,⟨Z1126,(R Z5243 u117 117),Z1126,Z1126⟩,⟨(R u57 Z2093 57),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6879 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z396 1),Z4815,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1484,Z5525,Z1484,Z1484⟩,⟨(R u62 Z2362 62),Z6152,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3451,(R (R Z7080 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R Z647 u109 109),Z4966,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1726,(R (R Z5640 u56 56) u120 120),Z1726,Z1726⟩,⟨Z2610,Z6416,Z2610,Z2610⟩,⟨Z3727,Z7372,Z3727,Z3727⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5066 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1919 u109 109),(R Z5739 u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u62 Z2792 62),(R (R Z6733 u16 16) u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3996,(R Z7591 u28 28),Z3996,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4120 u127 127),(R Z7651 u28 28),(R u65 Z21 65)⟩,⟨Z986,(R Z5128 u84 84),Z986,Z986⟩,⟨Z1962,(R (R Z5771 u56 56) u120 120),Z1962,Z1962⟩,⟨(R u57 Z2943 57),Z6793,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z287,(R (R Z4648 u109 109) u127 127),Z287,Z287⟩,⟨(R u71 Z1171 71),(R Z5269 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2161 u58 58),Z5968,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3229,(R (R Z6938 u16 16) u80 80),Z3229,Z3229⟩⟩,⟨⟨Z467,Z4863,Z467,Z467⟩,⟨Z1562,Z5566,Z1562,Z1562⟩,⟨(R (R Z2477 u16 16) u64 64),Z6252,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3534,(R Z7135 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z716 7),(R Z4990 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1760,(R (R Z5669 u56 56) u120 120),Z1760,Z1760⟩,⟨(R u99 Z2658 99),Z6516,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3782,(R (R (R (R Z7449 u16 16) u28 28) u80 80) u108 108),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4243 u56 56) u120 120),(R Z7729 u108 108),(R u1 Z41 1)⟩,⟨(R Z1074 u117 117),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2007 71),(R Z5817 u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),Z6830,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4720 u117 117) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5293,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2256,Z6022,Z2256,Z2256⟩,⟨Z3326,Z6990,Z3326,Z3326⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4891 u56 56) u120 120),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1637,Z5588,Z1637,Z1637⟩,⟨(R u57 Z2522 57),(R (R Z6318 u16 16) u80 80),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3591,Z7227,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z823 1),Z5014,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1832,(R (R Z5699 u56 56) u120 120),Z1832,Z1832⟩,⟨Z2700,Z6584,Z2700,Z2700⟩,⟨Z3837,(R Z7491 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4439 u109 109),(R Z7758 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1109,(R (R Z5188 u84 84) u117 117),Z1109,Z1109⟩,⟨Z2061,Z5838,Z2061,Z2061⟩,⟨Z3071,Z6854,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z5509,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2308,Z6100,Z2308,Z2308⟩,⟨Z3385,(R Z7049 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z4917 u84 84) u117 117),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5616 u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2585 u58 58),Z6368,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3679,Z7308,Z3679,Z3679⟩⟩,⟨⟨(R u26 Z875 26),Z5045,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1863,(R Z5725 u109 109),Z1863,Z1863⟩,⟨Z2738,(R Z6692 u108 108),Z2738,Z2738⟩,⟨Z3877,(R Z7522 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z4564,Z7803,(R (R Z192 u67 67) u84 84)⟩,⟨(R u7 Z1132 7),Z5247,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6886 u16 16) u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4823 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1495,(R Z5531 u127 127),Z1495,Z1495⟩,⟨(R u62 Z2368 62),Z6168,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3458,Z7086,Z3458,Z3458⟩⟩,⟨⟨Z652,(R Z4971 u109 109),Z652,Z652⟩,⟨Z1740,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1740,Z1740⟩,⟨Z2614,(R Z6436 u108 108),Z2614,Z2614⟩,⟨Z3737,(R (R Z7400 u16 16) u80 80),Z3737,Z3737⟩⟩,⟨⟨(R u27 Z919 27),(R (R Z5072 u84 84) u127 127),(R u27 Z919 27),(R u27 Z919 27)⟩,⟨Z1924,(R Z5746 u127 127),Z1924,Z1924⟩,⟨(R (R Z2821 u117 117) u120 120),Z6739,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z4028,Z7603,Z4028,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7692 u28 28),(R u65 Z29 65)⟩,⟨(R Z996 u28 28),(R (R Z5140 u84 84) u109 109),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1971 u110 110),(R Z5775 u117 117),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2950 121),Z6804,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z291,Z4667,Z291,Z291⟩,⟨Z1177,(R Z5273 u117 117),Z1177,Z1177⟩,⟨(R (R Z2185 u108 108) u110 110),Z5978,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R Z3234 u64 64),(R Z6949 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z479,(R Z4876 u109 109),Z479,Z479⟩,⟨Z1582,(R (R Z5574 u56 56) u120 120),Z1582,Z1582⟩,⟨(R (R Z2501 u108 108) u110 110),Z6272,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3563,(R Z7148 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z723 7),Z4995,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1764,(R (R (R Z5684 u56 56) u109 109) u120 120),Z1764,Z1764⟩,⟨Z2668,Z6528,Z2668,Z2668⟩,⟨Z3789,(R (R Z7456 u16 16) u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4371,(R (R Z7737 u28 28) u108 108),(R u1 Z45 1)⟩,⟨Z1079,(R Z5172 u84 84),Z1079,Z1079⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z5822 u109 109) u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6837,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4728 u56 56) u120 120) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1280 121),(R Z5297 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2260,(R (R Z6042 u16 16) u80 80),Z2260,Z2260⟩,⟨Z3337,(R Z6996 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z548,(R Z4899 u117 117),Z548,Z548⟩,⟨Z1650,(R (R Z5595 u56 56) u120 120),Z1650,Z1650⟩,⟨(R u121 Z2541 121),(R (R Z6332 u16 16) u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,(R Z7283 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z845 65),(R Z5020 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1836,(R Z5703 u117 117),Z1836,Z1836⟩,⟨(R (R Z2715 u84 84) u120 120),Z6600,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3859,Z7500,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z160,Z4464,(R Z7762 u28 28),Z160⟩,⟨Z1115,Z5222,Z1115,Z1115⟩,⟨Z2074,(R Z5843 u117 117),Z2074,Z2074⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6860,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4776 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1445 u84 84) u91 91),Z5515,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2318,Z6120,Z2318,Z2318⟩,⟨Z3424,(R (R Z7069 u16 16) u80 80),Z3424,Z3424⟩⟩,⟨⟨Z615,Z4924,Z615,Z615⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5630 u109 109),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2593,Z6392,Z2593,Z2593⟩,⟨Z3706,(R Z7333 u28 28),Z3706,Z3706⟩⟩,⟨⟨(R u26 Z881 26),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1879,(R Z5730 u109 109),Z1879,Z1879⟩,⟨Z2744,Z6710,Z2744,Z2744⟩,⟨Z3881,(R Z7529 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4587 u127 127),Z7810,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5254 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6903,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4838,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1499,(R Z5541 u127 127),Z1499,Z1499⟩,⟨Z2415,Z6184,Z2415,Z2415⟩,⟨Z3501,Z7094,Z3501,Z3501⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4976 u56 56) u120 120),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1746,(R Z5652 u127 127),Z1746,Z1746⟩,⟨(R Z2637 u35 35),Z6452,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3752,(R (R Z7412 u16 16) u80 80),Z3752,Z3752⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5112 u56 56) u84 84) u120 120),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1928,(R (R Z5750 u56 56) u120 120),Z1928,Z1928⟩,⟨Z2840,(R Z6760 u108 108),Z2840,Z2840⟩,⟨(R Z4052 u84 84),Z7625,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4100,(R Z7633 u28 28),(R u1 Z7 1)⟩,⟨Z973,(R (R Z5119 u84 84) u109 109),Z973,Z973⟩,⟨Z1945,(R (R Z5764 u109 109) u117 117),Z1945,Z1945⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6777,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4636 u109 109) u117 117),Z7841,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5260 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2147,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2147,Z2147⟩,⟨(R u126 Z3201 126),Z6921,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4848 u127 127),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u126 Z1542 126),(R (R Z5548 u56 56) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u107 Z2432 107),Z6224,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3517,(R Z7103 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z695,Z4981,Z695,Z695⟩,⟨Z1753,(R Z5659 u117 117),Z1753,Z1753⟩,⟨(R u99 Z2645 99),Z6484,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3760,(R (R Z7425 u16 16) u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4203,Z7699,(R (R u65 Z34 65) u67 67)⟩,⟨Z1047,(R (R Z5149 u84 84) u109 109),Z1047,Z1047⟩,⟨Z1977,(R Z5782 u127 127),Z1977,Z1977⟩,⟨(R u121 Z2955 121),Z6810,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z296,(R (R Z4699 u56 56) u120 120),Z296,Z296⟩,⟨Z1203,(R Z5286 u109 109),Z1203,Z1203⟩,⟨(R u107 (R u99 Z2232 99) 107),(R Z5992 u28 28),(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6960,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z489 u90 90),(R (R Z4882 u109 109) u127 127),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5580 u127 127),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2507,(R (R Z6296 u16 16) u80 80),Z2507,Z2507⟩,⟨Z3570,Z7179,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z748 71),(R Z5004 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R (R Z5690 u56 56) u120 120),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨Z2676,(R Z6548 u28 28),Z2676,Z2676⟩,⟨Z3808,(R (R Z7466 u16 16) u80 80),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4408 u117 117),(R (R Z7744 u28 28) u108 108),(R u65 Z66 65)⟩,⟨(R Z1097 u30 30),(R Z5178 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2023 71),(R Z5830 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 (R u27 Z3022 27) 57),(R Z6843 u28 28),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4745,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5304 u56 56) u120 120),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2265 u43 43),Z6060,(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3353,Z7022,Z3353,Z3353⟩⟩,⟨⟨Z574,(R Z4908 u84 84),Z574,Z574⟩,⟨(R Z1657 u80 80),Z5603,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2560,(R (R Z6342 u16 16) u80 80),Z2560,Z2560⟩,⟨Z3619,(R (R (R Z7297 u16 16) u28 28) u80 80),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5035 u109 109) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1848 99),(R Z5709 u109 109),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2723,(R Z6660 u108 108),Z2723,Z2723⟩,⟨Z3864,Z7510,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z178,(R Z4523 u109 109),Z7771,Z178⟩,⟨Z1123,(R Z5234 u127 127),Z1123,Z1123⟩,⟨Z2083,(R Z5848 u117 117),Z2083,Z2083⟩,⟨(R Z3121 u108 108),(R Z6874 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z387,(R (R Z4781 u56 56) u120 120),Z387,Z387⟩,⟨(R (R Z1470 u25 25) u30 30),(R Z5520 u127 127),(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨(R u62 Z2356 62),Z6138,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3443,(R (R Z7074 u16 16) u80 80),Z3443,Z3443⟩⟩,⟨⟨Z628,(R Z4933 u117 117),Z628,Z628⟩,⟨Z1712,(R Z5637 u127 127),Z1712,Z1712⟩,⟨Z2605,Z6406,Z2605,Z2605⟩,⟨Z3713,(R Z7360 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5060 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1895,(R (R Z5735 u56 56) u120 120),Z1895,Z1895⟩,⟨(R u62 Z2781 62),Z6720,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3886,(R Z7584 u108 108),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4112 u56 56) u120 120),Z7641,(R u1 Z17 1)⟩,⟨Z980,(R (R Z5123 u84 84) u117 117),Z980,Z980⟩,⟨Z1951,Z5768,Z1951,Z1951⟩,⟨(R u57 Z2939 57),(R (R (R Z6783 u16 16) u28 28) u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z268,(R Z4643 u109 109),Z268,Z268⟩,⟨(R u71 Z1165 71),(R (R Z5265 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2157 u58 58),Z5956,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 Z3208 126),(R (R Z6934 u16 16) u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4856 u56 56) u120 120),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u27 Z1554 27),(R (R (R Z5563 u56 56) u109 109) u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2455,Z6240,Z2455,Z2455⟩,⟨Z3524,Z7123,Z3524,Z3524⟩⟩,⟨⟨(R Z703 u110 110),(R Z4987 u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1757,Z5665,Z1757,Z1757⟩,⟨(R u99 Z2651 99),(R Z6496 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3776,(R (R Z7442 u16 16) u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4239 u117 117),(R Z7708 u108 108),(R u1 Z38 1)⟩,⟨Z1060,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1060,Z1060⟩,⟨(R u7 Z1992 7),(R (R Z5786 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2959 121),Z6817,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z313 7),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1210,(R Z5290 u109 109),Z1210,Z1210⟩,⟨Z2253,(R Z6014 u108 108),Z2253,Z2253⟩,⟨Z3322,(R Z6978 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z493,(R Z4888 u127 127),Z493,Z493⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5584 u56 56) u120 120),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2516 57),(R (R (R Z6310 u16 16) u28 28) u80 80),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3577,Z7203,Z3577,Z3577⟩⟩,⟨⟨Z811,Z5010,Z811,Z811⟩,⟨Z1829,(R (R Z5695 u56 56) u120 120),Z1829,Z1829⟩,⟨Z2686,(R Z6562 u28 28),Z2686,Z2686⟩,⟨Z3830,(R (R (R Z7485 u16 16) u80 80) u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4419 u127 127),(R Z7754 u28 28),(R u65 Z70 65)⟩,⟨Z1103,(R (R Z5182 u84 84) u127 127),Z1103,Z1103⟩,⟨(R Z2055 u56 56),(R (R (R Z5835 u56 56) u109 109) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3046 121),(R Z6847 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4750 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R Z5310 u56 56) u120 120),(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,⟨Z2300,(R Z6086 u108 108),Z2300,Z2300⟩,⟨Z3375,(R (R Z7038 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R Z4913 u84 84) u109 109),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u1 Z1668 1),Z5611,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2581 u58 58),Z6358,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3671,(R (R Z7302 u16 16) u80 80),Z3671,Z3671⟩⟩,⟨⟨(R u26 Z866 26),Z5040,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1856,(R (R Z5714 u56 56) u120 120),Z1856,Z1856⟩,⟨Z2731,Z6680,Z2731,Z2731⟩,⟨Z3874,(R Z7518 u108 108),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z4544 u56 56) u120 120),(R Z7791 u108 108),(R Z189 u67 67)⟩,⟨Z1127,(R (R Z5244 u56 56) u120 120),Z1127,Z1127⟩,⟨(R u57 Z2100 57),(R Z5852 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6881,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4816,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1485,(R Z5528 u117 117),Z1485,Z1485⟩,⟨(R u62 Z2364 62),(R Z6154 u108 108),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3452,(R (R Z7081 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R Z649 u109 109),Z4967,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1727,(R Z5642 u127 127),Z1727,Z1727⟩,⟨Z2611,Z6428,Z2611,Z2611⟩,⟨Z3729,Z7375,Z3729,Z3729⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5069 u84 84) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1920 u117 117),(R (R Z5740 u56 56) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2815 126),Z6734,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4012,(R Z7592 u28 28),Z4012,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4135 u84 84),Z7659,(R u65 Z22 65)⟩,⟨Z989,(R Z5132 u84 84),Z989,Z989⟩,⟨Z1963,Z5772,Z1963,Z1963⟩,⟨(R u57 Z2945 57),Z6795,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z288,(R (R Z4663 u56 56) u120 120),Z288,Z288⟩,⟨(R u71 Z1172 71),Z5270,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2162 u58 58),(R (R Z5972 u16 16) u80 80),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3231,(R (R Z6940 u16 16) u80 80),Z3231,Z3231⟩⟩,⟨⟨Z470,(R (R Z4865 u56 56) u120 120),Z470,Z470⟩,⟨Z1563,(R Z5568 u117 117),Z1563,Z1563⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6256 u28 28),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3545,(R Z7141 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z719 7),Z4991,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1761,Z5670,Z1761,Z1761⟩,⟨(R u99 Z2659 99),(R Z6518 u108 108),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3783,(R (R (R Z7451 u16 16) u28 28) u80 80),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4244 u56 56) u120 120),Z7732,(R u1 Z42 1)⟩,⟨(R Z1075 u117 117),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z5819 u109 109) u117 117),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2963 121),Z6831,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4723 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5294 u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2257,Z6024,Z2257,Z2257⟩,⟨Z3327,(R Z6992 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u107 Z526 107),(R Z4893 u127 127),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1639,(R Z5590 u109 109),Z1639,Z1639⟩,⟨(R u57 Z2524 57),(R (R Z6320 u16 16) u80 80),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3593,(R Z7251 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z830 1),Z5015,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1833,Z5700,Z1833,Z1833⟩,⟨Z2706,(R Z6588 u108 108),Z2706,Z2706⟩,⟨Z3841,Z7495,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4448,(R (R Z7759 u28 28) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1110,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1110,Z1110⟩,⟨Z2067,(R Z5839 u117 117),Z2067,Z2067⟩,⟨(R (R Z3092 u58 58) u64 64),Z6857,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4771,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5510,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2310,Z6108,Z2310,Z2310⟩,⟨Z3386,(R (R Z7053 u16 16) u80 80),Z3386,Z3386⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R (R Z4918 u56 56) u84 84) u120 120),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u65 Z1692 65),(R Z5625 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2586 u58 58),Z6370,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3689,Z7309,Z3689,Z3689⟩⟩,⟨⟨Z877,(R Z5046 u127 127),Z877,Z877⟩,⟨(R Z1870 u108 108),(R Z5726 u109 109),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2740,(R Z6694 u108 108),Z2740,Z2740⟩,⟨Z3878,(R Z7523 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z194,Z4567,Z7806,Z194⟩,⟨(R u7 Z1135 7),Z5248,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),(R Z5858 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3181 62),Z6893,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4828,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1496,Z5537,Z1496,Z1496⟩,⟨Z2401,Z6172,Z2401,Z2401⟩,⟨Z3491,Z7087,Z3491,Z3491⟩⟩,⟨⟨Z657,Z4972,Z657,Z657⟩,⟨Z1741,(R (R Z5649 u117 117) u127 127),Z1741,Z1741⟩,⟨Z2620,Z6440,Z2620,Z2620⟩,⟨Z3738,(R (R Z7402 u16 16) u80 80),Z3738,Z3738⟩⟩,⟨⟨(R u27 Z926 27),(R Z5102 u84 84),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1925,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1925,Z1925⟩,⟨Z2825,Z6740,Z2825,Z2825⟩,⟨(R Z4036 u117 117),Z7607,(R Z4036 u117 117),(R Z4036 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4180 u56 56) u84 84) u120 120),(R (R Z7693 u28 28) u108 108),(R u65 Z30 65)⟩,⟨Z1023,(R Z5141 u84 84),Z1023,Z1023⟩,⟨(R Z1972 u110 110),(R (R Z5776 u56 56) u120 120),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2951 121),Z6805,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z292,(R Z4671 u127 127),Z292,Z292⟩,⟨Z1182,(R (R Z5274 u56 56) u120 120),Z1182,Z1182⟩,⟨(R Z2187 u110 110),Z5980,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3235 u64 64),Z6950,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z481,(R Z4877 u109 109),Z481,Z481⟩,⟨(R Z1600 u91 91),Z5575,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),Z6276,(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3564,Z7158,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z725 7),Z4996,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 (R u99 Z1793 99) 107),(R Z5685 u109 109),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨Z2669,Z6532,Z2669,Z2669⟩,⟨Z3801,(R (R (R Z7457 u16 16) u80 80) u108 108),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4391 u109 109),(R Z7739 u28 28),(R u65 Z62 65)⟩,⟨Z1080,(R Z5173 u84 84),Z1080,Z1080⟩,⟨(R u71 Z2018 71),(R (R Z5824 u109 109) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6838,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4732 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5299 u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2261,(R (R Z6044 u16 16) u80 80),Z2261,Z2261⟩,⟨Z3339,(R (R Z6997 u28 28) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z550,(R (R Z4900 u117 117) u127 127),Z550,Z550⟩,⟨(R Z1653 u80 80),(R Z5597 u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2542 121),(R (R (R Z6334 u16 16) u80 80) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3614,(R Z7288 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z847 65),(R Z5029 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1837,(R (R Z5704 u117 117) u127 127),Z1837,Z1837⟩,⟨(R Z2716 u84 84),(R Z6614 u108 108),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3860,(R Z7502 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z161,(R Z4467 u127 127),(R (R Z7764 u28 28) u108 108),Z161⟩,⟨Z1116,Z5225,Z1116,Z1116⟩,⟨(R Z2077 u120 120),(R (R Z5844 u56 56) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3102,Z6861,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z366 71),Z4777,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5516,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2319,Z6122,Z2319,Z2319⟩,⟨Z3425,(R (R Z7070 u16 16) u80 80),Z3425,Z3425⟩⟩,⟨⟨Z620,Z4927,Z620,Z620⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5631 u109 109) u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2596,Z6394,Z2596,Z2596⟩,⟨Z3707,Z7344,Z3707,Z3707⟩⟩,⟨⟨(R u26 Z882 26),(R Z5052 u117 117),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1885,(R (R Z5731 u109 109) u127 127),Z1885,Z1885⟩,⟨Z2745,Z6712,Z2745,Z2745⟩,⟨Z3882,Z7538,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4588 u127 127),(R Z7813 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5255 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,(R Z5862 u127 127),Z2136,Z2136⟩,⟨(R u126 Z3195 126),Z6905,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4841 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1530 126),(R Z5543 u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2417,Z6188,Z2417,Z2417⟩,⟨Z3505,Z7096,Z3505,Z3505⟩⟩,⟨⟨(R Z677 u30 30),Z4977,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1749,Z5653,Z1749,Z1749⟩,⟨(R Z2638 u35 35),Z6460,(R Z2638 u35 35),(R Z2638 u35 35)⟩,⟨Z3754,(R (R (R Z7413 u16 16) u28 28) u80 80),Z3754,Z3754⟩⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z5114 u84 84) u127 127),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1931,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1931,Z1931⟩,⟨(R Z2848 u56 56),(R (R Z6764 u16 16) u80 80),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z4072,Z7626,Z4072,Z4072⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4104,Z7635,(R u1 Z10 1)⟩,⟨Z974,(R Z5120 u84 84),Z974,Z974⟩,⟨Z1948,(R (R (R Z5765 u56 56) u109 109) u120 120),Z1948,Z1948⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6779 u16 16) u80 80),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z247,(R (R (R Z4639 u56 56) u109 109) u120 120),(R Z7844 u108 108),Z247⟩,⟨(R u71 Z1158 71),Z5261,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2149,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z2149,Z2149⟩,⟨(R u126 Z3203 126),(R Z6922 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u26 Z450 26),Z4849,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u126 Z1546 126),(R Z5550 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u107 Z2434 107),Z6232,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3519,Z7106,Z3519,Z3519⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z4983 u109 109),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1754,(R (R Z5660 u56 56) u120 120),Z1754,Z1754⟩,⟨Z2646,Z6486,Z2646,Z2646⟩,⟨Z3762,(R (R (R Z7430 u16 16) u80 80) u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z35,Z4215,Z7702,Z35⟩,⟨Z1049,(R Z5150 u84 84),Z1049,Z1049⟩,⟨(R u7 Z1981 7),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),Z6813,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z297,(R (R Z4700 u56 56) u120 120),Z297,Z297⟩,⟨(R Z1205 u56 56),(R Z5287 u109 109),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 (R u99 Z2233 99) 107),Z5996,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3318,Z6969,Z3318,Z3318⟩⟩,⟨⟨(R Z490 u90 90),Z4883,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R (R Z5581 u56 56) u117 117) u120 120),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u57 Z2509 57),(R (R Z6300 u16 16) u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,Z7185,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z749 71),Z5005,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u107 (R u99 Z1808 99) 107),Z5691,(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨Z2680,(R Z6550 u28 28),Z2680,Z2680⟩,⟨Z3809,(R (R Z7467 u16 16) u80 80),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4409 u56 56) u120 120),(R Z7745 u28 28),(R u65 Z67 65)⟩,⟨(R Z1098 u30 30),(R (R Z5179 u84 84) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2030,(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),Z2030,Z2030⟩,⟨(R u57 Z3029 57),(R (R Z6844 u28 28) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4746,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u27 Z1358 27),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2296,Z6068,Z2296,Z2296⟩,⟨Z3355,Z7026,Z3355,Z3355⟩⟩,⟨⟨Z575,(R Z4909 u84 84),Z575,Z575⟩,⟨(R Z1658 u80 80),(R (R Z5605 u56 56) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2567,(R (R Z6348 u16 16) u80 80),Z2567,Z2567⟩,⟨Z3620,(R (R Z7298 u16 16) u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z856 65),Z5036,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1850 99),Z5710,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2725,Z6664,Z2725,Z2725⟩,⟨Z3866,(R Z7512 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z182,(R Z4524 u109 109),(R Z7783 u108 108),Z182⟩,⟨Z1124,Z5237,Z1124,Z1124⟩,⟨(R u57 Z2089 57),(R (R Z5849 u117 117) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3123 u108 108),Z6875,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4783 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1471 u30 30),Z5522,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2358 62),Z6146,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3445,(R (R Z7077 u16 16) u80 80),Z3445,Z3445⟩⟩,⟨⟨Z631,(R (R Z4934 u56 56) u120 120),Z631,Z631⟩,⟨Z1723,Z5638,Z1723,Z1723⟩,⟨Z2607,Z6408,Z2607,Z2607⟩,⟨Z3715,(R Z7366 u108 108),Z3715,Z3715⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5063 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1897,Z5736,Z1897,Z1897⟩,⟨(R u62 Z2789 62),(R Z6727 u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3976,Z7586,Z3976,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4116,(R Z7643 u28 28),(R u1 Z18 1)⟩,⟨Z982,(R (R (R Z5124 u56 56) u84 84) u120 120),Z982,Z982⟩,⟨Z1954,Z5769,Z1954,Z1954⟩,⟨(R u57 Z2940 57),(R (R (R Z6789 u16 16) u80 80) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z270,(R Z4644 u109 109),Z270,Z270⟩,⟨(R u71 Z1167 71),Z5266,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2159 u58 58),Z5960,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R (R (R Z6936 u16 16) u28 28) u80 80),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4860 u109 109),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1557,(R Z5564 u109 109),Z1557,Z1557⟩,⟨Z2459,Z6244,Z2459,Z2459⟩,⟨Z3525,(R Z7124 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z4988 u56 56) u120 120),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1758,Z5666,Z1758,Z1758⟩,⟨(R u99 Z2655 99),Z6500,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3778,(R (R (R Z7444 u16 16) u28 28) u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4240 u117 117),(R Z7723 u108 108),(R u1 Z39 1)⟩,⟨(R Z1072 u117 117),(R (R Z5156 u84 84) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1993 7),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2960 121),(R Z6825 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1222,(R (R Z5291 u109 109) u127 127),Z1222,Z1222⟩,⟨Z2254,(R Z6016 u108 108),Z2254,Z2254⟩,⟨Z3323,Z6980,Z3323,Z3323⟩⟩,⟨⟨(R u27 Z499 27),Z4889,(R u27 Z499 27),(R u27 Z499 27)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5585 u56 56) u120 120) u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),(R (R (R Z6312 u16 16) u28 28) u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3579,Z7204,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z814 1),(R Z5011 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1830,Z5696,Z1830,Z1830⟩,⟨Z2694,Z6572,Z2694,Z2694⟩,⟨Z3833,(R (R Z7488 u16 16) u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4429,(R (R Z7755 u28 28) u108 108),(R u65 Z71 65)⟩,⟨Z1105,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1105,Z1105⟩,⟨Z2057,(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),Z2057,Z2057⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6851,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4751 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R (R Z5311 u56 56) u120 120) u127 127),(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,⟨Z2302,Z6092,Z2302,Z2302⟩,⟨Z3382,Z7041,Z3382,Z3382⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4914 u84 84),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u1 Z1677 1),Z5612,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2582 u58 58),Z6360,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3675,(R (R (R Z7303 u16 16) u80 80) u108 108),Z3675,Z3675⟩⟩,⟨⟨(R u26 Z869 26),(R Z5043 u117 117),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1857,Z5715,Z1857,Z1857⟩,⟨Z2732,Z6682,Z2732,Z2732⟩,⟨Z3875,Z7520,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4548,(R Z7792 u108 108),(R (R Z190 u67 67) u84 84)⟩,⟨Z1128,Z5245,Z1128,Z1128⟩,⟨(R u57 Z2102 57),(R (R Z5854 u56 56) u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6883,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4818 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1487,(R (R Z5529 u56 56) u120 120),Z1487,Z1487⟩,⟨(R u62 Z2365 62),Z6162,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3454,Z7082,Z3454,Z3454⟩⟩,⟨⟨(R Z650 u109 109),Z4968,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1729,(R (R Z5644 u56 56) u120 120),Z1729,Z1729⟩,⟨Z2612,Z6432,Z2612,Z2612⟩,⟨Z3733,Z7390,Z3733,Z3733⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5070 u56 56) u84 84) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5741,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 Z2816 126),Z6735,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4017 u109 109),(R (R Z7593 u28 28) u108 108),(R Z4017 u109 109),(R Z4017 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4140 u84 84),(R Z7688 u28 28),(R u65 Z23 65)⟩,⟨(R Z992 u28 28),(R (R (R Z5135 u56 56) u84 84) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1966,(R Z5773 u127 127),Z1966,Z1966⟩,⟨(R (R u57 (R Z2948 u25 25) 57) u58 58),(R Z6796 u28 28),(R (R u57 (R Z2948 u25 25) 57) u58 58),(R (R u57 (R Z2948 u25 25) 57) u58 58)⟩⟩,⟨⟨Z289,(R (R Z4664 u56 56) u120 120),Z289,Z289⟩,⟨(R u71 Z1174 71),Z5271,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2171,Z5974,Z2171,Z2171⟩,⟨(R Z3232 u64 64),(R (R Z6941 u16 16) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z473,Z4866,Z473,Z473⟩,⟨(R u27 Z1566 27),(R (R Z5569 u56 56) u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6260,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3547,Z7146,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z720 7),Z4992,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1762,(R Z5671 u127 127),Z1762,Z1762⟩,⟨Z2661,Z6524,Z2661,Z2661⟩,⟨Z3784,(R (R Z7453 u16 16) u80 80),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4248,(R Z7735 u28 28),(R u1 Z43 1)⟩,⟨Z1076,(R (R Z5170 u84 84) u109 109),Z1076,Z1076⟩,⟨(R u71 Z2012 71),(R (R (R Z5820 u56 56) u109 109) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2964 121),Z6834,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4724 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5295 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2258,Z6028,Z2258,Z2258⟩,⟨Z3331,(R Z6993 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R (R Z4895 u56 56) u120 120),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨Z1641,Z5592,Z1641,Z1641⟩,⟨(R u57 Z2525 57),(R (R Z6328 u16 16) u80 80),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3595,Z7262,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5018 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1834,(R Z5701 u127 127),Z1834,Z1834⟩,⟨(R Z2713 u120 120),Z6592,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3854,(R Z7497 u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4459 u56 56) u120 120),(R Z7760 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1113,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1113,Z1113⟩,⟨Z2069,(R (R Z5840 u56 56) u120 120),Z2069,Z2069⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6858,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4772,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1443 u90 90) u91 91),Z5511,(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2313,(R (R Z6112 u16 16) u80 80),Z2313,Z2313⟩,⟨Z3388,Z7055,Z3388,Z3388⟩⟩,⟨⟨Z599,(R Z4919 u84 84),Z599,Z599⟩,⟨(R u65 Z1694 65),(R Z5626 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2589,Z6384,Z2589,Z2589⟩,⟨Z3691,(R Z7322 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u26 Z878 26),(R (R Z5048 u56 56) u120 120),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1871,(R (R Z5728 u109 109) u117 117),Z1871,Z1871⟩,⟨Z2741,(R Z6700 u108 108),Z2741,Z2741⟩,⟨Z3879,(R (R Z7527 u28 28) u108 108),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4577 u56 56) u120 120),(R Z7808 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5250 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),(R (R Z5859 u117 117) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3182 62),Z6895,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4830 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1497,(R Z5538 u117 117),Z1497,Z1497⟩,⟨Z2404,(R (R Z6176 u16 16) u80 80),Z2404,Z2404⟩,⟨Z3498,Z7090,Z3498,Z3498⟩⟩,⟨⟨Z659,Z4973,Z659,Z659⟩,⟨Z1743,(R (R Z5650 u56 56) u120 120),Z1743,Z1743⟩,⟨(R Z2634 u35 35),Z6442,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3739,(R (R Z7406 u16 16) u80 80),Z3739,Z3739⟩⟩,⟨⟨Z940,(R (R Z5107 u84 84) u109 109),Z940,Z940⟩,⟨Z1926,(R Z5748 u117 117),Z1926,Z1926⟩,⟨Z2836,(R Z6744 u108 108),Z2836,Z2836⟩,⟨(R (R Z4039 u56 56) u120 120),(R Z7608 u108 108),(R (R Z4039 u56 56) u120 120),(R (R Z4039 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4184 u84 84),(R Z7694 u28 28),(R u65 Z31 65)⟩,⟨Z1032,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1032,Z1032⟩,⟨(R Z1974 u110 110),Z5777,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2952 121),Z6807,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z293,(R (R Z4683 u56 56) u120 120),Z293,Z293⟩,⟨Z1187,Z5275,Z1187,Z1187⟩,⟨(R (R Z2188 u108 108) u110 110),Z5984,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨(R u126 Z3302 126),(R Z6955 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z484,(R Z4878 u109 109),Z484,Z484⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5576 u127 127),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),Z6284,(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3566,(R Z7163 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4999 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u107 (R u99 Z1796 99) 107),(R (R Z5686 u109 109) u127 127),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨Z2670,(R Z6534 u28 28),Z2670,Z2670⟩,⟨Z3803,(R (R Z7458 u16 16) u80 80),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4392 u109 109),(R Z7740 u28 28),(R u65 Z63 65)⟩,⟨Z1082,(R (R Z5174 u84 84) u117 117),Z1082,Z1082⟩,⟨(R u71 Z2019 71),(R (R (R Z5825 u56 56) u109 109) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,(R Z6839 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z326 71),Z4737,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z5300 u56 56) u120 120),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2262,Z6048,Z2262,Z2262⟩,⟨Z3341,(R Z6999 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z555,(R (R Z4901 u56 56) u120 120),Z555,Z555⟩,⟨Z1654,Z5598,Z1654,Z1654⟩,⟨(R u121 Z2547 121),(R (R (R Z6336 u16 16) u80 80) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,(R (R Z7293 u16 16) u80 80),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z849 65),(R Z5030 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1838,(R (R Z5705 u56 56) u120 120),Z1838,Z1838⟩,⟨(R (R Z2717 u84 84) u120 120),Z6622,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3861,Z7504,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z162,(R Z4468 u127 127),(R (R Z7765 u28 28) u108 108),Z162⟩,⟨Z1118,(R Z5227 u109 109),Z1118,Z1118⟩,⟨(R Z2079 u120 120),Z5845,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3115,Z6869,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z367 71),Z4778,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1447,(R Z5517 u117 117),Z1447,Z1447⟩,⟨Z2320,Z6124,Z2320,Z2320⟩,⟨Z3427,(R (R Z7071 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z621,(R Z4929 u109 109),Z621,Z621⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5632,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2598,Z6395,Z2598,Z2598⟩,⟨Z3708,(R Z7353 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z887,(R (R Z5054 u56 56) u120 120),Z887,Z887⟩,⟨Z1888,Z5732,Z1888,Z1888⟩,⟨Z2772,(R (R Z6716 u16 16) u80 80),Z2772,Z2772⟩,⟨Z3883,Z7566,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4627 u109 109),Z7815,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),Z5256,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2140,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2140,Z2140⟩,⟨(R u126 Z3197 126),Z6906,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4843,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1535 126),Z5544,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2423 u43 43),Z6192,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3509,Z7098,Z3509,Z3509⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4978 u127 127),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1750,(R Z5655 u109 109),Z1750,Z1750⟩,⟨(R Z2639 u35 35),Z6472,(R Z2639 u35 35),(R Z2639 u35 35)⟩,⟨Z3756,(R (R (R Z7419 u16 16) u80 80) u108 108),Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R Z5115 u84 84),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1937,(R Z5752 u127 127),Z1937,Z1937⟩,⟨(R Z2849 u56 56),(R Z6769 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z4084,(R Z7628 u108 108),Z4084,Z4084⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33378 ok33378)
