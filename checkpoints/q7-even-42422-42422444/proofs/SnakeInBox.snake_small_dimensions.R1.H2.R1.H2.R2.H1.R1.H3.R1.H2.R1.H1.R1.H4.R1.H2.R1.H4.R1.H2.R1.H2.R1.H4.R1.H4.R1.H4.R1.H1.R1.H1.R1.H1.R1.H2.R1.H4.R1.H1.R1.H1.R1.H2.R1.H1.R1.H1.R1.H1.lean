import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s40532 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342685) (lf 855785094336987158) (lf 57349)) (node (lf 1351717) (lf 116553870163992) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 9371981917422762115126) (lf 58829979639883) (lf 58829979639883)) (node (lf 109412288176133265261412394) (lf 137998776270870) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 79174032212100) (lf 94560952975371) (lf 972878685722574886) (lf 79174032212100)) (node (lf 3288719403) (lf 116560447045686) (lf 3288719403) (lf 3288719403)) (node (lf 1728659) (lf 981901273039798336) (lf 1728659) (lf 1728659)) (node (lf 8523800631) (lf 1130534359494672422) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456909) (lf 1026915282369413164) (lf 999917870841004102) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 126459138850916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278219) (lf 981896876067078220) (lf 51133398278219) (lf 51133398278219)) (node (lf 3252619) (lf 138003608223824) (lf 3252619) (lf 3252619))) (node (node (lf 12684894363) (lf 981901276328181844) (lf 12684894363) (lf 12684894363)) (node (lf 55531042086981) (lf 8412724198492798189612) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179297) (lf 1130488177992351752) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178801) (lf 6493920523659648335884) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597573) (lf 3539301) (lf 7453223280784909303834) (lf 1597573)) (node (lf 10847144912192639614982) (lf 1008916274136809496) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535388921925) (lf 1026930672914726970) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718439) (lf 1130514567479771162) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887797105876965343236) (lf 123154631229464) (lf 972870984980430890) (lf 9887797105876965343236)) (node (lf 16040452267) (lf 868410) (lf 16040452267) (lf 16040452267)) (node (lf 12544200349672429617172) (lf 125351439925312) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 206716307161176) (lf 1130525564072607792) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14161207443) (lf 109960223064122) (lf 14161207443) (lf 14161207443)) (node (lf 1548461) (lf 94562295431212) (lf 1548461) (lf 1548461)) (node (lf 1126021967331803290) (lf 8412697198885266473044) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195149) (lf 666607518621007880) (lf 3195149) (lf 3195149))) (node (node (lf 4228128799) (lf 123152416636939) (lf 4228128799) (lf 4228128799)) (node (lf 125908377247941) (lf 900819985864540214) (lf 125908377247941) (lf 125908377247941)) (node (lf 1035953273856082082) (lf 1103500665089097736) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391803) (lf 7969732107153134878732) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3473779) (lf 8191093047033168429088) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 1144030862041055256) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465227) (lf 1144030862041055290) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 134700912476192) (lf 974931) (lf 974931))) (node (node (lf 647179) (lf 13422878792) (lf 107764488126532) (lf 647179)) (node (lf 3959873587) (lf 123158724870216) (lf 3959873587) (lf 3959873587)) (node (lf 16577716375) (lf 8486457146985404858440) (lf 16577716375) (lf 16577716375)) (node (lf 893021) (lf 16845832296) (lf 893021) (lf 893021))) (node (node (lf 10256632915856673923078) (lf 116553870213131) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 140200551833775) (lf 1026915279751872556) (lf 140200551833775) (lf 140200551833775)) (node (lf 12913288357382577569822) (lf 9372062998708729348180) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3227927) (lf 747672311913824264) (lf 3227927) (lf 3227927))) (node (node (lf 14966579351) (lf 14630469656) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 1035927976698970166) (lf 1646665) (lf 1646665)) (node (lf 65428391796839) (lf 134702523580428) (lf 65428391796839) (lf 65428391796839)) (node (lf 3342661) (lf 76972793921548) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221798021) (lf 3473789) (lf 828753601907441700) (lf 13221798021)) (node (lf 11068532859376786243596) (lf 11543199788) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750363153) (lf 1144040757645852730) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023603) (lf 134701180911652) (lf 2023603) (lf 2023603))) (node (node (lf 1695903) (lf 1106026) (lf 999917876880851032) (lf 1695903)) (node (lf 11437512780695877238806) (lf 125358553464916) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769369) (lf 9150611991234194735176) (lf 66526963769369) (lf 66526963769369)) (node (lf 140204310388959) (lf 1130522266879852612) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 48930482233353) (lf 981894678989979720) (lf 48930482233353) (lf 48930482233353)) (node (lf 5033730115) (lf 8412634126500250615852) (lf 5033730115) (lf 5033730115)) (node (lf 9371954918371161129118) (lf 9371972933313251541088) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3178789) (lf 882780300735184904) (lf 3178789) (lf 3178789))) (node (node (lf 2617548835) (lf 1116987273641295896) (lf 2617548835) (lf 2617548835)) (node (lf 57729259970569) (lf 9371864823832450269238) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755045) (lf 134702523645972) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211601) (lf 1071957876316946452) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548869) (lf 3277151) (lf 972878684648833046) (lf 548869)) (node (lf 6778298373) (lf 7114014744) (lf 6778298373) (lf 6778298373)) (node (lf 99740291233317385855918090) (lf 116553870213178) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315742797) (lf 1130491477735243802) (lf 7315742797) (lf 7315742797))) (node (node (lf 109960827576454) (lf 3892510731) (lf 91264834388006) (lf 109960827576454)) (node (lf 3154468903) (lf 126456051843126) (lf 3154468903) (lf 3154468903)) (node (lf 48933972369429) (lf 1144030862041055296) (lf 48933972369429) (lf 48933972369429)) (node (lf 2040055) (lf 1130507971483648042) (lf 2040055) (lf 2040055))) (node (node (lf 792721505079361672) (lf 1116987274916986924) (lf 111057654382666) (lf 792721505079361672)) (node (lf 1515702) (lf 15435907174) (lf 1515702) (lf 1515702)) (node (lf 52232909905947) (lf 1008918473831350348) (lf 52232909905947) (lf 52232909905947)) (node (lf 3350935) (lf 138003205652568) (lf 3350935) (lf 3350935))) (node (node (lf 10805747853) (lf 1117009264881107028) (lf 10805747853) (lf 10805747853)) (node (lf 112713432342723) (lf 9371954890327439704108) (lf 112713432342723) (lf 112713432342723)) (node (lf 1153045214564909216) (lf 1130496974085505032) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3326257) (lf 666609715362562060) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1597575) (lf 3359083) (lf 6494019610548032061466) (lf 1597575)) (node (lf 127005875364007) (lf 1117002666804314136) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132727140421) (lf 1144024264971190330) (lf 51132727140421) (lf 51132727140421)) (node (lf 17114718383) (lf 1130534358689366042) (lf 17114718383) (lf 17114718383))) (node (node (lf 11611021453) (lf 126452897726488) (lf 96762392526896) (lf 11611021453)) (node (lf 1450033) (lf 13690830912) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 1144040757645852736) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153058410315284696) (lf 16443179078) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1220629) (lf 123151745236999) (lf 1220629) (lf 1220629)) (node (lf 35738356244511) (lf 981879282807029804) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241869909) (lf 9371927890719907987540) (lf 6241869909) (lf 6241869909)) (node (lf 3326221) (lf 8191029983444245594120) (lf 3326221) (lf 3326221))) (node (node (lf 6375596059) (lf 1117019160485757030) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172896167502018) (lf 1008906378532044854) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731139018789) (lf 1130534357481406472) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244351) (lf 7453250294686092181516) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483200005) (lf 3408249) (lf 101165807747104) (lf 2483200005)) (node (lf 95669055742090) (lf 119853881704472) (lf 95669055742090) (lf 95669055742090)) (node (lf 5302214727) (lf 119853881704506) (lf 5302214727) (lf 5302214727)) (node (lf 1007667) (lf 1103473179177041956) (lf 1007667) (lf 1007667))) (node (node (lf 1187979) (lf 14228217940) (lf 12348686406) (lf 1187979)) (node (lf 20669939748) (lf 136352864600136) (lf 20669939748) (lf 20669939748)) (node (lf 135254427451542) (lf 8265123239698251857992) (lf 135254427451542) (lf 135254427451542)) (node (lf 2105589) (lf 138001460543550) (lf 2105589) (lf 2105589))) (node (node (lf 12282159251) (lf 123151745286155) (lf 12282159251) (lf 12282159251)) (node (lf 139650796011678) (lf 1144008871808335916) (lf 139650796011678) (lf 139650796011678)) (node (lf 15101321423) (lf 9150593986731289870426) (lf 15101321423) (lf 15101321423)) (node (lf 3490073) (lf 855785093397463048) (lf 3490073) (lf 3490073))) (node (node (lf 35736342700049) (lf 868376) (lf 35736342700049) (lf 35736342700049)) (node (lf 40136939708425) (lf 7822320307239519846454) (lf 40136939708425) (lf 40136939708425)) (node (lf 65428391780423) (lf 1103492968776024076) (lf 65428391780423) (lf 65428391780423)) (node (lf 3260743) (lf 675621312663830548) (lf 3260743) (lf 3260743)))) (node (node (node (lf 319495) (lf 3383707) (lf 792723701350400036) (lf 319495)) (node (lf 103915460059301) (lf 116559775957036) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396644407632502259728) (lf 954873077803057216) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859795) (lf 1130534359360454692) (lf 1859795) (lf 1859795))) (node (node (lf 1140957193) (lf 16643981323) (lf 130854232637544) (lf 1140957193)) (node (lf 105015777091751) (lf 139652204838996) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885013) (lf 9371981927318366765128) (lf 16711885013) (lf 16711885013)) (node (lf 9445881521099733975230) (lf 138002265882694) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 50031738740763) (lf 1035937874518523976) (lf 50031738740763) (lf 50031738740763)) (node (lf 6644359235) (lf 9371864818334892130348) (lf 6644359235) (lf 6644359235)) (node (lf 53332690051105) (lf 1144037459111002208) (lf 53332690051105) (lf 53332690051105)) (node (lf 3211559) (lf 74773770584072) (lf 3211559) (lf 3211559))) (node (node (lf 3422871587) (lf 900819985864507416) (lf 3422871587) (lf 3422871587)) (node (lf 57730333745161) (lf 9371900852629469298742) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282196222757368004680) (lf 137998642053140) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3277139) (lf 972858889278636052) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 286739) (lf 3440993) (lf 82468741365782) (lf 286739)) (node (lf 94569074278532) (lf 116553870213144) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410282221763) (lf 126450682822714) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315497005) (lf 1103475377529241626) (lf 7315497005) (lf 7315497005))) (node (node (lf 352267) (lf 4295163915) (lf 7969786166841337839658) (lf 352267)) (node (lf 7449468967) (lf 524346) (lf 7449468967) (lf 7449468967)) (node (lf 51133264076869) (lf 119853881704512) (lf 51133264076869) (lf 51133264076869)) (node (lf 17114783927) (lf 138000118448170) (lf 17114783927) (lf 17114783927))) (node (node (lf 5570207763) (lf 900819990092513334) (lf 999917871512141912) (lf 5570207763)) (node (lf 2031801) (lf 17046683754) (lf 2031801) (lf 2031801)) (node (lf 104576584816600607743361050) (lf 9150611993433217990732) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3383707) (lf 5460866824533992112136) (lf 3383707) (lf 3383707))) (node (node (lf 87971266199692) (lf 1026940571136852058) (lf 87971266199692) (lf 87971266199692)) (node (lf 125907840311491) (lf 9371972904725949218860) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913040483) (lf 1130507969201946632) (lf 6913040483) (lf 6913040483)) (node (lf 3473717) (lf 8191020978444014092300) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335443) (lf 3506539) (lf 7453250302382673575962) (lf 1335443)) (node (lf 1035927981531652230) (lf 1026932871938015256) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 100344827939107644646129676) (lf 1035940071326974010) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17248936113) (lf 1130496975696117792) (lf 17248936113) (lf 17248936113))) (node (node (lf 112711552835717) (lf 11543863340) (lf 882809992917844030) (lf 112711552835717)) (node (lf 1369129474381430800) (lf 15301640256) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1098995421161226388) (lf 8043699260418551283784) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056315) (lf 16443179088) (lf 2056315) (lf 2056315))) (node (node (lf 14295408773) (lf 126453166161978) (lf 14295408773) (lf 14295408773)) (node (lf 34638576148527) (lf 94565114003500) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241820749) (lf 9150593983432754987092) (lf 6241820749) (lf 6241820749)) (node (lf 3260687) (lf 828750301493461000) (lf 3260687) (lf 3260687))) (node (node (lf 10805829787) (lf 1144050654123114616) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172895966150788) (lf 1116992771199549494) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13134568224772871192612) (lf 1130485979237498892) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3375425) (lf 792710507210866700) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000343173) (lf 3506553) (lf 882793492593016864) (lf 10000343173)) (node (lf 26941055131685) (lf 1117015860944044056) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 1035951066443415610) (lf 7449731143) (lf 7449731143)) (node (lf 13651140118577370775602) (lf 101166076616740) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1695889) (lf 15033524320) (lf 130854232637510) (lf 1695889)) (node (lf 1499191) (lf 123158993305676) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 9150566955237920948296) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089087) (lf 1130525565012131902) (lf 2089087) (lf 2089087))) (node (node (lf 13745439023113) (lf 7114063883) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356162593) (lf 8265042159511796252716) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862815) (lf 9150612001129799385178) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277083) (lf 972878683709308936) (lf 3277083) (lf 3277083))) (node (node (lf 10625612834976808763408) (lf 94561892663320) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 57730333745223) (lf 8486403093894271664182) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407143526567) (lf 1103503963892465676) (lf 131407143526567) (lf 131407143526567)) (node (lf 3195211) (lf 720657311219318804) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1368199) (lf 3539327) (lf 972867686445547556) (lf 1368199)) (node (lf 103915728511117) (lf 126455380754476) (lf 103915728511117) (lf 103915728511117)) (node (lf 5704933395) (lf 1117002666804314176) (lf 5704933395) (lf 5704933395)) (node (lf 2040053) (lf 101166210834470) (lf 2040053) (lf 2040053))) (node (node (lf 2214731785) (lf 94561892663307) (lf 972885277557702724) (lf 2214731785)) (node (lf 105015642841255) (lf 14630600794) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709622493385) (lf 8043735291414593568844) (lf 123709622493385) (lf 123709622493385)) (node (lf 17249067233) (lf 138003608223814) (lf 17249067233) (lf 17249067233))) (node (node (lf 10404369013426501148682) (lf 1144024264971190283) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 14161633475) (lf 954857686116761644) (lf 14161633475) (lf 14161633475)) (node (lf 53332555800657) (lf 1144039658134257764) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326247) (lf 972852293282758664) (lf 3326247) (lf 3326247))) (node (node (lf 12013838499) (lf 1008906378532012056) (lf 12013838499) (lf 12013838499)) (node (lf 118760746287240) (lf 8412724203990356328502) (lf 118760746287240) (lf 118760746287240)) (node (lf 61030211084363) (lf 1130496975025029142) (lf 61030211084363) (lf 61030211084363)) (node (lf 3473749) (lf 81370840432660) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1106053) (lf 3391845) (lf 82470352060438) (lf 1106053)) (node (lf 125355869642884) (lf 7114063896) (lf 125355869642884) (lf 125355869642884)) (node (lf 981897982156300426) (lf 918844280247222330) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826438291535) (lf 138001058578458) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1400971) (lf 116557292929048) (lf 101166479114282) (lf 1400971)) (node (lf 12819243183) (lf 14630469690) (lf 12819243183) (lf 12819243183)) (node (lf 12544200349672429731908) (lf 1035951066443415616) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2039929) (lf 1130507971886301232) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 1116992772206690358) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909034) (lf 7527091331768779194412) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610245001371) (lf 1117004865827848268) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 666607516339306504) (lf 3260681) (lf 3260681))) (node (node (lf 103364831641740) (lf 1117012563684425818) (lf 103364831641740) (lf 103364831641740)) (node (lf 112713432342661) (lf 1116987273641803820) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369789635) (lf 137997836664840) (lf 15369789635) (lf 15369789635)) (node (lf 3408183) (lf 6272586616372495335436) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1089541) (lf 3482023) (lf 909811792090808346) (lf 1089541)) (node (lf 58827831877675) (lf 1026937269984591896) (lf 58827831877675) (lf 58827831877675)) (node (lf 13758972044) (lf 1008922871206674490) (lf 13758972044) (lf 13758972044)) (node (lf 17181819056) (lf 1130507970812559392) (lf 17181819056) (lf 17181819056))) (node (node (lf 253969) (lf 1138746) (lf 972881985465417790) (lf 253969)) (node (lf 1466419) (lf 17046683712) (lf 1466419) (lf 1466419)) (node (lf 16577716441) (lf 9371864833728054919240) (lf 16577716441) (lf 16577716441)) (node (lf 1007675) (lf 138003206307928) (lf 1007675) (lf 1007675))) (node (node (lf 30238650343447) (lf 136348770959418) (lf 30238650343447) (lf 30238650343447)) (node (lf 96111964126363120197550110) (lf 918828887084367916) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825498701855) (lf 9371972926716181774420) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227925) (lf 720650714149552136) (lf 3227925) (lf 3227925))) (node (node (lf 10671579287) (lf 524312) (lf 10671579287) (lf 10671579287)) (node (lf 98531217785703672605851654) (lf 954863182198341686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134155788370084) (lf 1103472078054785036) (lf 134155788370084) (lf 134155788370084)) (node (lf 3522881) (lf 909828289194442764) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 3375485) (lf 87967910117408) (lf 11074117765)) (node (lf 59926403964965) (lf 1144039658134208536) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040845519) (lf 125351439925306) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 134701180829732) (lf 2007219) (lf 2007219))) (node (node (lf 1302663) (lf 15435874311) (lf 118759604551760) (lf 1302663)) (node (lf 65425170161703) (lf 136353133035596) (lf 65425170161703) (lf 65425170161703)) (node (lf 48933972287513) (lf 9150593976835685220424) (lf 48933972287513) (lf 48933972287513)) (node (lf 14093884496544902529086) (lf 138001863196740) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 48929945346057) (lf 139646432968715) (lf 48929945346057) (lf 48929945346057)) (node (lf 1441187619047604256) (lf 9371846803936382615596) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202699612367) (lf 9372063002007264231514) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211553) (lf 855758702970912776) (lf 3211553) (lf 3211553))) (node (node (lf 15100813471) (lf 1008900880973791256) (lf 15100813471) (lf 15100813471)) (node (lf 57729796874309) (lf 7822338321638029361206) (lf 57729796874309) (lf 57729796874309)) (node (lf 130857387704486) (lf 1130488178797658132) (lf 130857387704486) (lf 130857387704486)) (node (lf 3391821) (lf 101165002522644) (lf 3391821) (lf 3391821)))) (node (node (node (lf 79791760533807327459983364) (lf 9060171787) (lf 882806693175001126) (lf 79791760533807327459983364)) (node (lf 846773498580123788) (lf 12214288438) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14295916739) (lf 1035940071326974016) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 137999849930790) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436088337) (lf 900814492802809900) (lf 972885278631592004) (lf 5436088337)) (node (lf 135802505322647) (lf 126458870415456) (lf 135802505322647) (lf 135802505322647)) (node (lf 1117015867454554312) (lf 9150539935839179931724) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162371) (lf 138002265931850) (lf 3162371) (lf 3162371))) (node (node (lf 14698111123) (lf 1035940073810214988) (lf 14698111123) (lf 14698111123)) (node (lf 55531042021443) (lf 8412697176895033917484) (lf 55531042021443) (lf 55531042021443)) (node (lf 12986944728738600517712) (lf 1144050653250650218) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326251) (lf 5903624713299868942348) (lf 3326251) (lf 3326251))) (node (node (lf 15235080355) (lf 1144014369366392856) (lf 15235080355) (lf 15235080355)) (node (lf 118760746287240) (lf 1026920777712959542) (lf 118760746287240) (lf 118760746287240)) (node (lf 61030076604459) (lf 1130507970141470742) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391835) (lf 720658408449245206) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90117) (lf 3162463) (lf 101165136658454) (lf 90117)) (node (lf 3020202019) (lf 119852807700504) (lf 3020202019) (lf 3020202019)) (node (lf 58829979607107) (lf 1144014369366818870) (lf 58829979607107) (lf 58829979607107)) (node (lf 109412288167125515646877738) (lf 1130525562327777302) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 900799099506311300) (lf 94567328481304) (lf 999900283486847014) (lf 900799099506311300)) (node (lf 3288719399) (lf 119858981978166) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 1008922871206674496) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 1130500274902138922) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715081) (lf 94565113888775) (lf 118754235842630) (lf 10805715081)) (node (lf 9076626847213796245654) (lf 15301689444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 51133398278171) (lf 9150566957436944203852) (lf 51133398278171) (lf 51133398278171)) (node (lf 3260675) (lf 16442523728) (lf 3260675) (lf 3260675))) (node (node (lf 10403094669) (lf 1008922873824018516) (lf 10403094669) (lf 10403094669)) (node (lf 55531042021381) (lf 8486511174787770613804) (lf 55531042021381) (lf 55531042021381)) (node (lf 141302345441441) (lf 1130491476527284232) (lf 141302345441441) (lf 141302345441441)) (node (lf 3211569) (lf 828743704692031500) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1138823) (lf 3457383) (lf 6272640667264605274138) (lf 1138823)) (node (lf 10847144912193109417990) (lf 1026930672914726936) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 59928820162635) (lf 1035937872303685690) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911055) (lf 137999044706330) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000834017446539126980612) (lf 125353386082328) (lf 855785096081817648) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 16643981370) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530437) (lf 1117018059967332416) (lf 119311307530437) (lf 119311307530437)) (node (lf 206716307046488) (lf 134702926594110) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 12013756563) (lf 112159514787898) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 900814488306401324) (lf 1564735) (lf 1564735)) (node (lf 1126020317460381850) (lf 8486484175180238897236) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244301) (lf 828744803935240200) (lf 3244301) (lf 3244301))) (node (node (lf 6375612447) (lf 1117015860944044039) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289221) (lf 918834384642457654) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 1130525561388253192) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 738667311682322444) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409392645) (lf 3506547) (lf 828753601639006240) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 1008926169741606936) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 1008926169741606970) (lf 5436465223) (lf 5436465223)) (node (lf 974899) (lf 137999447359520) (lf 974899) (lf 974899))) (node (node (lf 385055) (lf 13422911560) (lf 909834889216999492) (lf 385055)) (node (lf 12282388643) (lf 125357748158536) (lf 12282388643) (lf 12282388643)) (node (lf 135254830153938) (lf 954873079279550536) (lf 135254830153938) (lf 135254830153938)) (node (lf 208915397443676) (lf 134706147819630) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 10256632915856606773254) (lf 119852807749643) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 140200551833759) (lf 1035922479140831276) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101321435) (lf 8412724223781565628506) (lf 15101321435) (lf 15101321435)) (node (lf 3277079) (lf 828755799051681800) (lf 3277079) (lf 3277079))) (node (node (lf 14966841503) (lf 15033171992) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453701) (lf 100062672191542) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029942616135) (lf 1130507969470382092) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162439) (lf 972854492306014220) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 3506557) (lf 7969759141945038684196) (lf 1105927)) (node (lf 97318390292645) (lf 11543248940) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553310987325458780586000) (lf 136347495776314) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056419) (lf 137999715794980) (lf 2056419) (lf 2056419))) (node (node (lf 1695919) (lf 868363) (lf 118759604682840) (lf 1695919)) (node (lf 105015777091763) (lf 126458065109076) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426767385) (lf 9371972920119112007752) (lf 66526426767385) (lf 66526426767385)) (node (lf 140203773386943) (lf 1130525565414785092) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10330573011789929414664) (lf 981894679258415176) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 5570601027) (lf 8486421102795223040044) (lf 5570601027) (lf 5570601027)) (node (lf 1843297) (lf 9150621011627589025888) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 74772159971336) (lf 3195173) (lf 3195173))) (node (node (lf 2885984291) (lf 1144008871808172056) (lf 2885984291) (lf 2885984291)) (node (lf 57730333810761) (lf 8265096208204882935862) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273498697) (lf 1130507970007253012) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244369) (lf 855765297758978068) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 101165136936982) (lf 155659)) (node (lf 10773348923200854310916) (lf 139646432919576) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291233317385788735498) (lf 119852807749690) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742765) (lf 1103472078994309146) (lf 7315742765) (lf 7315742765))) (node (node (lf 1138699) (lf 9328607256) (lf 91266445000742) (lf 1138699)) (node (lf 4228243499) (lf 12214681654) (lf 4228243499) (lf 4228243499)) (node (lf 51132995625029) (lf 1008926169741606976) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130743) (lf 1130511270018580522) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 1144008871808172043) (lf 972888577166475338) (lf 1204243)) (node (lf 16644513974) (lf 136354877866086) (lf 16644513974) (lf 16644513974)) (node (lf 52232909840411) (lf 9150593979034708475980) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 138003608305758) (lf 3449251) (lf 3449251))) (node (node (lf 12684894357) (lf 1144030862645379156) (lf 12684894357) (lf 12684894357)) (node (lf 117111478853827) (lf 8486529189186280128556) (lf 117111478853827) (lf 117111478853827)) (node (lf 140752589668512) (lf 1130500272620437512) (lf 140752589668512) (lf 140752589668512)) (node (lf 3375413) (lf 7453151215494289850380) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204363) (lf 3391851) (lf 828755800259641370) (lf 1204363)) (node (lf 819750800901554310) (lf 1144024264971190296) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928820162629) (lf 981896874993221690) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773452495) (lf 1103472079396962336) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 13758505101) (lf 136348502523928) (lf 96764003139632) (lf 13758505101)) (node (lf 35737416622125) (lf 14227767360) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098997070630109380) (lf 136347495776320) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1153058410315284664) (lf 16845832262) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5704458261) (lf 123154631229498) (lf 5704458261) (lf 5704458261)) (node (lf 69823350956091) (lf 1008900880973905964) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241869901) (lf 8412724220483030745172) (lf 6241869901) (lf 6241869901)) (node (lf 3162383) (lf 675614717875765256) (lf 3162383) (lf 3162383))) (node (node (lf 4228112407) (lf 136348770959466) (lf 4228112407) (lf 4228112407)) (node (lf 7822338331541218279556) (lf 1026920777309962294) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13134568226422340206660) (lf 1103463281961631756) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3277119) (lf 7969759128750899150860) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630683653) (lf 3424633) (lf 972878685319921696) (lf 4630683653)) (node (lf 94569476931722) (lf 1026943867054456856) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989323) (lf 1117012562409111610) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 1103475378200330276) (lf 811091) (lf 811091))) (node (node (lf 1187975) (lf 14630871130) (lf 118759604551750) (lf 1187975)) (node (lf 20669939732) (lf 139651399532616) (lf 20669939732) (lf 20669939732)) (node (lf 135254830153878) (lf 8412697192288196706376) (lf 135254830153878) (lf 135254830153878)) (node (lf 2105533) (lf 1130514569895690302) (lf 2105533) (lf 2105533))) (node (node (lf 12282224791) (lf 125351036977163) (lf 12282224791) (lf 12282224791)) (node (lf 139650795946142) (lf 7527172396562072010796) (lf 139650795946142) (lf 139650795946142)) (node (lf 17114603743) (lf 9371954915616207143002) (lf 17114603743) (lf 17114603743)) (node (lf 3162395) (lf 882806691161735176) (lf 3162395) (lf 3162395))) (node (node (lf 53328528744465) (lf 16643981336) (lf 53328528744465) (lf 53328528744465)) (node (lf 48933703852103) (lf 8043681236124437119030) (lf 48933703852103) (lf 48933703852103)) (node (lf 61029808136231) (lf 1130514566540247052) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293511) (lf 828750302298767380) (lf 3293511) (lf 3293511)))) (node (node (node (lf 581639) (lf 3408255) (lf 855785095276511268) (lf 581639)) (node (lf 95119232770189) (lf 119858310889516) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632368042000) (lf 981894675969933376) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1859763) (lf 1130496976098770982) (lf 1859763) (lf 1859763))) (node (node (lf 2214731789) (lf 16644137080) (lf 104460584534078) (lf 2214731789)) (node (lf 105015777091735) (lf 123159932829786) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272265) (lf 1117002666804592712) (lf 15101272265) (lf 15101272265)) (node (lf 9408965512754617893054) (lf 16442327110) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 50031738707987) (lf 109960223342664) (lf 50031738707987) (lf 50031738707987)) (node (lf 13624713411) (lf 8043735273822407524396) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018385) (lf 9372063005305799114848) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227943) (lf 909801898499457032) (lf 3227943) (lf 3227943))) (node (node (lf 6644097059) (lf 918834384642424856) (lf 6644097059) (lf 6644097059)) (node (lf 99135754527527676485861384) (lf 8412697182392592056374) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1621353597059760200) (lf 1130488178931875862) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3375445) (lf 81370840350740) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548883) (lf 3490145) (lf 972859988790263830) (lf 548883)) (node (lf 125355869642914) (lf 119852807749656) (lf 125355869642914) (lf 125355869642914)) (node (lf 120410416439491) (lf 7114063930) (lf 120410416439491) (lf 120410416439491)) (node (lf 1957999) (lf 1130496975293464602) (lf 1957999) (lf 1957999))) (node (node (lf 614411) (lf 109960223064088) (lf 792726999885283370) (lf 614411)) (node (lf 7449600047) (lf 13422362682) (lf 7449600047) (lf 7449600047)) (node (lf 51133264076821) (lf 1117012562409111616) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023655) (lf 1130525563669954602) (lf 2023655) (lf 2023655))) (node (node (lf 1812127763) (lf 918834388602028086) (lf 1071975465952804952) (lf 1812127763)) (node (lf 34638576115755) (lf 139654620758136) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825607806998102042) (lf 9371972922318135263308) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178761) (lf 630578719320277000) (lf 3178761) (lf 3178761))) (node (node (lf 103364831690900) (lf 1035947770123173978) (lf 103364831690900) (lf 103364831690900)) (node (lf 125908377182403) (lf 1035922479409578028) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181475939) (lf 1103489669972656136) (lf 7181475939) (lf 7181475939)) (node (lf 3506485) (lf 666609717644263436) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597587) (lf 3285391) (lf 765696606027989018) (lf 1597587)) (node (lf 8486322024707295297670) (lf 112157300195352) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 112157300195386) (lf 112713566560397) (lf 112713566560397)) (node (lf 2097390) (lf 1130500274231050272) (lf 2097390) (lf 2097390))) (node (node (lf 13758734477) (lf 12214919222) (lf 104465953243198) (lf 13758734477)) (node (lf 11879702701) (lf 15435874368) (lf 11879702701) (lf 11879702701)) (node (lf 1098997070629994644) (lf 8412634141893413404744) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1040507) (lf 16845832272) (lf 1040507) (lf 1040507))) (node (node (lf 116558232961156) (lf 7114014731) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823216705591) (lf 1116987273641410604) (lf 69823216705591) (lf 69823216705591)) (node (lf 12839366271999406669900) (lf 9371954912317672259668) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3293455) (lf 720650711867850760) (lf 3293455) (lf 3293455))) (node (node (lf 10805829783) (lf 11543085080) (lf 10805829783) (lf 10805829783)) (node (lf 8412670172896167501956) (lf 1144014369366425654) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13134568226422339960868) (lf 1130488178260787212) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3408193) (lf 855785093665898508) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074084997) (lf 3539321) (lf 882793493264105504) (lf 11074084997)) (node (lf 26941055131661) (lf 1144037459110920216) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 123152416636986) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 138001058660388) (lf 2023669) (lf 2023669))) (node (node (lf 1302667) (lf 15301927012) (lf 111063023091786) (lf 1302667)) (node (lf 34638307680295) (lf 125358016593996) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769429) (lf 8412724213885960978504) (lf 66526963769429) (lf 66526963769429)) (node (lf 69826975096895) (lf 138001460822078) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 48929945346069) (lf 9329000512) (lf 48929945346069) (lf 48929945346069)) (node (lf 175926223028272) (lf 8412616112101741101100) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070927) (lf 9371981937213971415130) (lf 14967070927) (lf 14967070927)) (node (lf 3293467) (lf 999900281473581064) (lf 3293467) (lf 3293467))) (node (node (lf 10625756950164884619280) (lf 94562295316504) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 48933166964745) (lf 900819988146356278) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805726941351) (lf 1130525561656688652) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244363) (lf 828753600833699860) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 9059893259) (lf 828755801064947750) (lf 1122313)) (node (lf 103915460010125) (lf 11543593004) (lf 103915460010125) (lf 103915460010125)) (node (lf 12470404363979179180050) (lf 1144024264971190336) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2007269) (lf 138001058676774) (lf 2007269) (lf 2007269))) (node (node (lf 3288473609) (lf 94562295316491) (lf 999906875724578884) (lf 3288473609)) (node (lf 105015642841239) (lf 136354072559706) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904298930389) (lf 8265096220299510841420) (lf 136904298930389) (lf 136904298930389)) (node (lf 2105593) (lf 16442523718) (lf 2105593) (lf 2105593))) (node (node (lf 85232590957989897410068490) (lf 954875280517398604) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235375299) (lf 9150539918246993887276) (lf 15235375299) (lf 15235375299)) (node (lf 53332555800609) (lf 9372063007504822370404) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195179) (lf 999873891047030792) (lf 3195179) (lf 3195179))) (node (node (lf 15235063971) (lf 1026920777309929496) (lf 15235063971) (lf 15235063971)) (node (lf 13490487432) (lf 8486511180285328752694) (lf 13490487432) (lf 13490487432)) (node (lf 61030211084331) (lf 1130500273559961622) (lf 61030211084331) (lf 61030211084331)) (node (lf 3490133) (lf 972858890352525332) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138821) (lf 3424613) (lf 999881587628425238) (lf 1138821)) (node (lf 1368103) (lf 139646432968728) (lf 1368103) (lf 1368103)) (node (lf 981896882577490058) (lf 954873077803057210) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 69826438291503) (lf 1130507970409906202) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1663115) (lf 119855827861528) (lf 93465468256298) (lf 1663115)) (node (lf 16040468655) (lf 15033172026) (lf 16040468655) (lf 16040468655)) (node (lf 12544200349672429731860) (lf 123152416636992) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 66528440295513) (lf 138000521019440) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14161191059) (lf 1144014369970962486) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957909018) (lf 8412535047308448284716) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 120410684874907) (lf 1144026463994724428) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293449) (lf 666607517010395144) (lf 3293449) (lf 3293449))) (node (node (lf 1302559) (lf 1144034161180262490) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 1144008871808679980) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789603) (lf 1130514566271811592) (lf 15369789603) (lf 15369789603)) (node (lf 3424567) (lf 7453178237092054122508) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3359091) (lf 84667764621338) (lf 872488965)) (node (lf 58827831894059) (lf 1035944469373550616) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713499443340) (lf 1026937269984591930) (lf 112713499443340) (lf 112713499443340)) (node (lf 2097328) (lf 1103489671583268896) (lf 2097328) (lf 2097328))) (node (node (lf 385041) (lf 524295) (lf 999903583229689918) (lf 385041)) (node (lf 450611) (lf 112163608428616) (lf 450611) (lf 450611)) (node (lf 14967054487) (lf 8043735289215570313288) (lf 14967054487) (lf 14967054487)) (node (lf 2089211) (lf 134705074077790) (lf 2089211) (lf 2089211))) (node (node (lf 84022336846697872777953286) (lf 139647037456442) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 96114251527134608856825886) (lf 954857684640202796) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825364451407) (lf 9371981933915436531796) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277077) (lf 828753600028393480) (lf 3277077) (lf 3277077))) (node (node (lf 12819095707) (lf 13422362648) (lf 12819095707) (lf 12819095707)) (node (lf 12027736542807803314182) (lf 981884780365217846) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1099004218327990436) (lf 1130493675819008012) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3547567) (lf 101164465651724) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3391869) (lf 87967910199328) (lf 13221601413)) (node (lf 26941055082509) (lf 1144040757645852696) (lf 26941055082509) (lf 26941055082509)) (node (lf 130856783569098) (lf 1144039658134208570) (lf 130856783569098) (lf 130856783569098)) (node (lf 2056439) (lf 137999715713060) (lf 2056439) (lf 2056439))) (node (node (lf 1433735) (lf 15436144742) (lf 122058139484240) (lf 1433735)) (node (lf 65424633159703) (lf 139651667968076) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426865689) (lf 9371954905720602493000) (lf 66526426865689) (lf 66526426865689)) (node (lf 14093884496544902398014) (lf 134703328395332) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 18143619751945) (lf 918844284206678088) (lf 18143619751945) (lf 18143619751945)) (node (lf 175926222913568) (lf 7822338316140471222316) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202699612319) (lf 8486529217773582450784) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244321) (lf 882780298453483528) (lf 3244321) (lf 3244321))) (node (node (lf 15100813457) (lf 1026915279751708696) (lf 15100813457) (lf 15100813457)) (node (lf 44535120437257) (lf 8265060179407863906358) (lf 44535120437257) (lf 44535120437257)) (node (lf 135255434215590) (lf 1130491477332590612) (lf 135255434215590) (lf 135255434215590)) (node (lf 3457357) (lf 972878684514615316) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9740205138888510980100) (lf 1105944) (lf 101166210400294) (lf 9740205138888510980100)) (node (lf 846771849111306380) (lf 12214337590) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14295916691) (lf 112157300195392) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 1130514568285077542) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 918828891312324652) (lf 118753162035270) (lf 5436219409)) (node (lf 135801968320663) (lf 15033253984) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 9371900864724097204300) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 1130525565817438282) (lf 3187075) (lf 3187075))) (node (node (lf 981871590588432522) (lf 112159515033676) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 46734412161093) (lf 8486484153190006341676) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517664) (lf 1130480481410842632) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3375405) (lf 6051198665889813790732) (lf 3375405) (lf 3375405))) (node (node (lf 12013887651) (lf 4295442456) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 9150611981338590085174) (lf 1663051) (lf 1663051)) (node (lf 58830516477995) (lf 1130511268676403222) (lf 58830516477995) (lf 58830516477995)) (node (lf 3440987) (lf 720658410730946582) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 155653) (lf 3211615) (lf 909828289865531414) (lf 155653)) (node (lf 6778298403) (lf 123151745237016) (lf 6778298403) (lf 6778298403)) (node (lf 99739700883462732043010058) (lf 9372062982216054931510) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 109412288176132714901618730) (lf 137998776467478) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 900799099506311300) (lf 100064618266648) (lf 101166210678822) (lf 900799099506311300)) (node (lf 4228259887) (lf 123157516910646) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 1026937269984591936) (lf 14698569875) (lf 14698569875)) (node (lf 17114800375) (lf 134702523826218) (lf 17114800375) (lf 17114800375))) (node (node (lf 11879456905) (lf 94565113888779) (lf 122052770775110) (lf 11879456905)) (node (lf 9076653869361651826838) (lf 136354743648356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398212635) (lf 9371927886321861476428) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293443) (lf 16845176912) (lf 3293443) (lf 3293443))) (node (node (lf 12684845205) (lf 1035944471588290644) (lf 12684845205) (lf 12684845205)) (node (lf 97926090784102505085681668) (lf 1008900881645305900) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140752589668568) (lf 1130493675550572552) (lf 140752589668568) (lf 140752589668568)) (node (lf 3244337) (lf 7010429357724455305228) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1204359) (lf 3309929) (lf 828753601236353050) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 1035937872303685656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921869) (lf 109958276907066) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911023) (lf 1130525562596212762) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887797121270329483274) (lf 125351036649483) (lf 972878686393663536) (lf 9887797121270329483274)) (node (lf 16040452263) (lf 17046683706) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530389) (lf 1144039658134208576) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905775325369) (lf 138001461477438) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161240211) (lf 116553870163979) (lf 14161240211) (lf 14161240211)) (node (lf 35738356244535) (lf 918828887084318764) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956382669815962) (lf 981901274113589332) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260685) (lf 675614715594063880) (lf 3260685) (lf 3260685))) (node (node (lf 2080595991) (lf 1144039658134208523) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311429) (lf 954863182198292534) (lf 125907840311429) (lf 125907840311429)) (node (lf 59930162520133) (lf 134699302060040) (lf 59930162520133) (lf 59930162520133)) (node (lf 3473723) (lf 828753600296828940) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 792721502327144480) (lf 2483134469)) (node (lf 783720904639398026) (lf 1026940568519524376) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 1026940568519524410) (lf 6376005711) (lf 6376005711)) (node (lf 1007715) (lf 1130525562998865952) (lf 1007715) (lf 1007715))) (node (node (lf 647215) (lf 14227767303) (lf 107764488208452) (lf 647215)) (node (lf 12282388627) (lf 126457259802696) (lf 12282388627) (lf 12282388627)) (node (lf 122060287918230) (lf 9150539933640156676168) (lf 122060287918230) (lf 122060287918230)) (node (lf 2105595) (lf 138004682702958) (lf 2105595) (lf 2105595))) (node (node (lf 100615985488019) (lf 119856096297024) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015575691422) (lf 94565114052652) (lf 105015575691422) (lf 105015575691422)) (node (lf 140202833862875) (lf 8486511200076538052698) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293463) (lf 765686708141637640) (lf 3293463) (lf 3293463))) (node (node (lf 8191210140627843104918) (lf 15301640216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 48933166964805) (lf 1116992771199598646) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029942616103) (lf 1103489670241091596) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211591) (lf 5682272796012252938260) (lf 3211591) (lf 3211591)))) (node (node (node (lf 73735) (lf 3539325) (lf 765702103586127908) (lf 73735)) (node (lf 103915728511147) (lf 109962706092076) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396576851988690042896) (lf 139646433312826) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056403) (lf 1103503965503078436) (lf 2056403) (lf 2056403))) (node (node (lf 7600842271574581133446) (lf 1138794) (lf 1071975470918910040) (lf 7600842271574581133446)) (node (lf 101717107957927) (lf 14227947604) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272277) (lf 1035937872572366920) (lf 15101272277) (lf 15101272277)) (node (lf 9445881521099734106334) (lf 134703328591940) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10330573015638421438472) (lf 1008916276754251848) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 5033746499) (lf 918828889097732140) (lf 5033746499) (lf 5033746499)) (node (lf 53332690051161) (lf 9371981940512506298464) (lf 53332690051161) (lf 53332690051161)) (node (lf 3309861) (lf 972852292208869384) (lf 3309861) (lf 3309861))) (node (node (lf 3422855203) (lf 100059450884120) (lf 3422855203) (lf 3422855203)) (node (lf 48933703852041) (lf 954863183674900534) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500755017) (lf 137998641971220) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260753) (lf 882786895523250196) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 286731) (lf 3342687) (lf 855766399552307222) (lf 286731)) (node (lf 125905692565667) (lf 109955995140120) (lf 125905692565667) (lf 125905692565667)) (node (lf 113813212455107) (lf 123151745286202) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315693645) (lf 1130493676758532122) (lf 7315693645) (lf 7315693645))) (node (node (lf 106507) (lf 4295163911) (lf 91266445082662) (lf 106507)) (node (lf 7449468971) (lf 136351656640566) (lf 7449468971) (lf 7449468971)) (node (lf 51132995624981) (lf 1026940568519524416) (lf 51132995624981) (lf 51132995624981)) (node (lf 17114783975) (lf 138000118366250) (lf 17114783975) (lf 17114783975))) (node (node (lf 1543675923) (lf 100064618299446) (lf 118754235842640) (lf 1543675923)) (node (lf 16644513974) (lf 139653412798566) (lf 16644513974) (lf 16644513974)) (node (lf 50033349713947) (lf 9371954907919625748556) (lf 50033349713947) (lf 50033349713947)) (node (lf 3514795) (lf 1130534363252768862) (lf 3514795) (lf 3514795))) (node (node (lf 12684894349) (lf 1144030862041055243) (lf 12684894349) (lf 12684894349)) (node (lf 125907571876035) (lf 1026915280154820652) (lf 125907571876035) (lf 125907571876035)) (node (lf 140752589619360) (lf 134702523547656) (lf 140752589619360) (lf 140752589619360)) (node (lf 3391797) (lf 666609716033650700) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335435) (lf 3441003) (lf 7231889373497756303386) (lf 1335435)) (node (lf 1035923583015338118) (lf 954875276826345496) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388872717) (lf 1008918473160097850) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452463) (lf 1130493677161185312) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11610988677) (lf 139647037456408) (lf 96764003221552) (lf 11610988677)) (node (lf 11215908654132681342992) (lf 14630469696) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1098997070630109332) (lf 139646433312832) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9445854497302812229816) (lf 134703731900490) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10182981044251920580612) (lf 125351036928011) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 69823350956087) (lf 1026915279751823404) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321749) (lf 8486511196778003169364) (lf 6510321749) (lf 6510321749)) (node (lf 3211535) (lf 6272586614173472079880) (lf 3211535) (lf 3211535))) (node (node (lf 6375596055) (lf 139646433312779) (lf 6375596055) (lf 6375596055)) (node (lf 8412634141899923931268) (lf 1035927976698921014) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13134568226422340206628) (lf 666609718919331852) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3309887) (lf 765688909446594572) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 999900283084193824) (lf 4630814725)) (node (lf 95668988559498) (lf 1035951066443415576) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731147) (lf 1144034160575987770) (lf 7449731147) (lf 7449731147)) (node (lf 811059) (lf 1130500274499485732) (lf 811059) (lf 811059))) (node (node (lf 1302673) (lf 15033491552) (lf 122058139484230) (lf 1302673)) (node (lf 169328146415636) (lf 116561923440716) (lf 169328146415636) (lf 169328146415636)) (node (lf 135254830104726) (lf 8486484168583169130568) (lf 135254830104726) (lf 135254830104726)) (node (lf 2007229) (lf 138001460625470) (lf 2007229) (lf 2007229))) (node (node (lf 819742003734659206) (lf 125353654517824) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1144019320927797406) (lf 7822320301741961707564) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101321375) (lf 8486529214475047567450) (lf 15101321375) (lf 15101321375)) (node (lf 3195163) (lf 101164197134344) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293657) (lf 17046683672) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729796874311) (lf 8265042165009354391606) (lf 57729796874311) (lf 57729796874311)) (node (lf 108203214782563847118798918) (lf 134699570298892) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342663) (lf 720657308937617428) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122439) (lf 3441023) (lf 101166076461092) (lf 1122439)) (node (lf 103915728511141) (lf 123156845821996) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728595) (lf 1008916274136809536) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 1130500274633703462) (lf 1728691) (lf 1728691))) (node (node (lf 3288473613) (lf 17046683659) (lf 972881980096708670) (lf 3288473613)) (node (lf 101717107859607) (lf 125358956118106) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950553) (lf 1144024264971468872) (lf 16711950553) (lf 16711950553)) (node (lf 17249067257) (lf 16844980294) (lf 17249067257) (lf 17249067257))) (node (node (lf 10404224882845061103626) (lf 1117002667811340360) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 14161584323) (lf 8265096202707324796972) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018337) (lf 9371981942711529554020) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260711) (lf 972852292208951304) (lf 3260711) (lf 3260711))) (node (node (lf 11208532131) (lf 954863182198259736) (lf 11208532131) (lf 11208532131)) (node (lf 119310502109321) (lf 8486484158687564480566) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621361843598311496) (lf 1130491477466808342) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3391829) (lf 909808493958610964) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548899) (lf 3514795) (lf 999881586957139990) (lf 548899)) (node (lf 125355399856260) (lf 123151745286168) (lf 125355399856260) (lf 125355399856260)) (node (lf 8043708269824413548682) (lf 136347495432250) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438324327) (lf 1130500273828397082) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1155211) (lf 109960491499544) (lf 855785095679164458) (lf 1155211)) (node (lf 11879702699) (lf 13690830906) (lf 11879702699) (lf 11879702699)) (node (lf 48933972254741) (lf 1144034160575987776) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 138000118644778) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 954863185621057590) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 819749694074175532) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066955) (lf 1035940071595622476) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 630578721601978376) (lf 3211529) (lf 3211529))) (node (node (lf 103364831690892) (lf 1035947770391609434) (lf 103364831690892) (lf 103364831690892)) (node (lf 117111747322053) (lf 9150620983040286703660) (lf 117111747322053) (lf 117111747322053)) (node (lf 7181492323) (lf 1130511267736879112) (lf 7181492323) (lf 7181492323)) (node (lf 3522869) (lf 8781316788803793485836) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597603) (lf 3309935) (lf 855785094605422618) (lf 1597603)) (node (lf 1400875) (lf 1117004865827602456) (lf 1400875) (lf 1400875)) (node (lf 13758972100) (lf 1117004865827602490) (lf 13758972100) (lf 13758972100)) (node (lf 17181819056) (lf 134702523744288) (lf 17181819056) (lf 17181819056))) (node (node (lf 7527046280383705464964) (lf 12214255627) (lf 909831590682116158) (lf 7527046280383705464964)) (node (lf 11879686289) (lf 868416) (lf 11879686289) (lf 11879686289)) (node (lf 14967054547) (lf 918844282260521032) (lf 14967054547) (lf 14967054547)) (node (lf 1007723) (lf 134704671424600) (lf 1007723) (lf 1007723))) (node (node (lf 1237015) (lf 9329000506) (lf 1237015) (lf 1237015)) (node (lf 69823216705583) (lf 1144008871808286764) (lf 69823216705583) (lf 69823216705583)) (node (lf 1826911) (lf 1026937270387376212) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 720650712538939400) (lf 3326223) (lf 3326223))) (node (node (lf 12819112095) (lf 12214255640) (lf 12819112095) (lf 12819112095)) (node (lf 56629748359235) (lf 900819985864589366) (lf 56629748359235) (lf 56629748359235)) (node (lf 125909316706469) (lf 1103469879031496716) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440961) (lf 882806691430170636) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 87966299504672) (lf 13221568645)) (node (lf 59926672416811) (lf 125351439925272) (lf 59926672416811) (lf 59926672416811)) (node (lf 14966972619) (lf 1117015860944044090) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 1103486373316771876) (lf 2007267) (lf 2007267))) (node (node (lf 1433739) (lf 15301640203) (lf 972888582535184458) (lf 1433739)) (node (lf 30239992635415) (lf 126457528238156) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287332377) (lf 8486511190180933402696) (lf 53332287332377) (lf 53332287332377)) (node (lf 69826438225983) (lf 1130534361105285182) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143619768329) (lf 136348502523968) (lf 18143619768329) (lf 18143619768329)) (node (lf 175926223028256) (lf 900814490588217388) (lf 175926223028256) (lf 175926223028256)) (node (lf 17114587355) (lf 1117012562409242714) (lf 17114587355) (lf 17114587355)) (node (lf 3326235) (lf 101164197412872) (lf 3326235) (lf 3326235))) (node (node (lf 10625756967207516225552) (lf 900814488306286616) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 57729259986953) (lf 9150485880549023481910) (lf 57729259986953) (lf 57729259986953)) (node (lf 135255904018658) (lf 1103512759985618956) (lf 135255904018658) (lf 135255904018658)) (node (lf 3293515) (lf 7010510426915794632724) (lf 3293515) (lf 3293515)))) (node (node (node (lf 40133852274697) (lf 100064618266635) (lf 828759099599880230) (lf 40133852274697)) (node (lf 846773498580123812) (lf 136350985551916) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1745107) (lf 981896874993221696) (lf 1745107) (lf 1745107)) (node (lf 2007253) (lf 1130507971215212582) (lf 2007253) (lf 2007253))) (node (node (lf 5435957257) (lf 94567328645164) (lf 107759119417412) (lf 5435957257)) (node (lf 100617327796375) (lf 139652607492186) (lf 100617327796375) (lf 100617327796375)) (node (lf 136903762026697) (lf 8412670172889455689804) (lf 136903762026697) (lf 136903762026697)) (node (lf 17249018081) (lf 16845176902) (lf 17249018081) (lf 17249018081))) (node (node (lf 10671579283) (lf 981896878281670732) (lf 10671579283) (lf 10671579283)) (node (lf 1017928978064244931) (lf 9371900847131911159852) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 53332555735073) (lf 1117019159479009382) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244331) (lf 5534689831825006821388) (lf 3244331) (lf 3244331))) (node (node (lf 11476983971) (lf 1035927976698888216) (lf 11476983971) (lf 11476983971)) (node (lf 118760746287240) (lf 1008906379203444790) (lf 118760746287240) (lf 118760746287240)) (node (lf 59930564976683) (lf 134702523662358) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539285) (lf 6272586621870053474326) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 6272613645666841002010) (lf 1204357)) (node (lf 10846928735012479320070) (lf 954873077803057176) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 981897982089117834) (lf 981894675969933370) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13503516619794991923246) (lf 1130511268944838682) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1155085) (lf 119856096296984) (lf 909820590197129258) (lf 1155085)) (node (lf 11745452199) (lf 15301640250) (lf 11745452199) (lf 11745452199)) (node (lf 12544182333624451366932) (lf 1117015860944044096) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1693419988264484952) (lf 1130514568956166192) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10403111059) (lf 4295442443) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957843482) (lf 819749697295401004) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1126021967331868874) (lf 9372062994310682837068) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326217) (lf 7969660047360073564168) (lf 3326217) (lf 3326217))) (node (node (lf 2214846491) (lf 1144034161448697946) (lf 2214846491) (lf 2214846491)) (node (lf 117111478853765) (lf 9372062976718496792620) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007363) (lf 134699301863432) (lf 15504007363) (lf 15504007363)) (node (lf 3522871) (lf 6272613637970259607564) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409359877) (lf 3391859) (lf 828752502127362080) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 116555346771992) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758922892) (lf 116555346772026) (lf 13758922892) (lf 13758922892)) (node (lf 1007735) (lf 137999447277600) (lf 1007735) (lf 1007735))) (node (node (lf 253963) (lf 1105984) (lf 104465953521726) (lf 253963)) (node (lf 483379) (lf 116561655005256) (lf 483379) (lf 483379)) (node (lf 16577667223) (lf 8265096218100487585864) (lf 16577667223) (lf 16577667223)) (node (lf 2056411) (lf 138003608961118) (lf 2056411) (lf 2056411))) (node (node (lf 10256524826167014998022) (lf 109960223064128) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 96114251527134608588390430) (lf 981879282807078956) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12913153249393756454942) (lf 1117009263874359380) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162391) (lf 747672309632122888) (lf 3162391) (lf 3162391))) (node (node (lf 14966579355) (lf 13690830872) (lf 14966579355) (lf 14966579355)) (node (lf 12027736546106405347334) (lf 1008906378532094006) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 134155788124324) (lf 1130494775330652172) (lf 134155788124324) (lf 134155788124324)) (node (lf 3178821) (lf 972878683977744396) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 972865487422292000) (lf 11074183301)) (node (lf 11068532859376786292772) (lf 139646433312792) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53331750412361) (lf 126450951569466) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023651) (lf 1103492970386636836) (lf 2023651) (lf 2023651))) (node (node (lf 1695879) (lf 15435874315) (lf 12348883024) (lf 1695879)) (node (lf 11437512784544503578662) (lf 119860995244116) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769417) (lf 8486529204579442917448) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544365527102) (lf 138001863278660) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 48930482233365) (lf 918844284475113544) (lf 48930482233365) (lf 48930482233365)) (node (lf 1597507) (lf 8043699245025388494892) (lf 1597507) (lf 1597507)) (node (lf 17114587343) (lf 1026943867457142880) (lf 17114587343) (lf 17114587343)) (node (lf 3277089) (lf 882780299124572168) (lf 3277089) (lf 3277089))) (node (node (lf 123156108132496) (lf 1035922479140667416) (lf 123156108132496) (lf 123156108132496)) (node (lf 57730333745221) (lf 8486421108292781178934) (lf 57730333745221) (lf 57730333745221)) (node (lf 135255904018598) (lf 1103472078591655956) (lf 135255904018598) (lf 135255904018598)) (node (lf 3490125) (lf 999900282278887444) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9740205143287027277830) (lf 196619) (lf 909828290939273254) (lf 9740205143287027277830)) (node (lf 846773498580074636) (lf 109963377180726) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1794259) (lf 1117004865827602496) (lf 1794259) (lf 1794259)) (node (lf 8121147447) (lf 137999850012710) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731940489) (lf 954857684640038923) (lf 122052099571782) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 136354475212896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52233044189259) (lf 8265123241897275113548) (lf 52233044189259) (lf 52233044189259)) (node (lf 3195139) (lf 138002266128458) (lf 3195139) (lf 3195139))) (node (node (lf 10805797013) (lf 1117004867103031372) (lf 10805797013) (lf 10805797013)) (node (lf 55530505183301) (lf 981879283881033772) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738332016672) (lf 1130484879457419272) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3440941) (lf 6124985642184786214924) (lf 3440941) (lf 3440941))) (node (node (lf 15235113123) (lf 109955995090968) (lf 15235113123) (lf 15235113123)) (node (lf 58829174317131) (lf 9371972910223507357750) (lf 58829174317131) (lf 58829174317131)) (node (lf 109412288176133265261609034) (lf 137998776188950) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3490139) (lf 828753600967917590) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 286725) (lf 3244383) (lf 101165136740374) (lf 286725)) (node (lf 6778363941) (lf 125351036928024) (lf 6778363941) (lf 6778363941)) (node (lf 99740291179273090748661770) (lf 109955995140154) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742821) (lf 1130534358420930582) (lf 7315742821) (lf 7315742821))) (node (node (lf 109960357789828) (lf 9060171800) (lf 1071957877524906022) (lf 109960357789828)) (node (lf 7449485359) (lf 125356540198966) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 1117009263874179136) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 138001058709546) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879587985) (lf 94567328989228) (lf 130849266532422) (lf 11879587985)) (node (lf 9076653868811560468630) (lf 139653278580836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909905995) (lf 8412724216084984234060) (lf 52232909905995) (lf 52232909905995)) (node (lf 3318163) (lf 138004682096720) (lf 3318163) (lf 3318163))) (node (node (lf 12684845197) (lf 116555346771979) (lf 12684845197) (lf 12684845197)) (node (lf 97926681079912863791333380) (lf 9150593961442522431532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709958062240) (lf 1130494775062216712) (lf 123709958062240) (lf 123709958062240)) (node (lf 3309873) (lf 7231790286609372577804) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335431) (lf 3342697) (lf 7453232287984164061210) (lf 1335431)) (node (lf 127005875298467) (lf 109958276907032) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336231399437) (lf 1117002666804314170) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718415) (lf 137999044902938) (lf 17114718415) (lf 17114718415))) (node (node (lf 9887797121270128132100) (lf 125353654517784) (lf 101166881767472) (lf 9887797121270128132100)) (node (lf 16040583343) (lf 13422362688) (lf 16040583343) (lf 16040583343)) (node (lf 117112149942421) (lf 1117019159478976576) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303956054201) (lf 134703329247300) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7748434236364146507923) (lf 119856096297018) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356244527) (lf 954857684640153644) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321755) (lf 9150566961834990714964) (lf 6510321755) (lf 6510321755)) (node (lf 3293453) (lf 675614716265152520) (lf 3293453) (lf 3293453))) (node (node (lf 4228112411) (lf 1144039659006836836) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 981884780365168694) (lf 125908377182341) (lf 125908377182341)) (node (lf 59930430971941) (lf 137997836943368) (lf 59930430971941) (lf 59930430971941)) (node (lf 3522875) (lf 828755799320117260) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 855785095008075808) (lf 4630618117)) (node (lf 783720904639398026) (lf 1035947767908483096) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 1035947767908483130) (lf 7449747535) (lf 7449747535)) (node (lf 1007699) (lf 137999447556128) (lf 1007699) (lf 1007699))) (node (node (lf 81605370723245044590002182) (lf 14228185172) (lf 107764488405060) (lf 81605370723245044590002182)) (node (lf 100067571941522) (lf 13422641224) (lf 100067571941522) (lf 100067571941522)) (node (lf 1108007568621060246) (lf 9371900862525073948744) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2056381) (lf 1130511271360757822) (lf 2056381) (lf 2056381))) (node (node (lf 10671546515) (lf 123151745286151) (lf 10671546515) (lf 10671546515)) (node (lf 139650796011694) (lf 1116987273641459756) (lf 139650796011694) (lf 139650796011694)) (node (lf 123710025195679) (lf 1008926170412744794) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326231) (lf 765686710423339016) (lf 3326231) (lf 3326231))) (node (node (lf 1318945) (lf 15435874328) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 1144014369366474806) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273252903) (lf 137998105100300) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227975) (lf 828744804740546580) (lf 3227975) (lf 3227975)))) (node (node (node (lf 188423) (lf 3359103) (lf 7969786163542802956324) (lf 188423)) (node (lf 97318390292621) (lf 112161729380396) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502292496) (lf 1144050653250650170) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056371) (lf 1130525563267301412) (lf 2056371) (lf 2056371))) (node (node (lf 1187857) (lf 16644104312) (lf 122058139566174) (lf 1187857)) (node (lf 101717107957911) (lf 136353669906516) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564368585) (lf 9150620998433449492552) (lf 14564368585) (lf 14564368585)) (node (lf 9445881521099734106302) (lf 1130534361507938372) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1269787) (lf 1008916277022687304) (lf 1269787) (lf 1269787)) (node (lf 5570617411) (lf 9150503889449974857772) (lf 5570617411) (lf 5570617411)) (node (lf 53332690051153) (lf 1117015860944126048) (lf 53332690051153) (lf 53332690051153)) (node (lf 3162407) (lf 999873890375745544) (lf 3162407) (lf 3162407))) (node (node (lf 2886000675) (lf 100059853537304) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874249) (lf 9150539923744552026166) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738633) (lf 1130514567077117972) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342673) (lf 81369229738004) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548875) (lf 3408225) (lf 882787995034877974) (lf 548875)) (node (lf 125905692565637) (lf 112155286831128) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416455883) (lf 125351036977210) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315693613) (lf 1130494776270176282) (lf 7315693613) (lf 7315693613))) (node (node (lf 221195) (lf 9060220952) (lf 972868785957175334) (lf 221195)) (node (lf 4228243495) (lf 139650191573046) (lf 4228243495) (lf 4228243495)) (node (lf 46734814781461) (lf 1035947767908483136) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089207) (lf 1130514568553513002) (lf 2089207) (lf 2089207))) (node (node (lf 1812111379) (lf 100059853537291) (lf 130849266532432) (lf 1812111379)) (node (lf 16644513974) (lf 16643981418) (lf 16644513974) (lf 16644513974)) (node (lf 104576584825608357357961290) (lf 1026932872340865100) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3547567) (lf 138004682096744) (lf 3547567) (lf 3547567))) (node (node (lf 12684796045) (lf 1008926172627337306) (lf 12684796045) (lf 12684796045)) (node (lf 117111747289283) (lf 9150611975841031946284) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859683) (lf 138001058430984) (lf 1859683) (lf 1859683)) (node (lf 3424565) (lf 7969660049559096819724) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3457387) (lf 765696603746287642) (lf 1597579)) (node (lf 1035927981061849222) (lf 1008918473160097816) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114947140) (lf 1026932871938015290) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1144045712428351662) (lf 1130494776672829472) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 13758472325) (lf 139646432641035) (lf 972874283515314224) (lf 13758472325)) (node (lf 1369121227842879504) (lf 15033172032) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9002984002601856041108) (lf 1144050653250650176) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1121531563521802424) (lf 138002266783818) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14295408787) (lf 125353654517818) (lf 14295408787) (lf 14295408787)) (node (lf 69823350956063) (lf 1035922479140782124) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321741) (lf 1008922871877861460) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 693629116385280008) (lf 3244303) (lf 3244303))) (node (node (lf 6375858207) (lf 1144050653854679160) (lf 6375858207) (lf 6375858207)) (node (lf 8412670170696942895236) (lf 100062672142390) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13134550210374361710628) (lf 1130484879725854732) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3350935) (lf 7969786150348663422988) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3473785) (lf 101165808025632) (lf 9463472261)) (node (lf 1417261) (lf 123152416636952) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1026943867054456890) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 134702523777060) (lf 679987) (lf 679987))) (node (node (lf 1433745) (lf 15033171979) (lf 12348883014) (lf 1433745)) (node (lf 20669825044) (lf 119860458373196) (lf 20669825044) (lf 20669825044)) (node (lf 1777753) (lf 981894677043822664) (lf 1777753) (lf 1777753)) (node (lf 140754267570364) (lf 1130522266477199422) (lf 140754267570364) (lf 140754267570364))) (node (node (lf 18143619768341) (lf 126452897726528) (lf 18143619768341) (lf 18143619768341)) (node (lf 1144019320927797406) (lf 8043681230626878980140) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202833862863) (lf 1026940568922259546) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244315) (lf 101164197216264) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293649) (lf 819749693805658136) (lf 53330676293649) (lf 53330676293649)) (node (lf 44535120453641) (lf 8412616117599299239990) (lf 44535120453641) (lf 44535120453641)) (node (lf 108203214782563847118798886) (lf 137998105182220) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457353) (lf 8191075026037589147668) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1237127) (lf 3506559) (lf 999889283538616356) (lf 1237127)) (node (lf 97318390243469) (lf 125355869110316) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 1026930672914726976) (lf 6107603027) (lf 6107603027)) (node (lf 9224480056518695862450) (lf 134702523793446) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5435957261) (lf 94561892663303) (lf 107757508804676) (lf 5435957261)) (node (lf 135802102669479) (lf 126458467762266) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885001) (lf 9372062992111659581512) (lf 16711885001) (lf 16711885001)) (node (lf 2105599) (lf 138003205521478) (lf 2105599) (lf 2105599))) (node (node (lf 10404368998033136959498) (lf 1144024265575612488) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15235326147) (lf 8412670155297269645356) (lf 15235326147) (lf 15235326147)) (node (lf 53332689952801) (lf 1117018059967381604) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309863) (lf 74773770665992) (lf 3309863) (lf 3309863))) (node (node (lf 11476967587) (lf 981884780365135896) (lf 11476967587) (lf 11476967587)) (node (lf 14497161412) (lf 9371927874227233570870) (lf 14497161412) (lf 14497161412)) (node (lf 1621361843598295112) (lf 1130494776001740822) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3424597) (lf 7969903248337021779988) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 82470351978518) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 125351036977176) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 927853687049044106) (lf 139646432968762) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826438324303) (lf 134702523695130) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1269899) (lf 112159246352408) (lf 972878685991010346) (lf 1269899)) (node (lf 11879702695) (lf 14227767354) (lf 11879702695) (lf 11879702695)) (node (lf 51132995510293) (lf 1026943867054456896) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023607) (lf 1130534359763107882) (lf 2023607) (lf 2023607))) (node (node (lf 10403094675) (lf 981884783653765174) (lf 10403094675) (lf 10403094675)) (node (lf 32439015923739) (lf 819749694476828716) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245066907) (lf 9371981929517390020684) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 828743704423596040) (lf 3227913) (lf 3227913))) (node (node (lf 103364428988556) (lf 119856096428122) (lf 103364428988556) (lf 103364428988556)) (node (lf 125907840344261) (lf 9371981911925203976236) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504023779) (lf 134699301781512) (lf 15504023779) (lf 15504023779)) (node (lf 3359031) (lf 6272568601973985820684) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 101165405372442) (lf 7158066364012550996100)) (node (lf 58826892337187) (lf 1008922871206674456) (lf 58826892337187) (lf 58826892337187)) (node (lf 112713499443340) (lf 981901273039798330) (lf 112713499443340) (lf 112713499443340)) (node (lf 1949872) (lf 138001058627616) (lf 1949872) (lf 1949872))) (node (node (lf 139275) (lf 475147) (lf 104465953325118) (lf 139275)) (node (lf 97318457409680) (lf 16643981376) (lf 97318457409680) (lf 97318457409680)) (node (lf 14564352151) (lf 9150503904843137646664) (lf 14564352151) (lf 14564352151)) (node (lf 1007707) (lf 118759604838488) (lf 1007707) (lf 1007707))) (node (node (lf 30238247673875) (lf 136348502523962) (lf 30238247673875) (lf 30238247673875)) (node (lf 69823216672815) (lf 900814488306450476) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701915) (lf 9150611997831264501844) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195157) (lf 8191075019440519381000) (lf 3195157) (lf 3195157))) (node (node (lf 14966595743) (lf 475160) (lf 14966595743) (lf 14966595743)) (node (lf 12027628456416746422278) (lf 918834384642506806) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 134155788370116) (lf 1130491476795719692) (lf 134155788370116) (lf 134155788370116)) (node (lf 3506497) (lf 101164465569804) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 972865486348402720) (lf 10000375941)) (node (lf 24741897609229) (lf 1117018059967332376) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 1144037459110920250) (lf 16040714443) (lf 16040714443)) (node (lf 2007251) (lf 1103489671851704356) (lf 2007251) (lf 2007251))) (node (node (lf 1695883) (lf 15301959780) (lf 111063023288394) (lf 1695883)) (node (lf 34638307581975) (lf 13691076684) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865737) (lf 1008916274808094792) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884496544902529118) (lf 134703328313412) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 48930482233367) (lf 136348770959424) (lf 48930482233367) (lf 48930482233367)) (node (lf 1441187619047604256) (lf 9150485875051465343020) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14967070879) (lf 1144034160576118874) (lf 14967070879) (lf 14967070879)) (node (lf 3178785) (lf 1071957875511640072) (lf 3178785) (lf 3178785))) (node (node (lf 87046201075363972919787536) (lf 954857684640038936) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 48933703852101) (lf 9371846809433940754486) (lf 48933703852101) (lf 48933703852101)) (node (lf 1108016365720846502) (lf 1130485979774369812) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342667) (lf 855785094202769428) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9739988966106397196292) (lf 9328607239) (lf 855785095410728998) (lf 9739988966106397196292)) (node (lf 792728653582860428) (lf 139649520484396) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698586323) (lf 1008918473160097856) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 1130511269750145062) (lf 2023543) (lf 2023543))) (node (node (lf 3288604689) (lf 900814492534374444) (lf 107759119499332) (lf 3288604689)) (node (lf 105015642742935) (lf 125359358771296) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930377) (lf 954875278302806092) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105569) (lf 138004682096710) (lf 2105569) (lf 2105569))) (node (node (lf 14698143899) (lf 1008918476045942860) (lf 14698143899) (lf 14698143899)) (node (lf 1613893) (lf 8265123224305089069100) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 1144040757645885542) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309867) (lf 5682263784414951669772) (lf 3309867) (lf 3309867))) (node (node (lf 12013854883) (lf 100062672109592) (lf 12013854883) (lf 12013854883)) (node (lf 14497161352) (lf 9150593966940080570422) (lf 14497161352) (lf 14497161352)) (node (lf 61030076801067) (lf 138001058545686) (lf 61030076801067) (lf 61030076801067)) (node (lf 3359067) (lf 828750302432985110) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3506533) (lf 720660609754202138) (lf 1335429)) (node (lf 10847144907794593103878) (lf 981894675969933336) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679437) (lf 1008916274136809530) (lf 1679437) (lf 1679437)) (node (lf 13503584176538181550126) (lf 137999044624410) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 9887652990688889487364) (lf 123154362794008) (lf 93465468338218) (lf 9887652990688889487364)) (node (lf 12819226795) (lf 15435874362) (lf 12819226795) (lf 12819226795)) (node (lf 12544200348022960848916) (lf 1144037459110920256) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 206716307161192) (lf 138000521101360) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12013723795) (lf 9328656442) (lf 12013723795) (lf 12013723795)) (node (lf 11585104749883086422042) (lf 9371765739143089799212) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1126021967331868826) (lf 8265123246295321624660) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3178765) (lf 8191020976244990836744) (lf 3178765) (lf 3178765))) (node (node (lf 2214846487) (lf 1026943869671735392) (lf 2214846487) (lf 2214846487)) (node (lf 125907571875973) (lf 100059853570102) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007331) (lf 137997836746760) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 720652913172807692) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3424627) (lf 738678305187987488) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 1117009263874179096) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 1117009263874179130) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 1130514567882424352) (lf 974947) (lf 974947))) (node (node (lf 385035) (lf 524299) (lf 1071961177267748926) (lf 385035)) (node (lf 417811) (lf 119860189937736) (lf 417811) (lf 417811)) (node (lf 14967005335) (lf 8412670170690432434248) (lf 14967005335) (lf 14967005335)) (node (lf 1007709) (lf 16443179112) (lf 1007709) (lf 1007709))) (node (node (lf 10256632912558071889926) (lf 112159514787904) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 96114251522628260181950494) (lf 1008900880973955116) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12913288357932668928030) (lf 1144030862041235540) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3211543) (lf 747672310303211528) (lf 3211543) (lf 3211543))) (node (node (lf 12819095703) (lf 14227767320) (lf 12819095703) (lf 12819095703)) (node (lf 12027736546106338197510) (lf 1026920777310011446) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892455) (lf 1130496974353940492) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 101164465848332) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 3441021) (lf 1071944679627227168) (lf 13221666949)) (node (lf 11068532857727317475340) (lf 100067101294636) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750395977) (lf 1117019159478976570) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023635) (lf 1130514568150859812) (lf 2023635) (lf 2023635))) (node (node (lf 1433759) (lf 868359) (lf 130854232637520) (lf 1433759)) (node (lf 11437512784544503578646) (lf 123159530176596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287234073) (lf 1026930673317609544) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304358756543) (lf 1103500669115629636) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 48929945329673) (lf 954873081225707592) (lf 48929945329673) (lf 48929945329673)) (node (lf 4765294659) (lf 8265060173910305767468) (lf 4765294659) (lf 4765294659)) (node (lf 17114587295) (lf 9150612004428334268512) (lf 17114587295) (lf 17114587295)) (node (lf 3326241) (lf 7969876220142187741192) (lf 3326241) (lf 3326241))) (node (node (lf 1335331) (lf 94565113888792) (lf 1335331) (lf 1335331)) (node (lf 48933166948361) (lf 918834386655871030) (lf 48933166948361) (lf 48933166948361)) (node (lf 1108016365720846502) (lf 1130496974890811412) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3178833) (lf 101165002719252) (lf 3178833) (lf 3178833)))) (node (node (node (lf 110510650499205) (lf 1138712) (lf 101166210482214) (lf 110510650499205)) (node (lf 1433647) (lf 112162400469046) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 1144026463994478656) (lf 1728707) (lf 1728707)) (node (lf 8523800679) (lf 1130525563401519142) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805715085) (lf 1008900883859898412) (lf 6979977286) (lf 10805715085)) (node (lf 9076653869361651925158) (lf 139653010145376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52233044189211) (lf 8412697194487219961932) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227907) (lf 1130534361910591562) (lf 3227907) (lf 3227907))) (node (node (lf 10805797005) (lf 1144026463994478603) (lf 10805797005) (lf 10805797005)) (node (lf 55531042054213) (lf 9150566939844758159404) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944727638820388896) (lf 1130485978969063432) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3457325) (lf 6272559594774731063308) (lf 3457325) (lf 3457325))) (node (node (lf 8338730055520019054755) (lf 112155286781976) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 1035927976967716918) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176133265261609002) (lf 1130514567211335702) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539291) (lf 828759098526138390) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p40532 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48d41838a8a8a271e9c3dd88710ffe1af457886bb16221ac446f8453089a1b6c320851291bf0a1c47188df23bd4aee20e8ecaa28f09347444c0398064aec8a352c18d762cc45cd832b16894afe2f08c58a57b01a48f2821d24b6384a601c6bb18060c941998cac98071aec601832b17851ec61a987b10f3d4aee1968baea5730af416452b7812e092c124803101be46ea95ac5e12255478e0dc91e2a56700ec01e8dc30306378a958c2c106660c6a957c2bd0635219e434886723494ab670985f91c41473606691cca27b44f46c052ab88b21582954c365002d4a9e35d81bf05d60d3a952c11723f94a8e0f68210a5431b1431d529f80de06fc175814ca51b0af49465281a50237ac0ce8deca42f031c90b8772a53b03f4040529b908a1daa94cc0f301da35ea94bc75b252b211438b527d80d249f2949c2d124854a46033813ca487019c921528f81f6031a946c2c9231a0c6a945c8690f3d4a26070834ea50f03dc0798d82a50b0b24941d1a30d3d4a060cf81a51c111e0e3b98783055d49fe028916aa4fb00f403b478d8f1a0b2293dce7b0b963ba293cc8570e41477e8ef82aea4ef383c93ac5cb1c3d44c632886c3226220ea939d1bf0db549c68df91a48e231c444339190a4df215c3b95247a48e1daa92cc06924b149b60ce926b818e0284934c72b10aa1c7a933c05b0169020e037808324831b1c384c04f00a2065a383c7cd018e1c2439a46fb8ece1dbc37d87070e261f2c92052658e5e031a380c0c70e561cbc37d87010e261f1c920d24100f5498e06383b90e5e498642287c6a4bf1e1c157525d80d201ac73c525b83be093292cc1e7043d495e2e5925586ca0efa929c5cb07714946018824ca3c7025c8f1524f80ee001409d478390ae1e0a926c0510101492692480c6a48b4914063524b908a1d02924c741248f211439752458e62458c09d5243818e1cbc380874102851e1e3838786a48300241dc523f811e0244709523d90aa1cf2901c067240548ee033803f01e205548eec077018e47743895239854601c4174822a8ea320cc3a852378d8a18e291ac1f5049948ce2df83bea4631aec1748346a3e347c43b351dba3b63c1a917c1a5027548b61518302a4571bec39e813ca45321543b3522790ae1d32912c50b02dd488e363827904fa026414f922183de093290fc8550f854876221806b0352486e063872f0e021f1c1db52198e9a485e42b872ca42b06d4909c6bb24230a641a5520f8eae074a8e6c6bb23994836063920ba3ba1d5a8ebc6670cb601bc038830323ad482606682b6a40f1aec902c1b50695480e0899201818e1cbc8ffc7010e8204f28fec1bb237547ee08a814ca3f31d0c8fbc8330ed947d609d807723e71cf48f8c8550e251d663ac873790ae1cda10cc0990431456604d9158a3df1c1c3b751ed809e02028f5c86b1057217441551e98ede031c3838732a3c71af48f14219853e0922109c213003e08628f3c09723c547960f3821ca3c704740bd51e1855a477e063878123bb215439551db81f60ab43c086fb0e56031c2218ef6a3b3113c77b51d78d76036406d834ea3ab0a6431a51d380e20a8c8e8c1ed0455021e0368086a39f12a409951cd819e0d2a8e5c6790db24726891869ca38f00848e2c0350421470e33f91c18db246fe433871110b3216436151bd820602028ddc6bd2373025c0bd51258cf244928dbc6c50c650d26332865b09910d1e1a480df068d46d635d82a70c5e46ce070834aa3631bbc31086e68f3b19d41ca84aa8e1f1c3c3ce518da31a1e7a8d7c67509d21ab20fbc1f703f219ba8d6c49b0e1b1fcc350870d10a146ae33a86cea35302ac21e51a78cf6179434e51a58cf246428c3d1870f3d468e42491a190ba1e32385c84b0e161ed41a9519f858600da8cec6970d5319c437986a8a33707cc01b47b18e221ec28ccc6810db5465e0e68354a32b0d5416f87b10f2f21a43cb51938af21fb442e880ea3231acc36d478f8f1e0d5438587b4a31f219c8c6c8690f15462e165915b8d86456c3c7483f907e19423f7c84d0fdd462635d86850dcd1d2638687488fef21a43fb518790d2211a8c2c107056d460e33886a8a30321343c7517f83fa0a84123517d853a091a408c5791096213440845b78ce616da8bdc6ed0d5545e600e8033075509a614f8246848b07bc1348244a2ef01b48bac105010145ce8b98f6d079a3d928b9c3e31ede0f447b15171855e45be3b388550f0145b634486ae87c70f8c1e58f68a2c34584264516b80da040c041516980120014000844307960edc8b3c13d22cb1f248b1c8330e8545860db868f0ac1457e06b80dd006d4576361881b22b7213442f41f383e207cc337515988aa10728abc6890d514556319863b0536454e22c80e4a2a3197433484c6a29f040c8a6c06d0101452e081806d22930fb4041480390aa200a8a3c6bb18c9451603681050109450e23191418f8644fe42a87de8997132c32f84c4a27b366c2858da2a2771b0c1a9885b10ba1eca89cc67d09c21a8289bc3210d9d44d629586b707fe1824899c50f0d861fdc898c86910b144be1508248a25b07d4122512b8d3e16b4894c8491033217440c51278d6e14ac1ff8510a24b1a7c36c9123908e44864348866a23f19f4350511d88f211ec01b511b8d42446632182c8a22f1ae41608325063144560fa829d0465) (ReplayFast.packedGroup 6 0x38223a9c1d12662037c9a193470ea6386c9038e08a68f06dc0e18e388ea7037c09a81d126864d1419380e101a61af4333865b1c660c1c8fb875305060a249878e89049a4c0401a8dc3083a3b3421c8ecb084a142c5675225a44a3b2a3a9d147022601949a3821f0ede202c3e593491d96142c3a9534981c2034c35e841d1d920d7422783bea68f038406f86bb0b7e18bc76a931d8b8a3b4a3a9c08f03361d4c0b7483d90ba20f432851f7a28e044c0cd806523ee4d1c10e51f781c2037c06986bd05060a2474c8e89049a4c0401a8dc3083a3b3421c8ecb084a29fa719c113064e074406f80650d7a1aec903834705a247dc71f850b263a0a0c1448e331c624c046db8e430872109456753478ede202c3a28142a3ef066c07080df01a61af420e8035049a050c7188743051247dc8f253459da2481c7225343864e04d4333865b06460b5c1839342a59f023c14780df01a6019418a8e93049a092498081df049e374c10e80e90076027c967876ea6871aec5479341865629e2990c2d7051e4c82997c1e7062a093c11e5321836e4c76089819b00ca050c3a188330eda4c8229dce25036e382203ac113011e14d409a819b0cb61aec3328bb30a7614dc9218ba9098e13ac4f280751741302e35e86bb263a0c941968c4c97771af435d8bbb192a0ccc605432783a238bc0db8135265d0746193815501e201940e8875b108a1c5c3a0807702aa066c0328005027907460aa80f10336074299fc11302794cf6032803f00ed4ce694a8784a66f092412793348e7b044c0479336864f0c9c39e9338a4574cc470d811302aa03c40cd806500f248ac389514781be034c0ef81e7228d1cf699886bb05a20d1c16b8e1b022605540cd8065027a1cf442a8713267a3b241e78ecca67b055499dc0f100fb019403e53398d760c9c168834702aa4cc40cd80651c1e39d40478113064a4cde0b691ffa3fe1d3a99ac03b013d300e0aa80f1050647d2200ce9725e239a2193c3270d8e071c998819500ca05540cd840125d21cf442a87130e8620cc3b6815501e2066c07080df00ca1aec8fa807705060a241488007007e393411093010b7e18bc74b440182aa03c4998819b01be47d414182891c2a4c0470943278d8e071c998819502aa03c409a819b01c2034c03286bd1c1e023c08992e90e7a1d0c3a088551066211438987310e9e05b40b783271cf610642198e791cfa39dc1e7804100f10c9e047819b0cce196c2858e7f03860c1c73a8c03064e10040635333813e36f2998c1bd23c64cbe32d866509994cb607880f51c854cae1a882b0a6530f241dc53278ade11a2992c6d50c3d4c8e059827aa4b7037c06991e5043a496c6f8532181be034c8f2821d24b638c28fac065249e202c3b7821d0022001c8fa524f80ca1c6c3a2924ea48f491c111531f8bb618ba98ec6bd0d762fbc1958ba6a63701940aa8140a633031c19e8731262f20cc3d5520b818e482c0eb5315818e1cac42a878105614c4e9808db0a623113c6fe530f9d320b5c6f9530da4961d3a3bbc80b0eed39367268e832443026491048e585d62392985c29b0c5d4c269848e28a5e307bc9785309862a3a5a983c213042a4c160f78278a6071ebc3e65301812a099c1245269a4d2031a97fc1ef04214bf639680c6a5f70c5490cc0c7243205b289fc0c708d244fc39552f9853618ca97bc099258d4bd6964835aa5e7040415b52f18132098c125523983da48e2977c31502d94bb603280e9013e01e4975d2950e454ba6089813aa5cf0c5411e52e1820e4b82972c6bb25c9376e0388ddaa5cb06ec90852e1836246ec012803123c6025c333865b242a4b8418352e3812208f2970c29701ca08b496fc623236d1e3642e878ca5bb1b1c14b82b7019a04048dd811703314b6e1958352a5b321ac3d0c85d0f414b5e925875aa5ab1f9c969c7af0e514b463bb92cf90161c9a966c03b007e36cc70692cb820209bc15b52c990961ed2963c1f5053a0932962c80b0e094b0e14b822aa55f1a7c91bc6c31092217442d523583a247fc3ad5223809e06628e8c0cd01b249328d6c46f09b614a48d64ddb852e4742472c6bb068d238e33c869e8ff321743fc47ff8552184c31a45138a262a8455a86bb16220cac0e383550ffe1eca425c84d1095238639980c691bf386c8f18df88f3f4854911451395421aec588851306562ad2289c6c70a261e7c70491e3254a47f46f68ddb003a066447089c9253a05446c1479f93921e7c28988e10d8e237c471812902b623941758deb1afe47f400e8dd9a53a0662472caa10d762c443588a8b05821a0416f879910ba1e8418d48e391c606fc8f182eb029a04546ec48e39bd64a946eb48df9bee478c70c47ed90ba1fb23ffc85d0f42237a3cfcaa111be1e7c434878b1392053c36dc2bd0595144e70d8e3923c637e428988e1139205540a78d911bc6041492645139c72386c8f18df9033e1af457886bb1622238c3588e99156a03dc289824f05564adc74482531b86060c6f1810d11be1e9c3dd88710ffe184c91b45139d3203dc70d91e31bf2067c35e8af10d762c4447186c70d6229cc36d8e8904f20a040c18de3021a237c3d385130f7621c43ff48df95421ac495747ff8db21b74340853b24851b6e70d91e315421aec58888e50cce196c3588235063a1e9c3dd88710a263b5436c82a10d02)) (q (ReplayFast.packedGroup 6 0x37e22f9c72b018d0cee2b783e708d101d607080df0d764d0c03a41d1879e11a203ac075037e0744193c32705220a4c73a43279d020a3c76a41d1864e01d40df81d12662066c06f80d300ca0cec7408e291daa3c348ec808f018e1cac42a87130ec217cc74b824d0492077c0f7824f1cd200fc3a9807b0416178c78745f3a66238a4047819b00ca4764063872d10ae1d3407080d30d7a0c540b681710026142c77f841d1dee0dac77383c9243a3c1a19dc32700ea06fc0e89331067639fc7688e250be63a4c18a861708a23bc230bc5f31d26079c9988e25011e066c07080d300ca1af4063872d0e5e215c42287730f8e090c2fc8efb083a3bc41ae836b0b964ca477145f3a6623894047819b01c2037c06980650d7a093401a81df083a3bec22687530b963bc219dc32700ea06cc0df819b00ca1af435d84530c2e0cec393808f018e1cbc42287c70be61ea47178e751cf639b436a87aa8f531ea40df81b301be034c35e86bb03be07848a3824d1c9a1b547188e8f0f570d442858c948f53114c0cd8065011e031c39788450ed61cac42a8781037e06cc10e82d1173e1b543d487ab1c7e142c6054b9f81be034c7448e990492093c15747a98daa1eac1a887a918151eae04784530d7a1aec64a93150f53142c74e472780ea06fc0d984532662066c35d8e0f1c36382470a86d506a2256498a433b80ea06fc0d9861708a64cc40cd80910676383c70d8e091c2a0d4498a461788a60c9c998819b01c2034c03286bd0c2e144c7078727247e4ab4063841d0e5e49dc70f835d06d6211470e87c726511c9e998819b01be034c032824d2602077c6d9808d24ea1d4a30bc453064e066c032808f018e1cbc42287c7067617cc398883310121cac42a871f00ea06fc06f80d30e4e1b5430b850b1d1e0924980824f266a372a393c08f01be034c74482492602093c99a8dc28c2f066c2a045f381c2037c06980650d7a107401a835d06d609347458e6b0be63a3219dc3270cc6196c2ef833a8be7172c994433b81a6038435e8075037e06cc229819b00ca023c063872d10ae1d343e8873110661eac19d841d06ba1cbc42287c70be638bc7218e3d079e494a2f9c1d100ea06cc362858b01a61af407081bf08a6066c032808f018e1cb442b874d0fa21cc441987ab0676106420f872b10aa1f7c35d85f30daa0c546308c570ade3bb42fbc5cb1cf917ce7668ec90ade0f3c231433b811e114c0cd833b1d96142c2fc861686771af435886bb0daa0c54626833f18ca142c28484ff0bee17cc73d833985b20b4c898432780ea06cc996407583a201d4998819b01be01946f58def1c06023c1939311067237c43938e0705220cec3a980f301d24c4c6f9472780ea4cc46f581d11c06034c07086bd01be0ce46f8824d006a10746ff850b1bde4c44193808f0336019435d86c50c5e16fc3938753051e37e49038ded1c02162c2b78aea8ea747a410f433980ea074470193111bde0c9c9988deb011e066c07080df00ca1aec14483391c0e18bc2df821f0ede202c39980c70e4f03d4700433980ea37bc14481d11c064c449988deb011e066c06f80650d7a1aec19c8dff0a1617e46ab86d51bf2481c6f680f1018e1cb442b874d0fa2185e205853b802605ba19cc327266237ac047819b01c2034c03286bd083a37f41ae836b0b9637ec02083c907721f143e38857108a1bf43978017018e043c07880e91bae37b40c48db083a301d40e08def038637e40db8ded0cb6038406f86630d76074419c8327266237ac047828f01e2066c032853b0ede202c39980c7088e1144776453b851e1aec10e8325065a2a920e8c075038237bc19381c31bf20a3c07080df00ca1aec0e8821f0b7e18bc703833b8b9637f2193c0df01a6077c0f3824d1be1074603280750382070c6fc93311bd637bc0db8ded01e20744147876710aa1e0419382b1261d0c9e0e08075036e37b407893311bd6023c6f781c31bf20a3c0cd80650ede202c39980c70ed621143d487750e4e038406f86630cb61aec1938df103ce0c5419d82430c2e0ce698f8e06864f4cc40e08deb011e06dc6f680f101be034c1249301049e4cd46d841d1811e0a3c0cd80e101be034c35e925b0ede1dac40588450e661ea40638339062a37c41268035083a37fc2208e0080eb199c32d813503a20c9c3a98e3306460c1c03a82d70a760c8c09a933123c207145e38ea1259e2e7a03ac1d1064e1d4c71982d7026a199c32d8323060e14ec147806501e645bc03a91e123b63c328f0c2d7264214ea8edc08f051e476c749831514f1476e0cd80e101be034c35e824d049200d4127841d23c2113477d407580ca0a3c16b80f322de14ec04793310336037c069807523b61b542299318a3b7476c984824f049145be07080df0d7618bc2df916f044514ee147933101be034c29d92bd0ede202c399871b2662066c0328e231c4e03d422283e7018e000c03d4bc78d762eec5e3853703b22ef203ac6bd00ea2e9a719d3311c66386c0e88327026a199c32d830701be4d1c9a2875323ee4c7476a80e10d76037c9a1c62f0cc6196c2ed531da662386c0479147026a066c06f80650d7a0a442299315261e4c7410f876f10161ccc3e580c7269203a47658dc30a164c0464885f91d114c56148806501e64c528b7d16f056138ce06f81d1268e4d1499892071c66) (q (ReplayFast.packedGroup 6 0xa041448ea11cfe485417b8e450e4e38ca198c1691de20f3c06880d7088203d4011808f00ca069c1988e930516031c395872d10aa215c3ef877308ca107c1ff8421084a09047718dd3049e499a198c065258e093473f81ef051e0cc4733416b81e6113c2e38bc682d305a4153827f01c6035428586bd02d63b247658ecd083a0d74734416b82d20a9414d827f01c6035427f85090a1606a4011808f00ca1af40b58c950832107420f835d06d63a7474f8eed1dba03cc2278041079207160e280c69d3b06a4047806501ea111473480c71db21cac1ed8e5f90aa1f7c2324c9580ca1ac477c8e9d1cf603d422281e7018e1d4c395872d0e5e215442b88450f021dcc3b582af048608743058595067105ae0b482a101b606a40b5416980ea1af43628e5f02d2026c64a41698d7605a4285807506963b2a72fc1690a16196c33284571daa13320b4c0750d7a1b140b4809b08ae325620c841d0052451a0b4c1690516397c28581a90046023c0328e331df2044c07a8445243105a628581a9011e1af40b48c950136115c014841c9cbf01bc01180750d7a1b1464a828b1cbe026c22b8419083a451e072836b087a040431d513f888a3c3603283cf0779397e047850b1df203d40d48065088a031c39788450f8e1cb442b874d1dd20f3c0b68df980260eda64ac50b0352023c0b48eab02d7325474641699df2111419d8ee8804705a40b580231bf20a9c89f8ed09bf301d435d913f1be70d2c76840238046023c35e8df30136115c20e835d1bf209fc1538ecd1cbe3b226fccdf301361af422b8419083a0dac21e80291e1937ce011850b00ea1aec76582a70695008e28586bd062a37e401380230052036c06e824d1be544fe04783151d26026496382a11d56093473f8efb03be07bc1478e67007e3c0403280f50882031c39688570dfa4aa47784f0f80ea1aec1a54f0d80ea02ac0724ed59d960a9c9538eae9bf3142c18a8df91d1a3ba4755c0990542093401a86bd08ae10726fcc31502d2325664a844f0a16023c03a86bd0676026c22b8419083a00d41ae836b087a37e407f8e6901ca3a0e1508e90867701947478ef901324b1c15080f506753256227850b011e01d435e8c950136115c20c841d006a0d741b5843d1bf239a474882a1049939a60478e5f81ea0f3c90e4df984fe0a14072824d02023a0a64ac0651c7e3a3c77c80f101324b1c150833b849a0f3c73d81ef051e397c198c0c7007e0716397929500f501d664a932d26620cc470f8331266201d497b923f0336019419d81c5036606d40db8e991cda031c39688570e9a05bc734816f02e2044c18a8df88e6b1cd40634e339c06142c6ff433ba66201d497b923f01c20cc40e281b51d32066c03281b71cda031c39588550fbe034c35e8ef51de23bb41f3850b08ca38cc77441c5838a07040e18331266201d497b923f0336019471e8dfd0676044c0aa91fe9d333a641458ec89d334bdc746433b9bfa3a34764811325dd071619d80752662071491883311d550cee03a83311cda4bdc7469331247e066c03281bf1d920a2c063872b10aa1f7c19d4e6d9de21114776433b86623bc471e8ef506763bb2734c1131be1393636a85409c67107c20c413d82a204f2717c06502aa04f239ec513255a38a2380c5f90815185e3638194866346dc03a92f72662066c0328331089e110c7808e911c4606dc0e181c11c863b3470083150e790cc607086bb01be18bc2df807526624bdc91f819b01a6019435e861706623a54782828b079e031c6fd872f08ca211420f87c708320ee41b28efc8663185c07086bb01be18bc2df933100ea4bdc91f819b01a601941ea8dfb1c5e1c041de923f0336038406986bd0d761f1c3e4884510661cbc3a180c7051638c47098e91036611946f8841f022610640a18e8f066e0cc42858c4c8e030194070819b00ea4bdc998923f01be1aec31785bf0c2e0f5471981b70e023a4a719ce2f00ca03840cd807525ee4cc491f80df0d7618bc2df861707aa38c4380c28b0e0138be03280e1033601d497b9331247e037c35d862f0b7e185c1ea8e2f1c661f1c3e4884510661cbc3a180c70516384c74981c11be2055499f4e3380ca0ef2717c06501a603840cd807525ee4cc491f80df0d7618bc2df861707aa37ec9938e9105162e7a6fdc6bd0fc61f9c42287af0f8e1cd41dc80c706ba0d941458df3883a3a3a6f7d23f1c26388c1458dd78ade44fa30bc0752662185c70d92311c31185e07086bb01be18bc2df819b0c2e3b4c78281b5037e0f3c7238dd71c09185e07086bb01be18bc2df933100ea4bdc91f819b01a6019435e83d50c2e37bc6f98e391d9a06cc6fc8113077a1f0c3e2885510ae1f7c3a68465083e10649124df380ea48c40da8e369bdf4d1c76881b51c89185e1ea80e10d76037c31785bf033601946f785350386185c0aa81131be6459c1dc4df3801248aa6f7c0751bde3b449188ebc9bdf0f5407086bb01be18bc2df819b00ca37cc0df8def1baf044c6eb4df381c2034c35e8ecd0ade11a43f188450f8e0ee41ae8365257537be0e38075266207149188df69bdb4a543f14dd780ca055409e9165077936c61458315002600540b9840304851cf60aa873c992b196c33281b3036e13325e3c3d5173f019438047ab8e0e0ef23d4c2430ec300440b6472782aa4ba230bced10382) (ReplayFast.packedGroup 6 0xa5c03a86bd00461aec23585610ac601941e78ee7236d451e0808e9a9dcf110c35d862f0b7e3b9a733d2151d9917de22880650bee0d741b2914124f6399c1de51418d7a3bd604d841c8bef114403285f7077d3b9e75083bc9dc311ac76ec6f9236d3a863e188550fbe11a26ddc3cf00ca0d941db47678c2a30c2235c02307e311648db433980760d9421280a10e4621143e38dba83a3074407a8eed0046074407880e901ea373c04a80f31d3e1c5c18a80e700ea01cc35e86630cb61aec23585611d361be419c8f070bbe10647218e7d086616042e5876707e2308a74dc071052e0392235c02308aa11aa19cc6f91df23c1c2fc83388e2f373c7348e908df3198c32d86bb1dcd11ae0e880f501d203cc0118e071df23a7c6e78e691d220c542fc8aa08673198c32d8ea11cf907460e8833901361af40118455083a0dac76c86bb00ea15842b18419083e3bb4020806507b601ec38b88450fc611aa19cce9b004601d40e8845506721b1422186f91dc618ea37cc09b0d7a115420e836b06ba00cc01486f88ecf0f4c1e48ee08df30a2c047807500ca39f476e81e700820f2403d871310aa1be43b3801723ca044c168814d1c013a6e35e80230d7601d40e884550ac2158c04d841d06d60d7420c841f06720a2c0d3808f00ca031c395872f10aa21143ef87c71d363b6477683db08c53b8e04d86bd083a0dac0148419052e0394080843c9d3701946dd83b707923b720e8c1d1228e3ba40e8914722cd1ea694b81d683a30ce414581a7011e0194063872d10ae1d343b981d11d361ea47744e9b83a20ce4145808f034e0194063872b10aa1f7c0118e5b1d071af435d80750ac2158c740ceed08d20f9c77a4e77834e023c7714e5b88b23bda0e8c3390516023c0d38065018e1cbc42287c70e5a215c3b9874d062a07443d48e671cb60eda733c3cf1df1396e3a6808f1cb51ea618a828b034e023c2fc87a89cb7004c0b641d18d8a18ec19c828b011e069c03280c70e5621543ef802300ea1af435d8e67052e396c77f84590ac23be42b181d09cb70ce4145808f034e0194063872f108a1f1c39688570ee61d340118db11b76396a733c0230cc6196c35d8e671dfe11647734e6786720a2c04781a700ca031c39788450f8e1cb442b87730e9a008c6d88dbb1cb60a6c7834e5b80ca1aec70383bf0b7e18bc7834e0788b23c1a6ddc0651cb50ce60d38023011e36ec19c8e071d56399c77b84471dd9399e22884431e0d381e74684431d210ce635e8455013610741b5835d005200d419180651c0e4b1c755824d064e0a54063872b0e5e215442287130f8e0ce47338e831cf1399e03283b7077e0f242e58e769c0f1af435d807508aa15842b1809b083a0dac1ae8419083e3a347458e6707921f0c42a87df08c63a426ddce071b76111c2268ef89b77381c14981a7011e0194063872f108a1f1c6dd92f71d1e3a3497b83651ccf01947488e5b879e0eda6ddce070526069c7408dbb1cb6069c0478e79052601940638e6701b63a0e04c872f108a1dac39588550f020a4c03a80651d363a0c127824b0062077c10e82d105ae05346fe4e8385260aba733c0990492093c39588550f020a4c1578e9a9cb70a4c04781a700ca031c39788450ed61f1c72d8e7b24f6087c00a83be9cb7023c03280c70e5e21143e383651cb60edc1e78e7c9cb70d9403280c70e5e21143e38e669b7702640478065018e0a549788e690492093412781df1b761cac42a871f011e396c6e3803f013d36ee0478065018e1cac42a871f1b7600fc99980650b961d4a6ddc72b10aa1c7c04793351b753a06149808f034e0194063872f108a1f1c7478e6b1d1a019492b4e0780463a0c77f8e0708823c1a703ce9701324b1c1918327034e023c03280c70e5e21143e38ef706ca381c1e78f069c0f01941db44018e5e21143b58e9701324b1c7408323064e01d40328401052a0784126821d004e00c416882d7029a381a741c1a7011e01d435e86bb08b215842b1914125ee3a348b78e831d2a1f0c1ea88550fbe11a474851d985ae47d28b7d1471dd2459e2208eeca28f11242218ef8a2833c3c9504e838d761164032833b06ca0efc1db85bf079e3a0c3174f0f8d761164331865b1dcf0a6c98f4ee382263b5616b92429d43177c74ec5cb18b939a614a93009ccf172c1df4df39d9a1cce9188eb28e4f03c407980f51d9a3a7c90a8e4289ff0b441a7433980ca3bdc7738041079201ea198c41f08c9095601d80a282d3031c399880b106a187a011d1b70d7a05a4011809b08ae106420e8ef1083e0d741b58ee300820f24780808f00ca03d4221825504fe0a9c76881a70389095622180f50d7618bc2df84652282374a011c1691df614142868023011e01943588f0101ea1104198827f05360a9415382a11d4239fc7688e9303ce069c063872d0e5e215c42287730ed6477c12191e504aa17ec19c433182d23c0403a86bb06621c9c74984ff034e37ca27fc6bb0c5e16fc0b48efb00ea38cc768834f09fe3bc464ac44100ca0d9464a4e338d7618bc2df844101ea023c032828b018e1cb43978857108a1d343b987c71b623bc46e9c065192b0f3c1dc472780ea1b1c04c8249049a009c0f780e5056a1426054827c866305a477d8f0106623c3c76844ff85a23bec22080f5011e01943e387c9108a20cc3978743018e)))) (q (q (ReplayFast.packedGroup 6 0x2eec14783f08e2f03a407a871687e3024c21f8065018e1cbc42287c70e660fc492a4c0b804601d435e8e1f18163a326ddc02300ea1af47078c0b1cd536c601180750d7a38847478c0ba4a205ea399c0230a260ffc3994bbb835606bc70191e31c491cce04983cf00ca1c1e0638e5f0e5505c603280930e0e3252011c17101e603d474f840902e203d407480f300461af474f8ecd0e2e0c5454c446b98162eea0b8c17125410c9e38988550f860eda0b8c075064e05c40e88eed03a210fc2248ee31df1074621f844308823b8c7744171864e0a5c03a81d102e2069c73391e082e30744193873302e10ce622c8f0082e3074419392f7004601940478ecd02e23a420e8c327052e01c4047807508d607440d391e1242a041c072809501363b246e183391d95074619381d106463b9c0e8832708d636c48db9231083a3af26d8c1d1064e01d435d8297069e0bdc19ac65b0cca14d426641d188d60c9c047806503a23a64063872b10aa1f7c19a8e831de10cd60478065064e074474c80c70e5621543ef846b064e0a5c97b8071004601d435e8e811d923a342b783151c7a249c90c41d188d607448db83cf064e0a5c97b841d066a3b4220ec3cf00ea019435e86bb0ac2158c6f94335804601cc35e8e931c660c5420e8efa83a346dc1e7846b064e0a5c97b80710046023c03a80650d7a074419a8e39020e039404a809b1b8610e4765899d884a25d219ac5350bee375a0e8c327052e11ac35d862f0b7e4bdc0388023011e01d403286bd1b62041c072809b124e26740e88335018d36c629a83cf0046023c03280730d7a1b142c58db1189a38c4063831503a210764938c1d083210741c483f29b631af42b79327131e37ea235d1b70cca11ac19380750d760a5c1a782f70cb61164266446ba36e0c9c97b8023011e019422c8d5308d63b247468171862a0a2c063872d10ae1d340b84d53834e06a4768446b811e019423580c71aa636c41458ea49b630c9c97b8d531d0d17de36281c70ade162c2fb446b9aa6115c1e7846b1d49354e22c8327052e01c432d86650c4608c4647c2ed0999313671c828b1c6117de35e86bb1886352c6a3823b066a3a220e8c72f108a1f1c39688570e9a32546e981d11d95102603a9212864f01d435d9211064d100692380c686770a248f2432786763b3419d8327087e1be477684511e0d0c9e200833b0812069c04780650df20c9c063872f108a1f1c78385f71dd914ee0b081d28813008c35e86630cb61aec22c8e071dda39f42ef85cb188e354c1958c8e8803069c04780650676100437c8327018e1cc4419880908123c040d380231c9910060d3833b0046023c03286bd0d76035c0718401064e031c39588550e3e3c0478386d5189a0c5474893370e2d10260d3808f00ca031c39688570e9a008c8f44401834e0cec047806508ae3be473e8eed06ca0a3c063872f108a1f1c1df83f18b8e3c1219dc53b08020cec03a86bd0d760fc42b086f90ac63b241e78ea10811266e3e287cd90ae1f42200c4010a7710fc22184470df23bda200c33b08021be4193853a8e4f026414a80e48a771af435d80750df2023c0d38065018e1cbc42287c708121cb442b87d10e5621543ef87130ac2158c73c8ef71cee37f425d8eef07ca118c20f853b1dd21c0604d84188a77008c0478727084a1c046e38e691d19102603283cf0a7510060d3833b011e019422c8455064e031c39788450f8e100473c8dbb1cf5100604781a700ca031c39688570fa21dcc39588550e3e115407180d7004610041e78e5b1dd21f3420484050bf200246de4401811e069c03280c70e5a215c3e887730e562154389845908aa008c2008ee90f9a1c9c2024401811e069c03280c70e5e21143e3872d10ae1d340118401062a37e40b94401811e069c03280c70802172c5cf433b86763b246d8833b004601d437c899aa433041c072499b8d7a1aec7788ef70daa31344cd83151d1a0a548fb51ff80ca031c39588550e2601ec0038752a3ef02641248ed9856a03926d8c33b1d920cec03280231b623b628f4c4011dff0c540b84ed980461af435d8ef11dee1b5457a4db1834e10fc07180d7011e115c7748e79051e031c395872d10aa215c38f874d0ee61f443e68405001236c46dece8d1cd209246e3824f01451f3614780d101ae023c20f8421084a3b646e38e6900b63a3499780b48e4f0194004807a8677023c0328443079e0cec37c83270f9a3b440d487268f9b0cec37c8327079e110c0478065034e1c9e063872f108a1f1c29dc3b7077a0d741b2914124f63bfa19dc33b1da239d40d491b70886008c047806508ae3b2c1b2853b192a171c769453b8f8a1f1c42b88450fa21cbc20280c7084a0a246e18e691d110cee221808f00ca069c19d8327018e1cbc42287c70e5a215c3a681a7079e110c011808f00ca14ec1db433b88ae069c07180d7079e110c047806508d6031c145828f067639ac1b28e6904920edc6de824f0f9a1094969825488d70194396872f10ae21143a687c7076e07460d38023011e004c1b28173062a0cea011c1d10e4e0744011846b1dcf46dc03a86bb054a0d2c764446ba36e11ac37c92a08047008c9504ee1818e1cac3978855108a1c4c3e3807900120eda6f9c2a51dcd008e0e88ee1004637ca8f0c1670d7606749408e3923b70bdc1a740239dc2) (q (ReplayFast.packedGroup 6 0x8c35e913d1b46367c6c1856f18850c4e35e8baf174e0ffc5d1407580ea038476e41cb9cd2065203ad1b700ea026414a824d00460c4c06881cb067236020e5c0750626034404c8295049a008c0e583391b210c4e04c8295049a009c8fb41cb811e072c03a8099052a0924127824d1cd24bc492e86f922de034419c80230626366a19cc027003e0202189c0231b0e367c6c28d7b051e011421280ef03a349a4051407580ea46dc0e5c1cb1c363c3c5dd41cb9e1e354a03ac075236d020e369831303a101d603a865b0cca3c3c266407580ea020c39e81cb020a01bc11ed2410101072e01186630cb6361c6c88d9b1b520c542fc85df1d3a3662041c6f90396041c011865b0cca116411e80831b0108f622c81cb020e008c32d8665067208f40418da28673041c011865b0cca366c041c4c303ba13ac041423da4ba10fc0e5807500de0fc491f823d10ae1cb43e28805018e1064285925d087e008c6cf8d9906ca1d0c29e423d8a1610fc03787d1047a1cec7668ec906ca101421285071b8508f63a6850b00463bfc6c841cb87e2072c7118e0901f208f437c41cb8df201d41f8923f087e116411e874111be072c72280f90671237e77c80f91c7d072e18a925d0d8a162c35e850b0e76310c42b87c51406072c71e8e4306ca1d0e23083b68e833b3407c8e388e771d342858efe8e67008c6c180f91b3d01d603a80231b1201bc20cd241237901d674784191d2e1134735806900463624082806f07e248fc7188075018e03ac38bd1ed1b7d01d674b844d1cd601a439788450f8e3a341b28075077d106603786f91d1e3a442208e6b00d2008c6c483f1247e116420c80c701de36fc283c04f253910667478e8d06ca384c749850b0882008c6c4923f0e5a215c3e88405084210947458dbf00aa4a721f8c3f105160a2473a43f19bd23a2211ed25d08b210fc91f80c70e5621543ef841907e20b4411e85131c3638847118e091c4a11ac2b783ff08cd08f621f925d018e1cb442b87730e9a1cac42a87df08b2034414d82b7049e08f418a8ecd1c723b447648ed3083b0f3499343f1887e4974063872f108a1dac20e8e0f1c3e079c1f88224883b10fc92e80c70e5e21143b5872d10ae1dcc3a6925d08b2034414d82b7049e08f418a8e751d923b4c0f385c7044908f611e801103ce05cc73d850b1cfd10663988833101210fc7478e131d223a4c718850b081315bc29e440390661cea011d2a10812008a193c4491d91074628384fd2261008e01192a082e30d9490d413d8122490a011c023236d01d674b85cb1cd5008e01180750d8e1af414d8403027a386c766809702f6009408b84190046237c70d86bd012e01d40bd81171bc605449598065087e115c7658ec906ca0c9a09ec29b004601d436386bd027a1ccc09e81d100461c5c0b886f9004601d474d8e1f020e0ad496e41718806110c1e786f9083a05c238bc6bd012e025404d8db308722674710417180462eec97b840300ea019474d8107056a4b747128def1c1104f6011865b0cca116438b813d02e2388a38bc02308b22eec21f80dd01ae100c14d807500ca1af46058e1f01220a2c8f1817b018e37f408581170e5e379442281510e8204ec6dd82d71cf104f6011845908ae196c332813d1c4205c68f184cc827b1c5c97b802308b22eec21f80dd01ae100c14d807500ca1af46d891e302f600c40858117045a16fc64a81710f920a2c4198df11bbe1d0c09e4db181261c5c97b83cf004611645dd843f08060a6c0328e130516031c39588550e264b3403d4717804611645dd8457087e035c201829b00ea1af46e38e7b1b62388414780910e2d371e0118459177610fc06b829b00ea1af46e3817b006209346f3828b1bd30a3c7354de786ca024c1e7840300ca486a6e3c02308b22eec21f84031c1e0a3c0b883f18b8e389a0e8c4030536008c03a86c70d7a074470d8ecd012e05ec01281170832008c46f8e1b0d7a025c03a817b022e378c0a892b30a26019421f84571d96371c76441d188060a6c01180750d8e1af41f881d10e67388c04b817b004a045c20ccdf901c9074620183f1004601d436386bd03a2106470f809702f63a6c08b8df88833100c1f886f883a31aec14d840307e218bc2df81d10516024401180650d7a110c1e786f9083a2eec06387330e561cbc42a88450fbe1f1c89f84651c4a3bec20f80970831100e01180f101d203d47218dcf02fe388a1f8c02308b22eec22b843f01ba035c0e8828b012201d403286bd018e1cbc422874107e236ec2018e2323c605ec700810b022e04f46f44dbb804601d403286bd1c3e478c0bd8dfd0062042c08b8de502a204ec16892c28807008c03a80650d7a1ccc71091e302f637fc0858117027a379a1f8c1d101220a2c0118459177610fc03280c70e5a215c37e845701ae100c6dd8e7d07e23be2201c0910046144c03a80650d7a387c73c8ee902f6079c201810b022e005c01e8de49b77008c22c8bbb08ae10fc06b80750d7a1ccc7108e7b0e2f478c0bd8dff02163b520e8c29b004601d436386bd0e2e36ec97b8e911c26074404b817b022e37cc74d8df98202041c0cc4df38046384c8f18df10d7a025c03a817b022e377c0a8803d0a26019422b8db11816371e2018327879e0c9c03c4dbda43e1c4a6ddc6f90e2e0a6c01180d708ae11646dd8c0b1b62) (ReplayFast.packedGroup 6 0x9046d4407581023abc03a80811d4901d603a91e3010207440d881670cce196c180851308d64bdc35e809702f60094018822b054a1cf2235c07502ce199c32d91e301020c0428981d102fe1c5c21c846a83a301d404081d108390c4e04680ed04b6011404f4083802e4b143b74081810201d404b80230d7a020c0d8817b004a00748de8d9b1b22024c0be817f23c6008c6c58d7f253235ec6be828500ce06ac0218313013e1c8442b872d0e76367a189c023049e094c95b8d88810701d4011872b00ea008c2fb808106264bdc03a81d123c6008c6c592871afe360c0d58351010635f4086814f0046478c6bf80672469020e0118d891b161b1c35e86b10d76060c08b8d7b04f246ec12992c1167a06f45a48b210bea17ec0418da28e5707446c845f783a2366a189c07523c6199c32d8307061107460e8872f00da1b1c6ec41d1822e47448dd40c7821a053c09d4081810201c403a80970d7a031c0d8817b00624b8496140c78102031c0118d910e5e0742063c0c70e5e02040e8c07122e9031e04080750046366c0e88da900464bdc6c485f9089a0a2c8f18d7f00ce360c0d08093052e367c39980c70e5a215c3b987d125ba093c11f801503c6101c6c28425259635ea0e8c0231b060684049829725ee01c404b86bd0d7617dc2df862f045a0384018817a81031af403a809703a206c40bd801d004a041c8f186670cb60c1c011831301023642189c6bd012e06c40bd801d004a05fc0b3851323c60c4a235c72b08d51c5e38b8df6883b008c6c74313820e020423580231b0e366c6bf82d707fe10e418941d183a2008c20e8d908e7b3a1c2fc8ec48e5f0144363922283a301d48f186670cb60c1c0e8472b87fe0c4a38bc2d71ce50c4e1898bb683a3074420ec10500da1b1c04091ed00a206620e8c1670a26478c04b80230d7a1aec6c38d9b1b0635fc034828f0126068416b82411b5211342fc8d89256e4bc47348295049a093c6c28d7b006203ac02281d123760ffc0de8bef0daa368a120c09300d2008c14d8d9f0e661104063872f108a1dac120822503be079c1268d888483008c6d385c71b3101d603a92f70482388439e8e1f00d611241b2841d0e2e385470d8e190046360408192f71c260a2c91f80710da60204706801d0072013c02a82510e6236cc70e8deb01da109c0d581d08e2f4bdc91f8e1b1c12068470f806b1c260a2c70a80f7018e1cbc42287c706a20a94038871703da48cc11647179c2a4bdc70986c71c1a09d41288a62883b0904710807525ee1cf470f836508920a9470d8e130516008c6c0923f00e204147118e27079a10743a68e08883b01ac35d81a101f2031c395872f10aa21143ef87c7077216fc3178459264e3892120c71700ea09040118d9102061072398c07103660bb40a64717a54246dc120810700ea01c401187170e9a366a38bc0750482041c03887170e621d368f68107052e4bdc36386d304f60ada3a0c1b301c91cc618a8731004636643a08365004636646cf8da7079a01ac18a828b020e0a5c97b923f0d7a1aec15b92cb049e36140f192e70eea21143e383b90b7e18bc22c913d15311d060118d9f020e1af46bd8439084a248c615913d036e116474d471780ea090497b80231b12490401192f71b12041c0388080864f07b410a4241a54246dc1208075052e01c401186bb08b218bc2df87171b223b2c71c83271d9a1d047648ed3020a01ac1b283cd07721f0c42a87df08d211942bb84211d9e302c763471780ea0a5c35d824108b218bc2df92f7247e069c38b8e8f1df2237c7748efd051601ac22183cd0f551c5e0d38075052e1aec12084590c5e16fc97b923f0bee041439882b7049e1c5c14583150ec21d3443b8e431c7a391c0778365079a36dc1dc92cb0f8a38b442b81e30ee64b9a43bc28b049e1cc408282970d7618bc2df807101f203ac4948eed10ee013c1b281e3010a4b9c1e0877926060ee23a6c24f0e9921de731826f1b9d1d8622c806700d621dc6fe81c11d351d3618a828b0e62069c063872d10ae1d343b9876125cd1c5e39892f700e238c438b8e90981701548a4492981f203ac6e747318892459a38bce951d1a03e41e6806b06ca0ee43e188550fbe119421287168bef008c6c487331b3e36646d3828b088201ac1b283cd24c5090603a92f7247e354c1208ecb1da2142c768844b1c724bdc76687411d9217dc2b7806b018e1cc441988090a79090603a82410046366c082841d80e208f21f8d217048509066a98075052e4bdc91f83f1020a24a46d88c4d056e093c1208eb3083a03e471b441d818e1cb442b87730e9a1cac42a87df1d7a142c6478e311d1a107474a4241852e041415b824f25ee31344948d531816031c395872d10aa215c3ef874d0ee609047808e910a16323e18a92e7002205ca120cd5325ee323c7498f0b1de20c5497383cd0482004423283ff02e5323e32d86650a16323c2354c4d851631347498e910a1617da6d8c4491cd9302e08280711816390c07591ed1b9d302e082807101f203bc8f68db692531b142c5806b1d1a3bc47768e3d062a15bc49443f18046362418a83f097770264897499d854218ba286c06d00a60212189c6bb06260cac5f045058a1a141489847438e62031a03ac07525411cee220928e8da7014c8a7450780a645da20cc0cd01b247b21f8c6c50b16))) (q (ReplayFast.packedGroup 6 0x1b9274bc7131d2b11142f94e91a2b60b32746c68f0de2152c3744e8b80760f6c21680791d134bac0504e8787ca01e438e87e708d13a0e0c586ce9d0307040a64e7f8c621b3a73ec1bf05320bac1a24e7b8a4e200273cc29b056d1d0603787409cef070c1a24e75862a069c0b64e4583863912736c4e708ea1e72735c57708c539a61af83b69ccf0c8413d4e639b520eba72fc7db085d396e10f80150771393617c82f30cdd391615391528e6f1cdc0964dbb807603a46dd4e43857a0c6271fc42d014138f61f680869c730b248d087b306a538de2bb81d29c674a448b187029c6309cc3674dc39b861c4a717c0350759389e2f987350e264c0c7134e2d8e321d740e94e2780f6389600483b69c474b5c9484e1981f2386270ec2a70c69386e24a812c8dbf1b7c3674e198aee17cc9074e15a5224c340b74df39be60d12201c4030e05383616883449c131e1c1584e07862e44c2701d1f10675380694a807a9bff160c3674dfd8e0a1e2a6fdc053229937e6371834a9bef0d1c1a2868f1be70a9c3724def8b8e37ae1af83b89bd31a3c3724de7837e1c5a6f2c1a502264a426f1c7b90d85377e1cb85b69bb34a6c3f14dd38dc60a9c1a6478385021e0a6e7d15d0b61371e3fb850e9b8748f442a4dbb813e4b4411f4db7a4964a426d9c28103c61e0e3c1823e9b631b0c3dc83549b530dbc1b6866e9b4f06a42f94c0b80ee47cc6054da38de21a3c2a586e49b3f01dc6cdc713247a4a426ccc7970f1536560818d9180a245326c7c843102615e26c5c7dd1085362693c809e8edb1db48b181429b0f05546054d858d2e0c1a182c69705fd0bf617e86610609360e01d809e9b03044c0a14d7f88a64c926bec1a924051d4e0348752880301a42004d7b8d6649ca6a9c0eb24d905ae141816a8df701ac37d4c8f833e48ea601c09125cd21a6222932690cb0a149954863851e39da430c44b24a9217e359927090bb0234976485b8d66449242bc67122d9031e0cf80c690ab067c717484d833e300a422c4431ba50956046825490831ae4946483f8d724ac241cc05d042120de35991ca906b1acc8cc43e387ca0f8a03dc06500f501de032807680f3019403c46058d6a1812300c6b50c01180e35a86028bff1ad42ff45fd8d6a17f2287c6b70a1d05b6047816c843b01a410e40a3811a028a053c08d014d08fe048823e82df023c0b74173811e05ca1ddc06b07750ee603583b8813f023404f44078126101a1dbc06b076d0efe03583be877b01ac1de422180d20882112c0690449087e034821e844701a4111414380ce050a09fc067027d050603381408277019c09d440581261012050c08d0141029604680a484870244121440b8126102a36bc6b30dad0c6635c83188a231adc288431f8d720c7a18ec6b906390c6e35c831a8db31acc36c46dd8d661b722fac6710be920be037924c9037213441f479b909a1e6a40ac84d10351f6642e88408f7721743ec46ff908a1bfa39cc8450e7117ce42a85f28f731eec3dc47a78f761e9a3cac7bb0f29204e40a88128ffb20543fe47f3902a1fca3eec8150fb920a641c882e904720e441147db90721f6a3e7c8390f9d207641c881c8e0b21a438247af90d220a2299c7af0a6520ce3d78836904f1ebc413480d8f5e20323f3c7af0fcd1f063d787c09017202c41a4825901620923b2c80b0ec911ce4198472901320cc404475d90661d7237ec8570df91efe42b87be8ec7215c3b146c390ca1b0a421c8630d85210642d86c290772184361480190be1b0a328c8430ca11fa642086508e0b20ec3284533900214ca239c7e908e5005e38280168e071c0c00b46ff8dfe005a37ec6fd002d313614f824c867701a419d4c0b8226019c9174bef80e24b0a5dbc689235d24a635d91b091cb02648bf48df813245f2134c09904d121de338917a848b026412244158136105205ac095016916e633985b8845701c411544178136105a20dc09b083508ce0388232845f01c4117422d80e208b2118c0710461093604c824c848f02641234249813209223ebc0992259092e04c824a8dd71aec37546e78d761b9a372c6bb0dc91ba635d86e8895b19d4256451f8d7a147a290c6bd0a41148e35e85228a3b1af428e414d80de0532044c06d011116f633985bc8b7719cc2dd44b38cea12ca257c675095d12ae33a84aa896319d4258408580da0212355c6710d551abe33886ae8d5b19c435645258d7a1492040c3fb01011f4634386a88f8f014c8a247c380aa452a3d6c07122291dfe0118d9e8ee7008c6cd476f804636623b5c0231b291d860118d8a8e9b008c6c4474b8046361a39ec0231b091cee0118d7e8e67008c6c0472f8046369a396c6f10d9d1cae037804f23791c860d9871780de47ea358c8390efd185e079927c8bf71bdc31d45f780de06cc0a645f589de455a235c04f01fa453220cc1a700d20b5c97442418ac211f4291423da49e202c3d641cba0fa0b5c802408180ea4b9404091b700ea0a6435d834f01c21be2040c1cb0102041403a91d7047907463d787d683971074040c07505321aec1a580cd01b202048f68075242a185a040c2d1010201d414c86bb0696070c011913d0d7a2bc2040c075242a1b1c0e5808082f721543a5408180ea0a6435d834b242a239494080d30102185c03a82990d7610641a540818046361c6c482890bf2) (q (ReplayFast.packedGroup 6 0x4fa60fb822a8fab101c30e880b0fa94f9e28581729b0306946c053e588fe0dcc33753e3851208929f0c1ab028538560d28113029e38523bcc0fd010908fe11f8779106618729efd17b0d454f762758584a7b70c840ca8199022e46e29ecc45706e6105a9ebc54b0de213942c253d5907620a42fe53d38f5e1e2a9e8c16706354f3e42488190b554f36310868d0dc94f2e33d869ca793184421753c788ea4f1634b866ea77718349dd53c380a2021a1d9c37f07661274325864f0b624e0c16543b38fe21fd440e879507654f062c985aaa77f1904321936aa77b11f426653bb86fa179c2d552c3836a4b0a9dcc5fd23d61b5a9dbc6790d39123e325848f0b614ed62cb85b68fbb178c2c8860d0b5610bc3ee881ea4bf16e42db806124bd4ece34b84c2a763149c29b850ea75f0c840598278a75b0e341cf8036a7570cb41aa53a99e7641e41e4907aa74f41cc83e85f9210d428e2cb85da9d3f3a7c03d4fff9ffe41d416b90a2a74b1ad449a53a3a1323efc12990a692531a3449453a186461b9a9cfc6890d554e7604d80970a414e6e14485f2a7334b142bd46518ca24e5e3f98498a72b0b2c3ca86c312f718444bd53939092468436d539186463a329c7c2cb271b1e5442986a0a71718244835389812a006c04c802d042a09ea9c3c4f109554e162d69383903a1e429c0c2bb05954dfe34984c8a6fb460495c537b8666216a9bcd15b25714cde99b8848a6ef026c04a8438a6eb164c2d651cb8136025c2a28520908714b4269884310021fcc8e5497b8c1625ea9b9c3ff0bf94dc626a936f88de126a300c2390c014db60948196a6c7026c04b9362a6d7126c9b4c2cb26cf1e543fa5365812a025c0ca536388ee148a9b0c095013209ea9afc01b005a0842778cef104f54d7641487a4a6b720ec40e85aaa6b320a42ff4efd88923bf29abc5970cdd4d5613d9353803600b410a5167a2ce17fa9a8c09b012e11f42aa8524a69f1ae43ec534d8d724c829a5c67d26951c3e38782dea6970b7c350870f8e1e214a9a4c54b0b114d1e15e918aa68b026c04b847d0a454d0e01d807925d6095299fc67d05820b2c6cc82dea66f468495c533582520b2a999c67d05820c948ca5331a4ba1262997c29d03ea08b2996c3e1265716a45615329852e4c72993c05b01694c965708acd06fa2af28e1c6b30c1618548e153218c1608e442c928b06314c7e0fd81fd0cdd4c760f6822c881711241b283bf1336102a98cc5cb07794c568d88ef4a6270a3c0d79264a62319fc36c530f820e4c360da80e4a613041c980c1b701c9219e4338846a5f71794889908f0b96440a977d1290d3d4bb603784caa5d3164c2d852e1a5c20c3a973d237223d4b8634481b525c13bb677683b6a5cb3e3c0ac8f74a5c3077427686f50d5b0c2435652dd81fe3e3296bc443079e4b4e77c83bca5a300ec21280a082db043c0a8816ca59f017409952cd85320d12963c299056d37b66f68464a58b204c4214e1b8096386a961c099053e0392960c2a304554af639c812ca57704340898f76a403048c8dc4d899b121c526dbc067240105b60d28db70e9e05b2959c061006d4ac62a58346a55b167434a866ea55311442e183b8a493067c9248140a54f06ec14f8344a53b139427583aaa53346043da52978666447c8919190a51f02cc0cc528d838e15ea940c5910b5949f62bd881310dd49ee34592778de61aaa93ac4770f3949ce23b84aaa4cf19c49335271902a20b2936c0b304f90ece166864d0b610ea61d480210765499e37986cea4c7016c219925f86d60eaa92ec7f31085496e0e38588a4af11dc256513d8c0e44f292ac7ed103216ac3258498a4a711d427284aca4a311dc258524d86560c72923c3a10961490630588590f5e180291dc697099948d634b8300a4670e6c25952318dee1632917c2bb065a0b7a915c83b1052180a1b6c6690b7216dc030836d0755489623a84ac8ef71ebc3bd521d874216ea90cd20f242f1e8c8c086daa4271bdc367520f811e02448a451fb901e15e28fbc377095547c61cd85b6a3db166c01b51e98d9618ca8f2c6790d4147861cb843ca3af0a7c1a551d190921a828e5c84b0936190435051bd826212c28dbc59b0b3200da8d8c47d0a3d3b661598ed8a35f466437245118a5214428ccc6290c4e45fe8b7858aa2fb18a4072517ba5920d528bac4e50b1145be0ed81d901c945b634786e8a2cf20a441d515786460d528a9c6c30c7a1a828a5d2370d39452615e831e89eb13d43545145854244fe0f78246a27b024c0489114a25f48dc350512d8ff6449642586a0a22b164c301451188de1442375c68f0dd5401603487cb24c247bc932800d043d3c3e04a80ff01c93c2e00e8210867f0c5419f4f078e023bd41b5843c9e03017410a4effa4f21f1277ec36507aa3bee1dc8ef99b7a01ea430c06710c245940a14ef78086019c075809f018e48f438f4ef18ce60852777c04101e60f8403d4eed9b7a01e2774c11d0bed154e2a98ee788fa1472771c5c30c393b7623e85430a393b560778047085a028a3a2d25f0e8936ce1288db29da3062c6ff4ecf831a1b3a766c1b303b93b2e2d0866e9d8f06346ff4ec588d6064275ec54b0b093ace98183b69d5f024414592fa87e30244145831507e13a7e8f8821e88330b5c20c91f90439072e0e590b49d3b11d42554e998c4e) (ReplayFast.packedGroup 6 0x511e0f387529dbf511476f52599e523c641a44da1851249621a4cf290bba07ac1a48da10dee01b46cb8e829b4301b41a494471b421bdc741544786920f2c37b9446a893219c471544780da3674741ce830b19510e3429182869301bc1a4476180da510c3b041d782ae067c0eb54458052006433a8673075d510e06e807100da00a48a0808181021dca9b7c52926dd3ca60f585dd09ca3ca29c6d38d0db5414e82883cf20a550fe2548f28a85b193c16554119ec20f0c7b7540b879e0f5488650fb87b643ea2eec5dd11993f9e32182ca9e5f21248d093809e333c641f283e722053c6687d83e921fd07ae0f5806d06d33c647f383e71fd50d9e42487ed094107ae0f583cf28190b6e34484ed0dea460a0f5c06d285a3c6a0f4c1eb03d21c1216ac5cb0522499493083bf00260da41b3924305b60b5434e8705108d1776036856308ba17747978f1aa3b31f24930916324ca002c9484f2f8ac6236c2ee806d1e5e0c447a651a7878e3d72880c5930c0e16b2879c8ab0d42469c35186771152179ca054f2f8bba3cba7b6c5970b713d66334865d09913cbe22e88db00da3cbc7ac8f6c9e5f01b422e83c111b63cbc7ae83c71edd354e0478d529ed716442d54619851e47622eed43f08ba236c30c85dd21e644047b584dd09a226249e5c693281d44061e9910ca1e717741e088db1e5e43fc1e490f68bbb0f0446d806f07d20f841ea93cb1ed63cbc879900f09720554a0085dc9ed74404a08869320291866a1f845d0782510c30c83e907c23dac9e5d0fb11b63cbc80d90509ed70f841e088db00de4f2c797900f02aa3daa9e5c3e921f53dae45585e51151186646d8f5900de405c038908b220a236c031901b20b203c40aa88a9115621cc9e5867b108e214489088130af2149c44d8555115a469436b86191ed5510e22e83c907aa43dc1e983d5287e11741e088db1e5e4432a1fc45d281a50faa20d1a1059d50fe22e8fe68bbb22ac2f388a28bb3177432e85d8a87b067c7ba543b87924312809c3d521b93fe67a683e7219d3f2628c84330321385691e813a88bb38541ed83e508ba0f0446d806f10f63f2480d90131e5e403c0aa90509f9b19cc3674fc988ba385443d806f1f92406c7e64fc982b605547e44fcd80de3fe40a88fcca84f4f3c351524788ea491aa0ec6932801492633c86d69ed70b5c14792489c2b236c70a8f5989ba137c4554e1588ba01b406c80cb1c2a07747994e158782236c22e806d1eca13e40378f2508be3da41ec8f5b1e5e3c640a788ab112e179c1d088a288c302cc21e445d88ba117c23083cd079e01b446d83c107963dc41e18f611e5e3c84a0e8f2b01ba03640658f590dde07742b08f39029e38527acc8db283a01b41e683cb079e3dc41e18f6107823cac7978f21021a01c47a080dd01b218cc80d8f39033e053ca138e15051e15843718f589c2b0f341e7806d11b60f041e58f7107863d847978f211e56507406c80cb1c2a077479c4f2f895213e270ac19f09f6043470a92911e5e1cfc28c87cd286e3daaa08c68d282150e619591a4a86f0d942025203834a480aa1ac68f281d21d603182d7051e21d492454338f1a21229c9d3930d4550c606c80cb03ba3cdaa13c8731b6d508e8608f4c91b7506446d942309de13a4a13542f80da3d341e68f54a85b01b4a16542781b2032c0ee806d004a006409988c1284e3ce4795814f285b3c841e68f18a85721dca0b54298a5a15ea77dc015000e3bea795c06f00da3cac1e68f24a84f01bc1f383cf202e055482c4f3980da3ce41e68f32a8475064a1286a711b6508c06c80cb113e077422f863b112e13a406d80cb056e009400c8133251d5096379939ea84750642778892a843107c1d84f3780de01b479b50c1879e0f6c860541f8e26487c1db4eff9dfe0282a0ec06d1ee644141f38f669ee70f3c1e68f72a0af04ac25048b385ae22ca809c06f079e404c0aa90569c730aec71c4dfd9bfa0b22a0dd3830591260ea0d940f1305506e44f8893281e134444c501581ba036403790150ac1236e46d94198d121aa2a07c06f08ea13224c1c98309b213544b249839306137c4af501588fa13227e7cf5102ae3c8a79bcf1f1e6e3c5c037806d1f97053c7914f3780de3c7c0368f309e3f3c7c0aa815b1f8d3c7e7e581511fed236e27788db1e3d1db63b682249e53009400c813291b713a425c88db281e230278fc4e909de21ec80d8025003204cc78f901502a205547e74f1f80de01b47948f1f1e6d406e06c80cb03b94056037901b202a0f544604f1f829e3c7aa0bc0db01b201c4037834b05f950563dc8870a51f0c84947541392ca224c0e6893ca82301c431085dca0330f5480c540f90f6009400c88c7026604ac7f3940d87aa3fc246dc8c100e201b401480191ec63dbc79f83c70b8e3d7427488db28020ebaa05d4011145502637685f4a80f4ae44435049a6ce1b6a801c06f00da400c7a68155209121de3428876a80b1d4ca01c015077d500603890a29de31b3477853ff8e321f241e783b7001201e29fec2830ea51bee37d821ea32b06940d39194a7f7048c08c8192878b0d7c1e283b6a7f30a4410f53f7895604ca9fac4631c021f8a3bcc04f0ef138f602a8e3c9d331bbc74c51db8546476a9f9c0d1019e1b8c31753f188664fbe1b58414a7db043c0b753eb8d221b9a28bc5172371))))) (q (q (q (ReplayFast.packedGroup 6 0xfae44f806f09a622ac265853511b50b562e593f88047008c16a806f00da3cac79342d58c2e008c03783cf2031008e30b82d507920f3c1ea802321ed0b5630b802305a90d261b484f885ab01b443a41e98a5211bc24c402388ba0f0430b8023025201b416a81e902a20d2479a925320350d260148019075e5074038806d06920fac2e38f3e87d704ac4c2434980da3dba0f4c34903d213a47fc834903d21a9416a845d06ee133c037889909da227c46d852d0a6a133423684990fda203c2bf41e990e60b5422e83c106ee0d242678023021a185c0148019115615f41d784f911323ca43508849109e211c3f687cf1c4622b4359871f280222a41da85e507d600f40f481ad035651220f4c06325221cfc37e807100de423482d81e90b0211b4266471f915600a400c83c10afa0ebc7948349099e1a8442491a10cba3d042dc457d85aa11741a484cf0046043403784a30e3e227c879884910a21e84409857d0afe14d40d687370a4e133439f86970d1e489c44288ad02de221e41f888685ab11741bb8349099e008c08681290782053c0cf8f150ac63d1427c88ab21e6213c94887cf22c61c6416a92471146179c1f5803d01e201da16acf150046053c1a484cf1e8a43cc4288813109e1f3c4558563078213e4251819f08ba0ddc30b807100de225c29785790a6a113ca1784cd20a61a5c34788a9115a179435983eb05aa42327a2cf150ac6008c0a783c106ee0d242678ff900de00a400c86a511b614d42b484e9285e13341d788990b7211b424c87f50f2a3d0610094069e2b008c0a78349113e13b4011814f113e0f040cf83770692133c086861700520064455871f075e22649488747101a3ca478a86a1089e14f44248f398a5211bc7a24f298cee19eca0088a89e2b0d24011814f11561c7c44c8873033e11741bb84cf021a185c03886a11092213c42387ed0f9e448471188ad23221b5c3098451052617646db88a901e2170c1f54e2380de1a3c2a584cd277a11b444d852909311c7e38f80228b071b5c89186a088bb008c2c1814f08ba03e40cf8e229d8f07849fe45838b06185c1e683cf078251141a4806d1e723ca47638f148b07185c1a480230252160c929901b1e730f3c79c471f8252494a2c1c043078251141e7802901ba0274844914100320eac845841f01de02341e6844301b601c40368063004e3ce47a085830b021b3c7b981ad06420284123871f27363d1a845d01b1e7142261e08029003210e41d55055a58a15fa80bc2e30cdd404610885ba9c47074c0cf810d1c453d9e16892a69e8b1fb424c43498692185a789c12903213b5e37786ce8f6f204c3db4e978eb6074a6e1c19f1b37043494847398346074a39bc1ad2521185e30b8f191e25185e0118f130e6e1ce40388dc302a20434439901b0b023a5c1f39089215243f430b81ad1b353a5e0a8807100c6422c87f90ab220a0a0c07a8617035a3a5a6e1c06f1b851ce639c8f1900da1dbc06d901b0b061b3c19091849d8f3b1c80d47398782511476b47378e6e3c4c82a83e720b11cde789806f0e6e1ce40cf8dc3a0220f9c80b47399e26008c0ad807100de1ce48449011215204346e147399e26008c0ad80f100e20f9c22e81d30eb64a54855861721151cde39b845d1e260f9c1ed802302b603c401e81290782036c065802900323d14086819f03a61d6c15b8739251e04b424383ab21e911762b1845c9e8b01bc80b47379e26008c094806f202204340ad80f1007a0f0406d80cb0052006415b928f21fe0f84877807707561c5424387369b87370c30b4f338656512276bced707c23bca792c0db01960ada789c06d00463d347898f331e8a3d8c2b1806d00de3c940cf810d029e4a44925875b01f2074a7a2c06d00de3c940118f4d1e263ccc0cf810d029e4a44925875b1ec603e40e9845d8ade117279ec09103ce1bf2789d01b00da3cf47b2806f1e4a16047b381ad1e260c4279ec06d07c63d8a789c06d1ec616047b384450b0601c479e8d970ede0f0406d80630052006401384f3234e0eac367841f031a0c847898247011a010c07780a11e8a4e6c38f51cf8cd212c21b4c4750961008e1b48023234f01b443a8f5b1ec60f647b4487590ea5042829c07120a31a4c2ed4875879a469a011c02307c20f6c43a90fea01f0b5c4264fe58d261332238c68f115907ae12d80a2804721d40118369281607ac7f28ed721de0f9c82984711da24142238d0ef088a01bc807815508e1414e877806f201e406c829856f02aa227a790c84f0d4521d61b483c9079e0f5487b4471835a133c2b184ed09ca22ac44c86a310921fb424e847108de4a4429e880d0e8d0b5603180f102aa21cc455887505aa22b21b4d40b004a00648e783689e371fb424e43699e420da4a06806d1e353c861b4806d079e0f34790436980da50fc1b44467883e119aa1fd43f2815512e11c9116a85f01bc809c6690cba13327fcc06d1ff250bc8098f4ea85f3fe41e7942e9ff343240368ff8a81707ac29a92eca4b31a7c87dd1a3059543e6079828321e317cc6db8713000a01da16ac2d5106d3ca606e80db0052450476fd20700e90d2603685dd22e60d241e58f6e87bf0f7c87883e921e90f7e1ef90fa9d070f241ea83d321f117761e9940a869301b48b98f7083d70f040f585dd1e520d2401186f724b20f241e98edf1d05) (q (ReplayFast.packedGroup 6 0x54b634a8302aa57163ca94c2010b71549e33585b6a6af1a5c9ab5525840e50cea19911eaa471a8442488192342387c24b82ceaa43071c1ad551f8d0a1b929eac61327a9547634185e1255d545e8089516aa37184c319551989ee1aa2a7bc67b29ed545ea818416aa2b0aa431b551389a644baa88c2072a1f0aec164550d907620a4687550b8de618caa84cf6d0bb218dc78c8ddaaa0f08047b65505840e0b3a5b0c60716c1404601a80212021540e07180d12a05343e2ca86150bf92e36154863a96cb2e34307860d16c92e365c686111a1d2d86305860916c1540e15b94f8a0230dcc1b59010aa030aa413a54ff89a64fd69df93f49a0f18243038d06a9fb18243038d10a9f70dcc2d054f988ae18e23eec45f0fb953de2f0869e893f1e4c3ca87f30d86191c24f54f58c1a1172a44c6092911497692e84a0a9e70fbc02a83f6a9e3115c31754ef80462592a76c6b50b26181c8ae85aca8670aeca1954eb8d6a164c30393d4a9d3165c349866ea7374e6c26554df8d76537aa73c5e516015396a4286a0a9c704bc01b51a3a3461a8aa70c4dd09c2288aa6fc68f0cdd53760198ef4a37b0e8c8de51f7899e47da8b6c6ef22d9536e1929468a9b31bb49ff54d7804625baa6ac02312d9534e011893ca9a30cb4a34496b804625aaa67c0e1029953360188033049a038c77a54a581be0384a52536da3724db2a65c1bb06951ede3db835aa293059c8a454c98066008409954c7872e1182a62c12b0595530e97a86a0a983130ca5fc669109d44563039114a97b0c4472754bb8d020cb436c54b98252059c0cb54b786e63bd2a5ac6f70c6552ce34984c2a9631a4c2ef54958d6a165433d883d292946368c68e42a68f1ae49a354618d6a165433f9460a95f0cac47191871c8552b636d91a311c552ae22b82a1294952a677a94a786e60dac2db41fd83fa07bc2dc52c58c264b12a52c24d006a3bd2896c67909a644b49d85465a8ca21b2a51c4d309ae335aa50c6690cba130aa4fd18f0db152761cb93b4a7eb1a8442491a10fda4fd2a4dc64f09355266a1986a2a92f1acca2c549590921a7a9fcc67927f220b2a49c8490d453f9e3ec8801109246047f3869ea923115ca47d3e51de9523692e849ea917460416754898b2a48aaa43c14d09995216a208848a76311bc9d85483890219ba2eec4f909850f8e2ee83e2a90312040a4923aa8ff0524a3ec481024d51ee94c835aa8f3008410a4de38dee162a1abcde306ad51de06f81dca8eb45248c692b8a8c35184302486790ce1a82302c5950c2a1812a39c0db006d51c6030843ca8df0e6421e546d8f2a0b2aa35d1250f693cbe797911ea8d345ec88f5467872e0fcaa32c84b11c5518e8c082caa8c3206c416545f83620392a2ec3a50879516e10082cea8b31f6442488e2a8af171c794522b8d6a48aaa2ac32b10814ede35987d910924edaa29c4d109a63382a28c4d109a633aaa27d22104f950b6424869ca82312849b382ce92bf008c4af53ff8d0a1ba262bc0fb23bd3146628861518ad4b6696c86d8a7cf1ad430393e6a7eb50b424d53e78b2648aa9e3c6b326e319e48975349a46e1a8a98cc30b1d693c4e0e38f12a62703d49fa47d5889a1f5294bc681252d3abe0d38eae87e3069c1f84f4581ea3d12987c457262911762f0845ca5d303d49ff47dd86fa1f7296bc0fb05614a4e03493128a7703c429d4f3d81ea4b5a430c1ad10c10cfe145833e9dc711447714419851e1062766c1071d99260e267898283d701140f54e8380d23cf21efce8307bd4a1e2949370a47f06a49f352078cea4f1a8edc451263138fe0778e3e9e2b0a649874e8b8de24d22714c0ef1d15300e1458c0290d303e44344335826a0cd2432c0f710c9217601d885c9c4306f478a4e1f8c0e4ba2709c1bf23b5383e19688349ba7070c6e940c780ce031a12ac0e904a91dce04780931c42387c0488e1325ee383c7558e290cc6196ca084761804e036c126802501b246ec91f806f00da1cec39981130ede00a435e80dd1dea1dcc224876100e21d2c14186bb034a01d4903928725260d3a28bc1bd0a2d091614f8244a8871bb4a21538b8c224e2a9d2c6b927494f3637793cca3131bb48c4544d81c6105aa22c5cb0df550fe2738e9ca83b116415080e4a823172c2ef88dca81b1acc41d540b8d7220eaa03c20704bd4ff62788584a7f3212c34f53e383da08aa9e7c54327b94e6e9d98720a58b0c8c9f55247852e08c28e4c031003a0852770cee10006003c77651a783da08ba77dc00f076d088677d8220a2e719ac2ed510581e61bea87ec66d060543ce02992a2a1530d7c1dd46fb9df61bea846c45903861b8c2b0508b83ce4f8a844c68f08fa1554261501b8aaa46c280cc6f10dd13fe686b90e90bf242627b9c1070b0d3c6634a85970ba917762ee917287c717747b783e31ee117762ee8f189e8f0e041bf8aba8a2f049428b4f4587ca15dc2344f4183c20a3c10e4f3f88ee147a79ac66f1b523cae2cf80369e5319e48e486d691bf07d446f4f27809a0f642d483869e2b115428c85609c47047494f4985820e077415b889f8642484a43ac02106d64fda439c11505ce0532427c6930ba91f3e0df834c8e3f0a5c11646a587ae10b402380ef08860d7c1e287c524c21efc3f1838509aa118a30bd261076d15f630685aa88bb19ec2c893cf0d3d) (ReplayFast.packedGroup 6 0x340e69385311a0559a629a8de2accf0e041bf8cb0a35f1bc48d756658a6e15eab2fc2bb2cbe4b9ab31c129095959861c78374a99f5814a67565f899e597c25655b38d6a14acad9565f8252462aac8d5910b595976349866f1e571674795565b872a10d2b2cc4db1385594e3079652acaf1f9c3af48678cf2219ab2acf210b5947de2968adc9bfb081c3078dfd08da081c33e82bb05921e443ca881d10a616c48fb86a0a837506c70f5653840e2004b14c81523020b3c16481290c9a58a42585651899e4892b27c4e72449593630786071731592e96a8462ac93134c29695e10fb255242d49492ac8f03ec23256458dde1ba2b21c2072bc1590637786210c6558fe37786e69e432074790563d8dde4faab1dc5e115f1474633e91d0ac73181c5be5523aa461244249952e96e3183c3038b709b8f371c40b56378de658b26fec2bb1bf9551eaa38d32ac6b2b442958aeaac6702bc0cc54c58576531253bc20714ed34a629685271a5158c60b38192ac5f13a4912527da4fa4642b16c68909d2460ab15c4d50256526e400918b0fde526a357c4ef0d5d58a61bb85b0ac4f14b4aae56259c1e463ca8756238c2a2d0aa45c5930bfd097e103948b04bd457635a915cac4314b42938cbaac3f4cd441e5375840e506c9ba53599076164c9ac561da32e586e94c82caac33178c9405617a70616c2b0ac3ff085d584e0e689da96cb2d845b256118326065402bc0570265583e15293e8ac1b16dc0308210ac171a8489186d8ac13137c66256078de617d2b02c4550e01580e23f866e89fb13f49fc560186f6117c2689193a32607a23fdc7fb0fde07a2affc32329b14da602d8196a50f04ac9b49286abfb0dec99855fba75a16daafcc061238b47141d555f78d661ad46bc55f588fa19baaf9c455082d57c60959286abdf189c31955ed909e0a94115477583c61bfc3ba92e2abd7568c9e355e989b6551267ec5350dd133c667e8cf0abcf11bc1ff95e589a20dec22f8499085e1f6c3f8470d8cfa1c3258ccb190c22182458e4b1997be182c58c470d8e1a07a2408c8110d412d6e5ad86110c122dc25adccf70c162d6aaf1c193032e03fc05a512796b217945cb4d1f88de449a679c01f006a0eaa678ccf30a5e149c6784cf399e614ac68f4f399e72568a9abc67326ad44b61ff912cab3f1ad4acf55e1a2a61e5416486490c8644baad1d5a30c12182c5ae4b5fabc218243058b5eabc334243088b84abbf2b8c2f28abcabbb14dc59e4893a862224aae9d5d3147d576e26984d709b62882aecc49922371fd43f9879510a2446aaebc59b0421575602e8196a8bb02bca2e55d389aa136466c55d19a6613746634bf797ee13445ea55cf857619f416e55cd8a5a14a46a44c8b9916320aae5cd4908de34c2645c4dd18d129462968529191528fe5288a2909a228faae4c60b225d224e0118892ab8f19e433e867b1801571638095c388aa115ca8f55c181b21584a1755bf8192034c0ee9364ab7b025c04a8196a99f1c04a6784ccab77064c0cb80ff03b956e619186e8a2a7214c8a955b7852a091aadac52b16bd1d661ba8036825b04b43ac81d2ab6721643fb9126ab6319cc76b55af874256b61b58416ab5719e49c753c99b164f225b4d5ab0c12182c5b455ab9736184468d55a989c2137451555a78a5e4f1aad2d5a50c12182c5b355a59732184468c55a396fa1844680533588da193c99a558b88ea562aa2dc12928b513f62f288e3292e211c89084fd2a954cd699a84b0ab4307cc108548ba9161df2acfc6b30d6e355aaa4c6b72a9156762cb85baab3711745c9559986d6106aa8fc6ed2a3d565e0948368a8c7518c31e8649271d565633d914aab27238c895d12b109219343c655918c86506aa42d4850d45563e297852719fd56361038a6cab1713a42555589852e18d2ac3d5870a56149c68555879a9214bc68155858d2a167c3375583840e29d2ac0c0af074610f2682d5810a4e14bc68255819a1a14ac6a5557faafe31dc2958c8aaaff149c2978c74aafb179c553557b840e29aaab7c60b16f10b368c08815059a55bc2d8557986ee4bbaabbd1290d3955d602f83aca7f317949fc8d0eaae704a49c05463a25e20043219462aae319ec6b24d178cf219ec68b552faa5e387a79ac6931e6955063039540aa6b038ca9a556f86ee04a4258556da70a0b3aab5c4570c6d3b1e07b8ec6aad30cb4ab485730aca0d54a0a8834aad30cb488f94d1108e15a48908834aacf35842978d12aacb018402e84b0aac7189411551eb8c2a343c8f59310aac334a42958cfaaabf18243038cf4aabb2dac2938b6caab71c2c34f55598c4a45ba977c60725de4f02a90c2a92a41555e30787d8a72f4e5c40f5555840e298aaa9c5290a6233fa8aed15d2781126e095849aa2331e5488c55518c1a0e04998554f8a5214c4682554d8cf644baaa5c6150cfe1b5aaa4c46f2661474615d883d23a149561c0925499fb14a4298852d19f9551e294852d1a95551609593f4aa87133c1fb55418c162d02a78d2f929e154fe22b8632aa7b198433585d4aa774da42505539904a1f2aa9bc6370bb2167c5f7553581a20adc31b481b8d6a17f441688292302206c41d848d059554ce2679442a56b164433d92b48d070aec3418704a3db16f42dc83a523d954c63099514aa5f4e0c16752f9a5f218ea985d30b0c75))) (q (ReplayFast.packedGroup 6 0x12dc3374423a7f6108c9dc96cb173218545ca53b9ac462d12211c6b31e522e645b38b950f762e1cad285950cfe108c9dc53fb966a2e245ce8b9716d21ae4b5f9594a223194433c85830d3a216c42487ed21ce43e6595832b167d439eb13853709322daa328cb99172a2ccc5c38b730b2a19fc15e96270ca13ffe06780d10c5d3d4e59a8b9d17362e5c15e949498035a4451f445b970e14dc5bf416b88b609bc0b592632ad656ba23dd11321da1b5488841cb858a00da0b5c45b04d616d4137820d0642016c04a867302d60e4c0e5847b223a457c218c0db063b18bc31b41cbac16016c3bc8095062210740e596c1095a036406e92ed030609020e5c31100b61de426784a91126147418882010ef2025431b861318023f747a990cd006e52041a396c3086205fc08e831d1ffe072c048844b21b640047eb90771e92411c03381ad029e43e286dc32d06662a42218c1932b765a8c21850cd804623027eec2a5045930061008779012a535c01b9481068e469c7a98fdd180250cc5894fdd9eaa435c84c90a7217a0194079809308960a040d791de9ea7420c86690db21ce3d4cb6f8fdc9127107404a84b921be19bc0bf93fb112600da0b5c6730642116c137960b04d602cc1b6816aac171bdc9098635236b46d403a416b86ee13e43bc863707c6184c0b58a3f197b582450e84e11979582626d84d31441429633c960a90df1164120843181be18ba0b5c2010ef2027443784310a6a4ecc1a391a70616420484b8f5121c6429486590b9012206bc0b544318d66160c3dd843119b121be6638cdb19da33bc65c852d0c1257823ddc6d70dba19fc62f832b194d10c6435886f23421eec40996090a5e108c2bc843108be5a863048cea8b0719e42c1569780d243e2b04d2b91869108e4378813224214bc2bc842310b1305e60b9697195d4496320849888b702cc02d809508b6498c1b595af0836037422a84770a3e05e401b8fe18b3616e222dc3210ef219cc22d92131eaf0c4420e4ba388ee148c0c1925688b7582415996d90726016c89280a9012a11d47ab8ba30b7219742cd942f006e116c266814701c93d5e2dc865d0b36503cb604ba38a6a5b6423a960905660e4c02d80b3224a1de404a84cf095212ec25c83110b7219ac2cd822d06060d1cb708f571fc25a84b698ba32d5d5a86859906b216e3f5c7a485c300923cf25d1c6790d42211c42891211026383c8d2832b13ca2e8c5d48ba12ba7073429795d2a1bf5a84add4fe1a9ae00dc09381792b3e341460081cb1626571c89785f116213d5e84390d11eae437c7f096df8b8e5b7ab70d085219e3d548748fdf21ba172cb6fc03d1e7958268928636978b30541998bc4aba7117c2bf4a3faba628fcb048d30a37f326c30a8c98993f46fc63f9249057a305263fc2bd2d99305e6578c1718fe327c65686b90a5e5b76304912eadb706fc1a556cb91c63ca4a2488510656204c3b38c510a5e5b2c2bc56d980b602ccb6bc3ab0b3216e2b6acf2928925b4eb6883332d995b465e18615178146fe35996cf195632746538c7d2a9614bc30491bead9f238c79488490f420c7cb66cc130c2a30425d7c8e32892211c195832d22422ebcaa58bac98a3314462956cb8d6619e4a24832b22961d9c22f860918491d9e3b38c32ad93318c30a8c5ead7f14b42978cfaabcf1824af35125864219cc89282750c6216e433186cea24b0a840fec1fd049921b655189b709c22a6a18ec48102ce0474b5f84cd0cee2e9c18e886d224a2a8ab63d3ad2d8b1a5c24082c50cdd2e9e36c8ba70dad5b0e54185371509403e8278f55201642f4853900f21095b0688e8037025e12b2b5fd47515215af62688c26ad77577cb4e96b789ae134c60f569999e25a6464e511b9626577c88d96a983d22bd21b3c6a106ce577aae8d6b72d5257426c2d08d0ac207046c256b9ad7230fa5d3d4bb06562ea429b8ba6ad7330d41bd8c26a5b34ae46204bf7816610e218ec32b25b20c725f3cbf717cd2e962698ba49917322c6388c8709a23272645cc8b09ae134c63656b799de35042688d6aad53135c2698cdaad335aa4b4c56b586560c62b59c32514153b860358ee0ad63017c0994bb998120ccc5dc56af865a0cac5d856ad829648eab55cc3f189630d462a9601184d5aa6649853719391e6e3cd886cad4f4ae454856a58232046c33756a381a203840ee56a1836e064ab4fd1b9032130066028bd70bca30021bac47f06e95a7695c832b23195a6e0ee81909767543c5d9569998fa324c643960118e15a5e33d8ca8ad2b45bc07280a927b55196242851ea49351949245561815209e2aa7d54f2ac15a4e33c92ef0922525aab6c2072ad9103621c8f07081a4562b48d69109ae136c4ea5691969a138c4eb568fad1e135c26d8a26ad1f330c2718a3c9bfb19f46fe527586fe45723ced2750f395a362648e8109855a2e1fb94f322994eee2c993ba8f3b0e543ce84b308f210f421a818922b2161aac9c2072b2523de01188f6ad1308d41fd8602ad0f0c4418156858b0a16342a7916ead07164c2fe568185320d32b3fc4eb07dd59f635986b51a7d59ee1968352acf30ddc22e470b8e16447ab3bc54b279959d618486aaace7081c5345367a6ce07a275ec6f11d7959c627b9230aa331a2ca8c566fa4f20292b36d4150db159ae34395189a07340c294852b19f1) (q (ReplayFast.packedGroup 6 0x33c4b4c867907c6108c8a5896b8c222aa24afd5dd167d20fe694959f16d24d24589460186560d522fec8e3175e212429a87a10a3a147c1fd81670bfa5b4441f96cc8bfb238c424882b0c022c846088c130b2a182c2fe460191c62124415937b16322f0c3008b1692b70c544db46518c164fe22eec16b0ce60c842ee92130cc616da2eed0f90b3619743348d99015a02cc0b580950ca2133c2ee908f1c72405401b45dd8b3602b405985dc8ca343e42cd8d99015a02cc04a8651211e00dca6b896b12be008ca6a895b29de182429693c68863457c21880369ecb0f1c7b24651816643e46cc859b015a05ac2eed3b5012a442c137841b0cba198c334911b0bba194431b511ba2be570401b510b82d616f287cc16b0b6d439e85c90e1a1c21b54872508f890a05e471c9051abe6148a71cc51d0a3e105c0bc915e9b3305ac6acc5990b6d355ea878d99245d05de0bb851e980344445324bc589f24eca5d1d1e50b062144409857b15f2185457d496d95922bf422f8ad887c72abc29b8aac82d705ac7b683e30dee355c137863a87c7016c1f1824f02d63db42cb8965842207b48284961990e30fc69e84a384725a721f1c16b1eda016c04a867309460f8c4b083a107264c9c06580cd01a20404b60863b006207c436286cb2b5e2e8c8dc95e3094e3cd24b0c4a307c605ac7b6805b0ce6084401a83ab0156259415b896092cb3db40f685970c4a52c24b0c20106ee18dc31d86130d8a2584236847d12ca29d460086790d42160c42488470fda448487390f90db125965ce8b752ba234a4aec496180b608440f88031004e025479a43e382d63db402d8779012a02cc106826f0c6e188c5e283932d8256bca0094d712d62e8c1f1865f0d2a1acc4b0895b12ca25b448885270c12597a5e2c16b1eda09bc059820d0c761b142cb805b012a19cc1d5917906da00a4449c6931e6a13242ed82f5058d128e0b58f6d00b6025433984f90742128c44993270196040431d86c5042200c40f88f34912713e425184a9072605ac7b6805b04de18dc31195af11252e9e34a81cb0cdd224e7b68597041a02a41908779012a19cc3128623174e535401b80e50622051c4498fe497675abc5e24ba79eda09bc31d86c50c26165c10684cf040219cc04a90530d2600dc33782c50faa2e9c8f2884923425a9a3eac7d510924cdc8d08bb28fab447c547416b82d6093c3ea86f71aaf18ec97c92f297cf0cac5d04ba78cf21a842c188470a6a44847738ba68fab05ac12787d507424c9c0808fff0c6d21be01e80788fab05ac127805b0ef2498c43782a9020202d415b841f0722036c06f80e304fe0a5414d8297053202046ab820109f21de41f1926300b61f5464595d1211e5b3cb578e3917cd1f5618887d49aaf02542dc91ed0cd2197427c85dd1eb2047412047d5a1ca438c84b90cb21aa0d942e185f90fa921be0b5824f0c6e016c9318fff016a0e443bc89211aae21bc1008d59099e0f8c8478cd9198a551c2969450a11f322cb7095df2d76528c2698239183d3566127805b042207b47ff80b5083e184c93183770ef213e41f18d5919b233ac6628c7119ce5b4c6134d598d661de433c85830d4214d442488470fda448436c81af1ab2577c0f4908f0fb21264305846d0a3a333a847c52d158135668858f71221a423c857809308820194079828f0e0d355e127805b24c63ffc05a8391236a0ddc3bc86732ba221bc10082111aae35641f18d79998e33b46748cdb0a5a1ad4305954d19dd35668938ee69aaf574488d8d5690df46d404a886e9aaf57446948d790c82355c6a0846f1ab1355eacf86a3225e212430587ed1a7e07a46ab50dba1b64d0453d4baf975e5b52b70d6e119155af623b851ca8a31344a2891c319cd551e645832b2a8e5af462a56e18cf2238c42491a12d6e0caca5792b904a2556ab5bd6b715be137460d56c3a662182c5875547990e0cac61f4d79ab3e34a4aa38d792d863502aa3c6a32dc22122694cd292a8d5b863f684990fb2182c69f56df8386132ab6ccaf303d22b9a49ec0cf019a0d2a490c95f29ae008c49e892112d225944b596d38a5a0cac8e156cf812a1a5c188941703960bfab61c60b266115e647192492d9621248df96cf23420b2412c93b70a5e2aa228bc6a310a2204c57f96bf0af2117c56d416b80b61de4339816b0a2e040405a82b708660e8414d8297010247a490996c2a223444453a56c38ef2299427c83e2ac470f341f38f4ca24f12d425c81f2a01f1a5ca41451782d618dc31d86c50a2e498c21993d90b724c9c06780cd069603fc02d8211006207c40f6877914ea481c185814d201e2994888c5e514e13d4e8938b9c8a2f05ac47b863b0dee1b1431b805b0ef202547ff80b507420e4428b8f530402444426793b907c62d442698b4ca223297ca198a749ea718dc31d86f70d8a21be2dc91ed0cd219742ee865190de11640de81790ac1145e47b861300b60ddc33996230b72080410881f10a2e3b9c34b959f0cde11b46008f532236194433c95df0d42160c42487ed21ce07a45bb4f53ab3e44447a9451790de145c34b81f2ac47016c04a86690cd619742cc859b006e3f742ee886f08b205e46c24f339e66160ab05d5c7225d072e16181caa33f52048cf9206ab2b0b9c33753b996ae2e1c2688b729e674ee479993fb965e18545984b95897a) (ReplayFast.packedGroup 6 0x390a41bc6932905206e29a91fa8f7706d449e81dc86cf0d9c58987bb06ce57dca6a816b0ce6206c9da8f6d06ee0e941008f0b03e208444b0802d108220dc47b484196662e1c5a3832b057a210429694110a2e1e3a40dc7bb06ce57dc0b58a7518be16f421d820107f6206a62fd5f706ee2bf455b8ae70a5a5b0c3278d0c9037258440d89650a5a2c3c305885910021ebc8c08d0f2572317a6aad2b90a5a456a686caa3161e2dfe195934c92cb31542518d66903732ac6538c150c160af433f85950c2a206a47bc9612b9a5b0c237914b19251eee1b38b1306ce57dcad28921100246043ec886b1aaa23dc1b689650b7a08045bf851d0a6a1eec95c96c896ff2484b4c95c1229647f41958b7e92cb0db447b83672b4a57dc49087d910d635540b583772bf216e42cc83ab00be259428e85350f76184c6864d318d960662686d5a512421f6440791e915fa4a340cc4965abee569449088010fde5b62490c9211a6214bc67c49218a5a14c468548f7a022106cae595f3280241c228bc1671e2510be22f852d2bca10bc3238d8a88b75afc69985311a190f8e04d8f2886cf0f8c0b5836708b6355421c8f6d1aaa4ed41d28211005a07c478594d711ed116e1b3851707c60d9c0b586a3109246847d584f908b50d9e1b393b51eda165c6aa83a512c923de3399067106f1af4490436787c636641b38ee707c60d9c41b91e5109220ac1fd847b08fa2f1447b91e5108e448485294bb268141c61b6851d2ad6572a41bc3e3106e366629a858311ef184c31b483786ce3b9c1b393c5273a23dc1f1816b202241c48f6937b106e11f45e2830b274520de1b393c511ee4e74808907123da07c410091e5109246841f1816b1b3210f435e86730b6a18dc30988370a422c52838d01121ce108a1b3c67907c605ac833843906cd3f0e365863488b742bc7e1825b04a641c49bd90a086cf0f8c0b5863b19e21b2c22d836701be038418e436786ce16f42db8f0b0b3646e4aea821086cf0ddc8bc936d06cd419e808956b1de9418e2968ae89f5f1af4a324fa19f4242447d7825720cd3eae59a8b750db604ac4f14fa19f42094412d8faa9f433e841299062962b0cb41958b14a4930cac18d51bfa4922caa328cab5156619445535191952a14c454b50e781c603841a584572be613e418890e69ea74ae45524d99a5722c82630ca9b1526117c54a4ba38192035415b4423882e166492f43e3a80205ac33983e308464ed47b68391074a3c2c0f88211004e00b45d1843888470f8c0b584391b32108c3508c178cf62c32211cd992802404477a88f72946108c1f182a902d6212442991a10f720d6c0e38c1704024ca495c8c61185213e497d4d99a802404477a88f72946108c1f182a902d6479442987b906b6071c60b820123ca21248d091e9033204a41674d7986220bfa60bc09b23da05e48f4819488470f8c0b594d3084610e47b693b5074a084401681f11e160e44a00867317473bd48a0892188fa3cd2211cab907c605ac21c92090846210e08381dc88f740546cc8ab5156608e43024423a94653bc8f491e5109246840b58199032a04a471095d909f211ea1f1d40124120aa40b58d552b96528c1f1836d23d2108c0e3884316d20d6c3da87b91096454c35096bf2ae1210e97a91e4884706540cc8117025246e428e85351086108c28bcf531af2179458644238846145c6bc48438d66479433c96cb0b06211caef912123220cac3b393fb18a2184442143e39aaa528ca0095cb241205ac60b91e510a2204c1b691e92bba071c1f1851d0a4614d40b38583124246fca1495de87c7305c67883e31745577660b91e5109246840ca819902ce045c09491b90a3a14d449095d98db64052a32c1cb0a414f160bc94648a4311f49e2424184821482ae5d011082d50060719400a64308e418c4d63aba235d49908d629aab4ed4afc8f6c96330154043483f9c42064222dc83f1632116c19595c12d961b546aa55c1ab4a30fcb5c95491895482606f9208a9df24f496354a39ffe39e2a30c611278d500606882b6a7f3404477a4e3f808e38fa9bdc1ef049535566aa8d6283e319ac0f8960ca6cf06e408e814ca54b06ec8dc4f0b80623c2a8afc0610b6d1d863b081950332025c6028117254a017c03a8f2986d600da6bad5db2bbd358e5af94969aab3ca429b95a3292d116e22d8b5f276e359c62a8d63170d116eacf915f08b62dfc6aa4d63ab96342c6b18d4904720af46ba532189a62d6ca4b515fa89214dcaf54d559896457c6aa52f3940a449e2698a009aeb0ffca304b7fab4a116c29b96ab1af6190c33f93211ae9116e5b38b7f16e6116c8935249a7f62ca429b9248a45f2d7c9e351fd9a62342c66c8d4918aa0dec9b392b8980b00d401886bd237247f407085dda28201d2218c371082905ae0b585bd180a09bc10680590bba05ac9da80950b6e19a42cc84b1025e10c2602c0591809457e15e9320a2972dfc62584a31aa9449eb008b568f1f1e3c164511b96fa18545bd511186a60944a57510b8a86378a87cc2a30459327e153862e924331fc21148f7924223da63fcc9f0af232ac11c8c148af3160c63f8578a02b30442f28c069b33444459b4c1382ea064c0d981268bbb442c02c85dd180b05ac108859b0b6d25864b08b7297871a049174baf98ce0c94602483faba220fa58ccc8b2b3e)))) (q (q (ReplayFast.packedGroup 6 0x4ec20ecc31d276a07647b680610ce63c2c10881f1004e00b42bc8c0083b30c749da8f6d0b2e09640b5867300c2080426795f9042207b40ec95d10b12258456484d115f9076637b84fd0b1a18ec97c86c703b226122c4cc8b2ba252c433c96b70c26145e195949f257113f637b92130d7a10342c2431d8a2e535418e86f704b2133c47b8517162619cc18e86f704b2133c2c4851709f923de9bb858d0b0a076c0ec91548a2f19cc18e86f704b2133c0b58517087a10e42c683912a0607648a092f9130a18ea28bc67304b2133c18e851711ee1bdc5a1425d847209724b2c53524b60d5247bd2130af2199425545898d7a484c2a1858910d9145e28b831d0ce61bdc2db86631686484a2c4c1810b1121b62a191b08a2f57e412c816b2d220c442dc859b04960d9caef84db09ae26ea1b3d06d1f7e095c84c431d84b2145c18e8259099e17f40b58259063a28fc26783670bfb0e8474e431d84b20c7428bcb132b522bfa18ec259099e05ac18e851724e6322c1b393b910da2bf228bc5170bf921b6490954711ee514461f4517863a09640b5836726c611dc1c983a71b16148c0b38517099e260a28bc5b90402145ca2a886c8a2f2abc26e84e114190d9e6458d7511c6212442987a10f72145cb5b431d84b2133c18e8e9d06cd0c7618e86cb16850c7612c816b06ce0e9c1c984cf12ca025c18e89838cba166c4c196c092cb133c0ca8197094e5a8c9cd85610382458218ec5b91e1646e406f80e124120c722bccb191ead0d9e6458cf11ac615e453a425982d60d9c37b825926ee10e431d92f92a063c948b7910b1e0d096612c8f6d276a01842cb867306ce05acafc8f0b042207c4013802d03da25943638c0098a33c7c7988fcb1e2d300623a8f3492cb484c32d92df0ec255642eb42598ce60d9c37b816b04b210f421c83912a063c1c8a092130a8625925a1cb3b23d125966f18181262909661b38259182e2da437b951716263b744b24b3ba94618ea4b2cadb12ca14ac57a44fdab4a13f453a425986ce1bdca8b82592b4a29d476e84fc8ca34f4c2ff44fd89fa2a8c1958ad916162c3c57983ff23d513f63598cab194e305463e8c93047218541ff852b248109661b386f72a2e09640b584fd1dba479442987b918ca19445548aad07fe2ad227ed1e510a61ee442487a118023ccc29a96bd1676145c5988b29164a2cbc27e8b2296772cdc5a18b3d168a2ce427ec60909f909661b386f704b2545c76e48f7857a2b9c56c85311a19096612c83670dee05ac47b8c5118fd23de33c86a110a61ee459d88f718cb3eac19590a50ffe0d4a47bc96b11ee4f1a59dc6790d42214c3dc88490f423004632851716762cdc1bd8b3898cb2c9c592837b1645096612c8a7518a3340c55b8d992b8109661b386f702d6545c12c8edd0cf21a8442487ed2bbe07a4ad193c70a622b3a12cc6f72a2e3b7412c447b857a492212cc6790d42214c3dc88492342319423d825918a24642632c6790d42214c3dc88490fda1e846328d050a2f52b415e86010a2e4922682cb2703d22ca263fcb7316ce0dec5ab4c65967607a459e4c518656444495c4b9984a20d4a12cd3b70c22479442491a1152a4ae412c94ae88f711ec47bcaab0a622aa223dc96b276d0d9e1b38b99276a11eca6b8f6d04020e9c1d086731e1607c4108802d11ee2c4c5b48d052bc12e6623d836702d6314421e8b1316d22e6423b84b10b6e16f409895d698a311ec1b394d716260e845b483a7072619cc5cc86bd26c611dc6c5852302f200dc2cd85b9040207cc33b86a1109246847a94c178d721ad46324b99ab3e34144b2cc17225d206e35c937888f70d9c339847b276a3db41bb83a1074e080478581f10422009c016881b11ef1af423b8f3490371acc40d8ab72296561c5cc8c5111ee25925ccd5a5170e2d5c5cc8b671666502c22f83ff1cbd206e35991e50cf221248d0881b2572317c8978c2d9656310c2958c2c98bf18443058c329657149c2978c2a9037479442491a125722cc45928b2b0c12569a23dc36702d611ec3b3c3a1087911ee23d85fd94ea2adc57e88f7154515e6ac38d99154511ee2bc836723ca211c890881b1e2611ec2fe96bd0a6a160c8d2832b0d661d9a2fecc5f2b9511ee789857906ce206c23b84b1026204bc09493630d7a47948668849105631fc1fd90112be611ec01b85fd0b36467a63fc47723ca21248d096bd0a4614d40b395d918fd3c4e2bc8367103611dc2588131025e04a49b190cd18023ccc29a96bd202200dc2cd85bb0402521240dd1e51092468440d8fab0b7a257e10092b890373004794895f1e6515e6359836706ee15e453a95a5156e3c4c40d8afd11ef36642978ad89037309c62a8c3508be23dc29783fb0fb2206cb5e4f138d66561c6288d99857a3432628cc6318aa30d462583ff11ed15e61b383a707261acc8f28847224243346cc8f1326c611dcb5e85230a6a059c0bc8583234a00dc2cd85792d960cac60087678ece3144308852f26e115e68f288492342298c2bc90152a524ae2789d1e510a61ee442487a123423c4c7948fab06560d4c838d2b920cf09447214fab95422a7c5498a990c1613f2794cc011e6646fc19590a5223614dcada922e9e2755fc531896b278d36661b38d8bab5e317e22b95348dbb184c29a86dc91ef309c61a845f0c2214bc9e44841846a) (q (ReplayFast.packedGroup 6 0x201629e816f244e2012793d11d09553b9e24084c89d5745642614d5780c20f8a67ec5551dcd26a6a2184cf0fb24e643d985352bfe0d524aac6811aad253e2e585c5219d24661419104922753f46b786318c1a34621b0c361009a1c0a0e2c0650389099675594ab04ca195c28f42658c620a8412482650d9d236e0fb822e84ef026404a82771161234e2108f26916711241b283b6914706b40a1488fa5d21eca443d08105ae42e243cc32319f9169e079807a8ae716ec45144718a5e183489740dd8a5a53fa031c689119a018c06e84e1111e1a3c466806301ba1384267865d0d2e4bb429a88ad110a0cb470788710f7211c42b9835488e30cb4b12944910be08042d385b911a5037646680dd08e20734455457fa31e1b6a238c0dd0d1e26bc23885350d2e246449b8e0f282a1802031c06301ba15fc46d80db01b211c425c86970d1e24644d7834d065a0c2c85c457f80c614d434484718d2e1a4c34792ed29aa26a42738fd481bb1a244aa4063804a006434c894f0a6a018c44794d30d2e4bb4273830d026650c2031c94f119a018c06e889b0a6e11c206ec6970cee233435088530f721a6406c80cb00e201bc0e6919703ba0c3482188b31fed018e33b88cd0d4221243d0894f0a6a197c28f816700c6073406e92fa86b70c9496b40dd8d1e221c4564063929e233401180630a5a14bc06e869712262454736891081bb253c46680630a5a008c29a94d10d1e4bb44b784e71315018e33b88cd0d42214c3dc835b10a2204c2bf80fb00c60d5414281af088a197c29a88490f4221e428e802301ba00a4383841f082d400e16093d09e6f14bc3ec494f8d2e233497a930b0046032c06c81dd0d3201c40128019061a400c79b81330d2641340e69413129e139c946d28d2101413682684b920954c2e97a888f10ce0cb497dc69711094bd634c8697061a4bd4a188470a5eb1a3c09486770d4221248d086db12754ba63d092d690f3483c43c52dfa9ea228a96bc2bd06354a362e594569fc705ac1d64fd59312009400c88ab026604ac48c89af01b603640388937069e1b6c199878b1faa3f8c89085cb2621496e347806f248b11f42aa84cca48301c4037922f8cd6197418151fd8d720af438251fba3421ae415e93350e094766160832505b946fe8e785baa33f0e6c9da519983860d3a8cac2a123234c7c126408383c2020c7a0517d88864ba28bdc28725ad0cfe0d3833e9b87053c6e15161816610ea8adc6072d05452e303948aa2371aecad851118de618ea885c607278107ae07681ea9ee31bb47b84c178d66305a43ac37110e9439e35b8504a1cb1bbc8cc4d7f852635fa86ac067248942460ce91949afb023c6be501580ce4762808c3db008201e2776c15525d20f3c8b18855002600147764fdb80a6466a7e5d47b0db53ef6378854b0b153eae29588009e671bc47994f718d0a1b9415393fe9ecb01440424f5f80be0eaa7a9c5510b153d468bd869e9e73189c8be454f8a9e3a6279ac29b26113cce2a2858a9e53586c3004f25a61618ca78fcfdb1ea205448044f1380b6017c0c84edd812a026c21d43df87be3d7c7b28f709cbf05242644dbb82920c0a6ccc1cb201d362e04b80950192034cb4d4d638cda48d26acc2bd06561e3a686c623109d341632f8661024d02d607e80b4995f16641c985b6995714a42988974994f5b5c2de4c7f8a5255224b3c0d528e5228645084dd09c22252450c8a109c6259a4f2c66b0cba0c023fdc5d30cdd1d9e19589e48b13212479c8b5a8af3070c1a545538a3a148c2a981bd01c9076634a85da82d705ac2c487670b1215e49da839303b20c840b5867318fe07642bc8f6d041a16249da83a70726165c190816b2b7e1fec25490532d811fee1908197033206c40ee82b50c6e224c13c457983b20c840b586730ff615e41078311194e484c043841c994f43340ec816b06421fec2bc820d0b1256fc107911d096204bc6ac80368ff716240ec832102d619cc1c987fb18ff484c35e87610f3e106c03a47fb8ff631fc188941698ff076419085892b7e05ac1c98baf074e00dc0978197023a0c4463f80e3056609e44ce863698ff532c11682fc8ff7076419085892b7e0c2c86681d902d60c845d78b19083a31fc13c87fb04f931fe33981d906420e4c1d3816b175e00dc0978197033206c41598984975f166c10685b88f8f4bdc44985d68b130764190816b0b123db42cb820d0f8e09e444992f72961224e312824c8f8f16244498f6d03b20c840b5867305661f1c1888c01083a329c0708984912707642c48f6d041a083c2cb93b50ce60db419080870622107490984f922f20eac014802f112516260ec832102d619cc1888baf0b12083c6008087083a484c10683212d4631fc653c20d041e19cc159898501b206dc5fb846107c60e449e28ef4975f0c440ec832102d619cc2c4820f041a3004043841d24261b3cb518baf18ff09e41268c7d819e51da632c1b123712ebe0ec83210ce6083c043841d2426093c0b58263265218c42118bae980306640ca8117259d2ebe27c8baf147e5a3c6ba8ff8975f425c86a90811f7a3d44872828903ce17e46dd4b43858a46e24c1d345211e00da4b0c097032123de5d78cae8ff74bc412682a10c6d16267f0831c8af309ec13e85bb0566166c12644fd8d2e580a18ec27b04fa0acc12642598ff6) (ReplayFast.packedGroup 6 0x9326c9c3c11dca0f9c47a8d929f4319cc33a83a900c210e41b583ae97cf36dc80a8ba980260eda3b3c76713cd269e195832d1751267e2b0824101c92586116830692bb0cb45f3494d97d231041928c889257555455849018db6307a3dbc1cd0f6e15ea47fc1cd116123e602a808491eb041404448a78c1256ca445c01b005a085449f48398cd2197c9744217a23e461c88b419191ea026c04a802b0036025c10b88392c060644099965b125e2512441c52b26ee257241cc21711ea20e434c802f0056006c4b081332bfe4ddc4a2847509ca4f5c7f184aa842f4e4447a8095012e0644af58129274a085c441888b057a462c307897b2716229a10bc839272223d410b93a5012a025c0c881292bd6133c04d84e12462228449588ff2cb60af49ca421791ea025404b81912722085c9c588f5107204a4af594fe842f4e4447a8839012a025c0c895eb0252085c15488f9120124be27892309203229c4a6892f1f960af40e695ab133e4f5c4d34217803600b410b81291072025404c952b12023e84a3184a91dba25eaa95c129107223e62f388f90c1e518a47cc839013623e4b2d94ff92f6518a9c8c8f5012a00ac00d8097026606429c5c3a11db925de493892307fe24d24a9c6b70d72249a47ac0d3019223d40ee4945928a25dc2938974928b14ac297898e927f025404c8e66923f13c425648f591ea20e448f88c30bce235a48fc8f5003603248a694fe91eb4ddc339938b0e5a0c844bd818b274a4d140e3961b0f66583449f9391128a247c4a988f507fe08e49bc952b24554e469c88354927f25ec49f93911b61586e9bb867327161cb4190897b03164e949a287d92c1b494c4b9538b8ce6034c06b80d5005e0d2c2ee89850bf525ee4bd938b14cd32ae304933092e732ac4c0852b12e5580e04a8097032257fe9b1802b003604ca4b0c09512c13f5e1cd943e9e53026c04a8397086d090635e80d701a6026c04b824091a300ec2f79477104e1c72465c1511fad22c615e8f28907323ac9be88b90d721a2c06980c90056006c15e95ff025204cc165936328a256fc3ca88cb11a2077436583210a4e460c45886c31072183c46b55ff81a6032404a809703220b6c0ee537d861250923bec60b04ba4df43be55f98e4649844594839812a00ac00d802d012e0644af58839026612a42de55eb86424d92af2c6f31e49578e3a8816ea2e719848b955dd9ef616a47c355d98dde18caaeac4a9075d574693083b8a8e74c0ca3952778d0e49daa7fc02f00364ddc1fb94ff07e5573601a8033058d473e1d091cf243951b688592ef1042190ca365577aaee442a396c6bb0e5937a62aa8de8ab830cacb3686009de736947798f02a25344a42d755bd89d63af2779c3cf1de51e363c6864d0b5d56d6306912aab63043409f55af88860ef2941c67d2506543aac6d58d15ed56a632682c88cab195433883111d7d36f66de88b2a46f48dca7b55358c1e54d2ad3d21f0f79450e8a188b2ab4710cc1d84eff81de22cc2128efeab2706ac6cd55918b224d6aab8c0f520214576303915c9ea33ce46d14d2d8cfa3d42526c55d1d3128ee69684e11475232626984db1499231e79a86328cab133c33988c71192135c26d89bb138a178432a89c69193133c46386710256272a32ac6530caa175432b84c308b213240e086c90c4a55c403781290d9a56f407248c78ce6195432986c90ce219d432b88c715c2232457385e70bc22af457184c90baa130c0e084590c4a0394ab8c63b2ad704141fb431f857a08e418f5559a5ea491c31a5549ab86529c20b5547a10a402c16b90bcaa030c9488b8353046a540228ac675226d0dc61b885151de9468e09486db099e468a9d0c613274154d6103912a9c5f007c7175485a90a48929f4c5d905460ba49f4468d8c421a342ea5517874212aa6cccd99006d3cd622c8f34aa071a3c2af86e8886311f421854ff876213c41d646a78d4e0c420eac56f03a953be25b93e8a9af07b478042ad855a4cf2a6ac6790c1e564aa69c675293f1af4367412d821a067c09640b5809e02d26e3c5dd06d601d2386c4d30e1915f6294846f0b260e042be83ff1b8d522e92984e5290b017c255548386660b0418c547b8d9a064a819d0b30b8e41da654c091011e40ca608cca918220ccc5e052c183da0bdc960544588a25112a3bc0e900f551ce0d080f90e695196150824c8f63445c19287b0a8af0df42be54518dea13cc8c15429807e01e27e7cfcf02c20554804541588aa14649f7533989f611549f742ada6720ab2a09c36508920ee2a05c03b00f14ffe1fd851ca7a700749e9431b85820c6a8c7c061006e0e4c8c753fb8122023c7cc53d380660eb23e0c7c10e514f4602985b704294f2637a858c9c6f03e471b53c183ea0a7411553b7a7c64ec602993a3819e45329ced5bb0366064a9cdc05102654dc608181dca6db40141dc8753801e00543a94e6b879639aa30ec60b0c394d061b595f285c3019c03482e0a617278c49489dca5f7151428f52f5854a08c2895d12b0c7e5642895d12b0d3d4ba631085d4a5471104232518f80c2085a882c6930b2e4ed47b6839f2546176a357c6890d5d413637b93fc9fab16742ed46d78cf6185436b4b738cd2147c29183732be52db635e926693b3115420a49d796da276426989d693c32dcc5c384d513c12db627084db16d9))) (q (ReplayFast.packedGroup 6 0x46926eac28701f6374415785c3079a110c035800f077a1f2c930882510161f8c93285ed0c3e1874b238469065e14e4297885e9ba3170c1e684430f0a373693083bc9b8b12ec7c783d11f2536e63718c9e9b6b110c7c645f7833636d47bc85f7023a3ddc0d38f8525c2033c1a24db5833a4d9c7bb4db38b960d7c22883be9b3b485c96b4d97864202a40cc44198d6a106251fca3f197a576c27184dd146d304626d84e11a552ef6574832b152d2ee6642832b18752eb65fe8ca5064a316a58fcb1f177e0ccc6074b1f865a0cac5d54b1798220cb41958bac962b2c5458b8b2106662d2258acb15163e0c9459a4bb38ece5acc50d47678ece27e25d2d04b1e6205647fb48f7976623da4d3cbb90656269c1968ba497732ee42698bbd066630324f0c55702ed275e4eb89e09b13072c91a485d8296131e34b84c688cf1bbca8144198d6e1ae4624436186c23fb42138f8c86c310b42108f8a82db03dc6d94027804e3634338831106c205b433986751c6a37842838e4f08323ad43e1846b1b7236d475f8eb1087a16a42168cf5025628c220cceeb06c30d8433a939a82db009c6c683610cea4e6c0e380270d9a0ad49118d9c80af19cc1934029888615dc1e58468804f009c3388310804f00a41338027056a0acc02b81891de23a142338df5083207740bf81b51c2e3a8c18a816c8833158c0a8803f1d6203d420c8eb51d0e110c75444679d0a0254032806f0e8206cc21f96a302fe3d447588e17069603d40878fca8833158c2c08ebb088a106438987df08ce217220ccebb035a48f46cd40579b121b242c6867506c200a402b8e351de2009ca3d8d890ac61b242c581bd097637d40cf8d970046152420c4d9782b603c471694289b1300a401383610ce219d471a80f100ae3bc40ad86551d6a13e41e08eb12852362438e923d0fce365c4348eba9b2f12ec6e18df49b1303c401f87131b123ad40b083e5285136263ef871301e219c433a84f9078201e443481551d7612ec6fa485d8ce619d4a14901107820ea4753427b833e0502014c85d01ea09ec013803f049e36e46c49476804f09ec01480271b71098e22b8416804f21740148dc904c6365c3399353004e0d8415a82b3049e37346e2842d1b6b19c46da4dc581ea19c433a934304aa1ca418892cf1b89373607a86730ce219d403083b1083e4d0c12a872906225ac46e2cef10fce05442328df5087e1d026e0c0e9268536e633883111b8136d61888ea690bb19c41888eb0805309bc72c82b3056a009c42e8db51b8a00a472b835f00820f3c22182671c960254032817f0312382c6ee810f00f63abc38a8e551d0606d49028e490c4e3a6a014c3cf04de0254339867500b636e472e80b3076200a40bf81891e6a382c6ee8e65021e00f428581a91c021d3c0b74dc58d9218ca6dcc05b0ce619d47614db584de398242ec26f01ea3982013c2b3004e03c40748e2b259636d2013c27b1b720d8433986750566093c0138e611db63904965826300c23b946e68d9728424d0a013cdb906c2093c6ea8dc9004e38ec7798dc4804f19c4756867300c20854013826306c23b9433986751b2e0ec420f86cd049e065442e8dd10fc63d0694a807c9ba321a42328dd1087e06f420c4ec386d6568a6dccdb91bab09bc6e4c671297936e6761804106ee0d84366843d1e8237346dc83db04c63b946cb80790e3a1f9c4348dd11baa11647d08dc9082a14640ca4fa188424a8a6eacdd5088e57cc23284211b913d061b0824f04f619c4a5e8ef390ba3b9633a815b259e3bc2761c6711d5b0c4471a4727852247fa20cc6730d9a0ad476c8727012a4d521b0c67106223bcc772836101e203a471a81891b810d86012802b06c23b6421f8ef3022a37d408b8e17034a023c77286732392393c01f810b00621b3415a82b3049e3ab471a8155083206541338e8506960d1431382d11d860a3486a4ead8066007421f86730cea06240ee8dc10ac6027c75887290fce11a41e083db075e3a9a1b0cee50ce64724727803f1de604546fa8025005600c432986590566093c070836102aa38d478a818906023a8c6e0822b01d2027c737872305ae4a6c7a0436181c23bcc08a8df5022e385c0d286732392393c7728065021600cc00e8025005600c432b82b30832070c78a8ebb0a3e385c04786730d9a19d40ca826701663a141d8841503c63a9c75683610a16578a20ccdf50ca619641808ea3045639bc0f084189de7009401586590d9a195c15a82b31de6304c0724ef39de63b9433883110ce647247278eb101ea00cc00e86751f420ebc753932d1d7d3bce772867106223bc47798eb51d6203d4032810b004a00ac32986cd056a0acc0a8815b1bea38d408e87410366385c21f96a30b0246bc0cb82671d0a0d2c7e5ceaf1d453e86772803f087e01cc019801d0ce619d41e080790e3a1f9c232841f07620fca781c67126313bce32a8ef18ce20c446f04e8781ea3a1a775c6551bc13b9615a801d1b391ce63ae87389b3b45346c64d93a5aa119213dc2b5078209ec6c98f031db63bac1ea88f91b39369618892349b2709ec6c983e11e05364e13d8d931b39363633883111b19365e01a80211de1364e1e088f484f70f0413d83d907b623d46d2427b878209ec3bc8ef3079a0f9c6cb427b878219cc36686750566364c1d48fa1087209ec1b583af003e) (q (ReplayFast.packedGroup 6 0x37c06c80d31b5e36ac01f80411ef63e1c0f6822d04561a5417a81451cc918767058f8481773dd406680df0c3a08b411580bb0b7e0b447c4861f1e2205547bc81b1036e06d47bb92bb1f223e143eb88a28c3f3e4c8a6808900a601541e08f872bba0d7c7c684431c551876066801f229a3c4430f8f791016187230fcf111eea055430f480b83da3dec01f81f51efe02440cd8f79036a3e141458f931f1a0f9c07a844503891f5e39f874724de4c0c3eb81df03da07d47bd8f7f1806093c12891851f011f5e11685bf1f123e4c22783d5077910267c08339a5e23dfa0a0c0df0456033419c40bb81be08b47c98f8904560b442df819b019a05043eb8f1107aa02ec7c8844f1c763dd420483bc817707040e181b71eea02ec7bc47d79f26453471e80532b3a57744e241419f12037c1168f931f1e0f4411582d10b7e03343eb81411f2207040db8f751ef202ec13d914d0e8e015498190a91f0d05067c480df0456113c0a0814b1ee91f5e0df96de8c3f3c440cd81ed1ef600fc30f8f85036a06fc0dd8f791eea4aec0788d9e8c3f07d47bf861f1ef206c44ad8f768c3f07d47bf828b06463c440f680911ef600fc032819b01e247742fb8f911f26070405d8f748bef113c7c441418336037c116822b0b7e0b447c48f9302820f4419ec74726060ef2156cf8f25ca05840d98f7883f33e4c7c183710c26037c19e8f7d055a3dd4176822b046207e4427437188a23e2219ec5c50522066c19e8f7503663de407885f707aa3e2219ec29102aa3de40db81b51f223e1416b82230ee220cc6bf42ad82aa3de403382ad01ea3e32156c1b51f0a0a4c0db8f910daa114c0d88f77011e066c06f87430e6a4c5c419861f0b7e08c499782d1067e3dfa11ec00f1efe0efc2df932e817708f405d8f951e2203c47c2819b01c2037c0328daf1b560ab41688ddb1ef600fc97a822b278201dc2df85d31efe4a540fb8f891d3e3bf42278f8b06e23e42156cf1101e23e241ea8c0b00fa3e4438981bd247a361c7bb423d9e2203c47c2819b01be3e041428351047a0b44704924e847b3c447c28351050a03c49f18f7b055a093c12887d71efd02ee78880f11f0a066c06f80bb178e3ddc0de8f910daa0cf47c0823d10ca0b443c293e3252a4cf47bd433d9e2203c45e38f77037a02ec7c88453067a0b446ed8f7b191e1bae9e080911efd0cf67c28f910daa114c30980f10336493c4058d7f0b7e1bac99488ed191e3dea11ec0f106a208f419e4c0b81e2113c7768f8c978f02ec0cd8f11011e3e242e18451178d02ee07080cd01be036478880bb051a0a4c1438f7f1f0a3e040fa92c3037e06ec7bc8f751eee05549788f7b007e302c779c2d1045539761408ef31f0108861ea85c70441395e9e08f7e86c304141b0914c88131f248b1814086c309947bc8ddd1f26008401c805300aa57747c38f931f1a0f641328f79020a3e24221835f1cba1f143e487bf10120e1c20f83612be6106c7c884fb081139260838740878b110c3f19261078909967c986d31f1a3dec7c482651cae39227e5c31502e53e860d5806705ae1db4932924325360044112476d801600343b647ab8b7e0f047c4806b0f5537760cf81a10f133dd417b8f84855f02447c4806b01ce034406680cf01923e8478881031d5a3e347bc8f8108860a0412891df055e068c3c48f910fce37740148f8e9f433e3401f85bf1e7a3e22778cef11f193bce7c68ef11de53cc68f9931a9de73e240838f79020a3c447c680e71dd93bc62218f889dd70554774c14d1ee93b960d681a903463dd47bb8ee91ef13b8e1518daf1b5600c40918ee30cde403c34982329dc700c415185d11c1608ca3d6d21f1c161eb47c485bf1db70ef4761c3d51f25375e2228dd69d7f3e0c91c8f7a9d5b01b408280e49d4f068414285f29d3f024414592649d073e0c1768f7c9ccb36a49594e619f060bb47ba4e5d87724aa42df85c71f2a3df419c8fdc9bbb067c6ee4e4189763e3a469c3c31f0e01541e08086904b171c7c945eb82064b747888e4b007e39622f4c1b5130909961af8e4b08860edc2d4804d06be1f143df88d31f164c0c38e87cb104a392c72c8f110bd2099422b8f811c8217aa72cc0f500f539062e18f950b8e3df4152807126061c749308191088601ac07d8eef1c823c4408180e5033606d493282851f0938ae71583b884cb395c7c787c31f0e141c7bd804d0bd201b40c88f3505360d7c725844300d636bc6d58985036206cc7bb8f75011e044c1db87c50f7e1bf446981e31f1609947bf45e99cae3e3c3e18f8706be392c7ca832f0b864aa47c087cb0a0e2094aee85e90d320c447c14e578206133c72b83ef0111395e02a914e9cab03ec2344e4b879e0f2c1e18f111c933e3c3e18f869c8302447bf85c725ee3df271dc2ed1f0538b622883bc9c5754e42f5423f851a08fa70bc45506e1382e1748f829c030244a234de19efe4a9c7bb4ddd89763dd26eac32f1f2537466e687e29b5b172c228926125360ee400a82d48e4f03ec14883cf288918760db8f908bef17143938003001a3a7a2f6c19b0bda3e140d381ab1eee3dd428c91e68bdb11546dc45398bee3e0a197cdd122f637442e183cd050e03ec221806b1b5a0abc6ea83b90f964984412880b0fc617ac2f68ee30c3e1874b2384690a5e555c42c886b0f5e44f4932832f0a72) (ReplayFast.packedGroup 6 0x1e1e0b88f75011e06941b8c10b055e490a093cf891b6a05c40b38127054a38ac7ba81a5011e019c157874322c60dc46c041279a0a54f42ea8669024d1d3e0aa8f788447088c7c345398a7201ea2d3c5a70a73001c10e4401a3f2422a1b8c0311de50d3e157810b0062490c19fc2d1045d090e162947c84473bbc7c941e78e9e4a6c0f3817385ae08720b8cf8902e205cc7ca82a51efa088c1508f7f03ce0abc412821e844705c40b98f95054a3df4034811d1eee0a9c7c282a11efe0c5414d8f81028a0d3c071808f055e042c01987692536489c1f8926482e705cc3b4817104463e0414b8f7d052a10020b9c11d1eee05c41118f8105323e1414a8f7f062a0a5c7be81e7069e038c157810b006649bc913824302e617e419f42239f12088c7be814506e23c447c1811d1eee047c09082af00620bb429c822e86e305c4067801d2299088e0a282231f22114c1b846e19baa3e321b8c34f00d204747bb808f055e2e7a16ad40305a9088e1b88069028a0d3c0b8811d1eee023c15788e10f0e47bc3708f8504463c4413288651ef1088e1a78069023a3ddc04782af24ca3e241118dac8dc30a7c200cf7f03ce0b547c4434f82e2033c08e8f77055e009401580b9035206740d38f911ef23e14722826505463e547888f7d1f125114111c3d31c8105c67c482231f2a00ac01280bb02e20394073834f1efa04747bb808f055e172c22884011ef2067480294048803039c13292dd05a7392ca228f1084471b840158025017605c407280e705a63e141a78f7d024204741578033193e16fc7c48f9308023e2c7508417083e46647c682d108860f342328dd9044510060158025017605c407280e705a63e141a78f7d023a3ddc157844908023e44404819d1ef2099496e8e4b0df63c42404cdc526d9100604781a909fe1002370c02b004a02ec0b880e501ce0b4c7c2834f1efa01a408e8f77011e048415780330da21b8c7c881a91d423e2c225850b0e8620242a041719f123e341a78f7d1c5638247bf843f00d204747bb808f055e1b847ca845908ae3e447c581a91c2605c2370c1e7087e04747bb82af003a0b542e587711c024c0c0d486e11f220d9422a8f8a8dc310fc06883b9108a0f040428f1085a704747bb810b006236cc71d875105a6116422b8ec31f210b4e71d87511c5604747bb834f1efa00c416985bf1f12382c0d382af021600cc18a8e0107e305cc224833f89f60b6677a8f8a85a738ec3a8811d1eee069c085803300623cc41698f8b049a45647bf84fb1f950b4e6d98f311c5604747bb808f055e069c1a78f7d00d2047c0908ef111c21ddc71d93170ea2042c0188daf1b5609343178f7f0da21b840f38315067e300c33783f102e60b64169858f0c16439a798c11d1eee00cc0908e3b0ea2042c0188f911d423b0e7c5923f062a382a750c51f1de938ee715811d1eee069c1a78f7d00d2023c1578ef10e8536ce6d98e2b82823e32705c24d1efd36ce7ca811d1eee069c1a78f7d00d2023c1578371173f49949308f891b66476c7c383c116323b0c788434f9c760d3a29ccdab1b5e1fec7ca84510b7e023c7c983d50a722e7a6bfc03104590d3e018822a855f382c13f80310456382c1578f95052618720a1ce2b02850abe705827f021600c4157845908ae3e347c48f911f160d3c11982d11c2635fc7ba88a31c5745944594d7f8062382c13f834f046636bc6d5812105f60bdc7c291951afd384e1e788d31e210d3e157862b0b7e115c7c584591f223e24705827f021600c405d824d1efe0a2c7c2834f1c260b44430c8611ee90abe705827f004a00ac01880bb01ca09347bf828b1f0a08b41578ebe8ff717443fd4e0b9efa0a247bf827f1c1300c412647cf84fe111429a80bb1c460bac7bb8f89079e1f3c7c5850b11661f2440485410da20d3a3e7d29f00660bac711827f0f9e4c3c6f7d51f061d367e3f38e549b0f068c6eb4d7f85163dfa5e3c1ab252a019c0a08e9f1efe1c4c90f800b002617cc14782851efa3e046bf8f11178e4cba6bfc3612781323e0d5815518163cc40a0823100f1302e0d58009000a00fc09d8f7b0e8e4ca49818bc78b7e21147c4495b888e0a4c93248f5877220ce93087e310d1202e27d853c8faf03c40b080788bef16fc1de42ada02a0eda118c3e71f25050607a80f9028102ee7c480bb1efa08c47ba81bf1f0a0a3c0cd81b91eee023c7c681b31ef203e40e08f9100d20ab478883cf1bad0ab62fb82ac8c3f0f0c73445f79f1a08c47ba81b91eee023c0cd80bb1efa01a40d98f7901f206fc7c2828f03823e441e08dd688130f041f68f931bde3e1a156c0cd011108c67c682311ef203e422180bb1efa01a40cd80cd1dda3c441568f8503763ddc04784090bee499493083bd078202222fbc4091f1a08c47bc82ad1f0a070c7c8856f088603e405d8f7d05063e042fb83c11d420ef22fbcf8d04623de422180f91dda23d47884409817620947be42ad9f1a08c47bc844301f202ec7be828f104a3e82118cf8d088602ec7be8265036206d47888f771f0a03d443141f9851210220a2c0f701e605067bc82651e2102ee05d81451e2238ec0a041458176037c6d78dab028a07e41568f951f060bb411885d329dd05160a280bb03663de4078806503823e440df8f85033601dc94a861f27823dfc2fb8e9e8c3f38ec05d41458176)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7b473282d105ea2182110c23d1e2202ec949822109fe3e1211ec0bb00da3e4c0c885391f2a0a84132823d1f020a6c31180e4847b3e3413282a10b7e3e2429c8f951f26064403680bb08860f3411e82a501ca115c1b08f8b0fc60d94ae8426585423e4c0828f811f1a3e241e684430b7e09947ba8401056109967c981051f023e347c483cd08860a842df82650563374472a4265854214e47ca84bd1efa17447c681051f02039c2df8f891f2609947bc8daf1b56158c2b78f9105620a041428f7f1f0a4f0484682f10a410ac60cf83cd088601ac158921f0be6003c1dc42b1833e0f3422187810562073480a83bc897b3e247c98f8d079a110c0828f8101ce0a842df82651ef20a0c2a084bc85433e247c982651ef2172c7be85c70542039c0828f811f1a12f41418443079a1506200943d26d90a867c48f930b963df42e385391f2a06441328f7900da02ec11e8f81053610247c680e51f16110c1e6845906ca23d47c8423d9efa3e4c0c8806d01760a84072823d1f190a867c98f890b8e14e47ca82651ef20a841538f7f1f0a15046d045ed80aa45322e5c5391f2a09947bc82a525ea4cbc7ee931d1bba3dfc00f8f7b229a02447c4806b01ce04147c08f8d0502094422191de8a834a6c3c288648a73099430991e9033112f61418443079a171c72a87e324c24a6c72d43f18886067c0ab83cb07e2003c5f343f182ae0f2c1f8440988ae0a6c756440184ca3de42b785771c823e421f8c19f05590dc622183c31bd50d861328f79088611647c888d30ade395211ecf891efa0a0c0358141087e37547ca845708b23e2c7c8809306ca384c90d81250176068c0d68f791eea099478888b30f964c0c8f7871d047a14e21a7c1a31ef10cfe7ca84571f1611647c88e1306ca024c0358141087e07d47bf828124363b9416cc1ad035e1e2216ac0bb1d360b4e92381071ef23e34157cf8305a20bb41748f75191e3e1214ec03f01ce01ea11ec2d1029905c60498f8a827b053425b84bd2b29049e90f88b2824b00cc7c481271eee049421f844f08923e447c585191de904967c6812505a63de2092c13d053a3e541b8823d1f2238ac0928f7d1f1205c47ba8067055e009401582651e6a392c7888f811c4e0b543e5930323de1c742d3813900f90b567c481251efa392c0158025053a3e5411e8f911e6a3e041328f11123216fc0b88f75055e019c09e8e2b06e2389c45985ed1f150b4e09e83711c5604947be8f8902e23dd403382af021600740cf8eed1b6e4994788815724c20cfa14ecf8d1f1204947be85cb1c5605c47ba82af03ce067c7bc826505a504f60928f7d1f1205c47ba82af1c5604f47ca85cb1f423e1414c82d4827b04947be81711eea0abc08582a705423e147bf81ab05ae04f2092c34f1ef2099478882d90b7e05c47ba8067024a0a5c7c08145055e0a747bf809105463e140d5926524c23b6c7c4434f824a0b6414e8f7f01220abc14b8f81028a05c47ba806705463e140d592652496042c00e88551e221eac04342d9824a0a5c7c0814502e23dd41518f8503560a747bf8091069d04960938f77024a048c0b88f75055e042c0188daf1b5638ac16c8f950ff60dc411982d1248606ac7718f8485b33e347c481711eea042c01882d91e220f3c6bf85bf077a1f248b1822b05a24f8430e42d99f1200c41158f9306c20cbc7c0423d80620b647be823d05463bcc16c8f7d02e23dd40d682af021638ac921809125ee3dfa11ecf851f12042c0b88f7507e2228c3a3930324960b647be81ad00ce0abc71592431d3e08f21f8c2d91efa0b440b88535024e3ddc09280311fca08ba16cc1711eea0fc416b82d91f090fc67c483f11f2a172c0b88f75035a0abc0858e2b0eda490a16cc2d91f023e241f88f950b96100429a80bb05a23e0c6f7834c880305c47ba810b052a0a647bf8f8505ae100445143f185b23e040b88f75035a0abc08580bb053638ac1b8924305a20b5c1a28f8486e300c40488e0a867f3e3c204808685b305140b88f75035a3e241578243904a079e8028753077d049e7c481711eea019c157808f034a049c7be83f11f020b640a285bf03ce3e442278735260650120f3cf891b6a090c7ca833f1f0a1b8c1f88f8103ce02ec27f808f02e23dd40d283f11f0205141b8433f87e20cfc7c043f184863e540b88f75011e3e241578025005602ec14d8e2b07e2039475681071e223de47c681550886480a1f8c2431f2a05c47ba81a5011e3e2403382af087e115c39a8f8b1f1a4c0c1f842d984863e540b88f75034a023c7c48067055e3e040a286e10e6a4c0c16c84571f163e341f8c3651c260eda16cc1711eea02ec1218f951f02079c1f881271efa0b5c7c28db91f2200ac01280e5028a0694157808f00ce1b8439a880d00663ffc368854109f6142c16c46e182e23dd40938f7d07e20b5c7c28f8103ce090c7ca8f89004a00ac05d843f089e03949f98f9087e33e246da8f81028a1e1a19fc145024e3df40b88f751de2218a0f3c14504863e540938f7d02e23dd40d28f89055e042c01980e3054e0a847c28f7f05ae0c540f383f10f0d0b563708f80848738ac7c48451024e3df42e581711eea06940478067055e238439a91ef26060b52093c031024e090c0a2871f1f01090e0b38127048600c419f878684873e240b8803108a23e5415282430465) (q (ReplayFast.packedGroup 6 0x10ccacc40158ece2ecc196833313f5002622280ef084a142c0b787550ea20744392840500120282008c0112126095c834401184b6094c832400b81f23a52003c05b07c5001600582d100223df400a8f75000e001472e8e56801700447be800b000e001403b8f8105020a147bf807b1f0901de00380151eea001403b8e5d1efd01de03b8f8500223df4005800500f707d403d4077800a3e340088f7d002a3dd411e8f1100163de40aa8007018a030c0738c0b00ee1c4c5e38e1480f7365c13440119f0600547ba823d1e22002c7bc8155000a039c0088f7b267a1c743f3800705123dfc1478f8505223e547c682831f0203146d78dab056a3e4c47283e710d211a47c885631ba6423417185208023001c14181f88017001c00281071f020a147c282811efe0a0c7be80c5047a3c4400587ad0e25002e00281071f023e2400382851f0a0a0c7be85eb1d7d001e77880071efa002c7c182e90611001e05d80071ef6078400280cf0016004438992291c1a0872008c0071ef608f4788803f002a3dd400280e700ee01ec0aa8f7904624b72003c011024a1c4c0038771260608f47888005002a3dd40aa8f7925ba3e241e78e2504c9001e00280151eea08f4788801102aa3de496e81250e26001c10e812704863e22003c23d1e22001c10f4125801608f478880151eea004400280e700ca36bc6d59229024a17cc09381ad06763e447bf82450dbe24f2092c091011e00347bf8f771ece0872008c0111f02002c00a8f75000a033c11e8f110176049409c81ad033e3e447bc92dd1f121c9c6fc8f94827300447c080151eea08f4b4b8f10824b00547ba800501ce08f47888091011e02f47bf8f771ece47d2008c00b002a3dd400280e7047a3c440838f79033e47d416880110122023c6f04011802a3dd400281071ef2067c073823d1e220194878400b800a039c11e8f1100ca00547ba8f85035604e4932929b2496002c7be82d702e600449f0400b801608f47888125007e3dec0f68005019e08aa092c00b002a3dd47c281ab047a3c44032800501ce04e42f98713024a02ec8ee8eeb1ef2088c96e4139801600547ba8f8502723df416b88b482731bac005cf8502723df40a18f8d0016000c16880151eea088c389923d27c1088e11e8f11043f0014073823100f5050e00a8f7503560014073823d1e2201942f987131f1a050c10f82231f01087e00a8f75035608f4788800501ce032c06481251b5e36ac7c182e505de05c47bd803f046207120b8c1ed1cc9050e002823d1e22041c1504139802a3dd47c281ab000a039c11e8f110c3208f47888005002a3dd40aa8f7904363e140d580e7024a02ec34b8863060e3ddc33691b9047a3c4400292dd002a039c7c4923b079e050c28c817080fb15bc29f401580fa00547be407d9f1201f490f8f8d047a3c441e78443104a0ef200ac07d243e001400a8f8d047a3c4416985bf1f123bc4786407d800a005411e8f111b5e36ac03e8f7d05a61a4c09c8f8f096e07dc5f7807d1d0504e6002823d1e22005403e8f7d05a61a4c38981071ef23e3407380cb019204946d78dab07ca058414e90111ef63e1c6ed81ed05ea399203ec713000a00540838f791f1a039c11e8f1100fa3e3c25d8f891f22110c0d18243051e3e0c3e78f8480fb0f940b0807c802b3e247c082d51efa0a0c09c8713243e48a41588825043e00541dd42b182721c4c7c082d51efa0a0c11e8f1107a63e3c41284bb05623e4209cc1250176053411e8f111f020b547be800501ce032c06481251b5e36ac168869705b23e4425f84bb1f1e0f4c14e807b1ef6010409c81f31cca3e1a16cc283047a3c44002844f0486068c7bc92dd1c9609942d380091d661dc2121c00501ce090a16ac005047a04947c1873102110ac6227921f000a039c11e8f1100ca0ef41df83cf001e4b741a785f2800b00147c4414580820f6c72c4139824a02ec0a682e71f05049e1688125017604e477440059f1a049c0028f7d050608f47888145079e110c41286fa828701947134005800a0a94a8a8126800b3e340388127047a3c4405d8f9303220f9c07282b11f120cbc7ca833f08b2115c1198f911f160b4416c8e61028622cc00293030e3a0992158cf931f1216fc21f823d1e220f9c09380bb065e3e5422c84571f223e2c64a92610fc63954434856303ba3de2093cf81024e3e4a157c5f9047d0a861578f7884cb0f3c72c42219b7a01ea0a0c1e1007e396410587650e35049e11e8f11032205042df82211efa0b549948e2b1ef600fc7c485c307aa3e5403d84570e26049c7c542218282171c7c44141828201bc7ba80db047a3c4405d8daf1b560a8443d4141844209942ec82650442064405d8e9b1f1254f47c6823d1e220f540c881251b5e36ac0a082b11ef6376c0f686951cca3e1c1b8804126061c7472c4265832208f478882651efa0b549948f7b1c560ac47c4433983ee08b2158c23d1e220f5401f843f25a509961108f95047a3c441488e2b1f1211441ea86fa8443064411e8f1101760a6c7c680e50282115c7c48f8b192a1f2c8f782211dfa00fc7bd93291efa368419c422183223e3411e8f1108ae3e2c7c48c9526061c743e591ef24c2024c22c8f91087e0f9c0a0829b0c5608847be85d304ca3962150c9850e9d099611e8f11024a36bc6d58005008200fc7c38f7b1bb6) (ReplayFast.packedGroup 6 0x4cbc6548a2e9e23014c788914c9e1b3c348554f1180a607b403680c91df93b4e9ab821485f74edc78882fb201a48e480542fb80a6015c03682f7105e045417a82fb1da603240b84f11a76e014c02b806d06463c44417811505ea0bec06480d11b8e05c2788d3b700a6015c0f6806d1c0a402c9d88f011b224c7417782e50b2e0324b5281709e1b42b41f890ae9c8f365482c905b0886391c029805703da01b428393b7229a11ac82282d10192033c0738f9f263a023477e810b058a045408b811b1ff6407c3fd81a520be0a1c9214efda75a0852779cf19064f014c1934e279eda165c7134ef180b20852777c15502b63f12465c8cb1e913bb622b8fdd27de12143fd4eeba2a252c2774c0992839369e0478da69dcb4cdc34e4ee3a23e448ca5d4edb89ae134c5a84ec3840e4de275fc0550761253e874894f21093ace84f8fc104a642b274dc6e71e6a1ba274cc0910502499274aca85151a3a2e2698a80933736d44cd88b29c2b38545d793ac9d0706f422a91bb006645025c7d64d171e182c6b74e778d963db4136863a9ccb178c2c894569cc314d489a4e5daa2e19a490e4e5b82ce223a601c5371805395e8c184cf1c1539564ae8c289983179c8ae480f865638ea2bdc80f0f6607348cb88790af5223e44783548e8b5904660428988ae0a22141c67d064a0b0499f82cb0f1646843cb928b0f66573c18d835506a60a0c848811302ae03dc3a292909c971a3c2a586e91d1639060da83b890bb153442e4e1d86960a6470e4e3b86aa4b244714e159c2a16da715d57d1561389eb528a3a9c2b46dc10785bc9c272ebcafd4d8981aa072c6c44e0da56237da6c4c697245a3622705d04926dd382619183009c0319ac1514df38cd60b14afd484da05240748118ff5109a3cb2513ca230c0e289a6f7cb730b7537ae54e860715411e263c491e49bc3150c3d64ddd8aaa406c34786e903760ee2147c28f051641ca6ecc31105453756031940e8aff15fca1c4dd3840251525d6c32b10cd2c7e58f8bac9ba3198432c86670cda46426e2c66b0cc2199c336931f0f8d36f633586610bae0bc43734a35833a28d2412c60d104923260e688c887e303e41f8427b82ae09ea014c0f900510976305825c9b73111cb234c95806232523cec4f10f3936d622494368c3f110c30f42698ac609a214ec6930539102604d84089b6702548a34daf81d2502a6d6c03b28ed36ae3498fd49b2f139c9194d85811a4fea6c1c475291535fe0dc91e69a97198c32d85d49a8b181cb494d0580da3f6a2a9c47d0aa51ab637986ac9a0311646c24c9f8d6e592264ac01d211d1d863638760991f182c9ba4c0b8c1e501a12fc60f04bd300e296960087d7133c1f545218d7a14825e3c5632c4d2ede29495e697671bbcaf74ba5858656123eec52f0fb92e7e2f394e6947701748cd4a3581d6074a517c22f045a0b4413f90d4945b094c6c1499380b60dac21983ac8dab197c87e4169835e1b540b449198c46542247ad42321912396098812f1e5523861cb8434897b4f3425e892891a7178467248c98c024b2437d450f8a1e0fec21a48c789d21cd45db48b58d12155480d94d91c464ef2451c3a1195e16dc334859b096246f4a71487b845a4ca47f045598ab23a62439c32124cd218e190926c83ff089c0ff486189e612b242ac1292c61211634994c0904b14c492a48098a6257f23e7c69308ea130a3e5ce8d036a3d423e0c68f235d1eb637b85848f5719d49094789a59218023c3c3a12769117622e837729ee21248fd88468f0b0c140a6476d8c0e183c5a247678b3e09323b2c8c70c751d6602f95d48ea7132408a968c8673063c21e42a386020c0c15183388e9f410c7fe81551e751cd623a92250956017c1d6803306de0dac26184c903824a7c0a6887300ea481a398c67d255d1c9e35987d910be4f1c3d9856d06a91596a2485650ad24f7a392c44308c91c6e02383850f8202822d6c60f040e20648d095a90b591bae19593c723ca219c42985690dd51bee27091e48dd71ee430046e1a66e479236fc52d2a2518ae296962a8c3b03142eb4619826212a43ac45f9854e1b8c2bc45eb8dc6116464f45d388863bb22e5c19f03a5169e0ae8e368a8f19ac16282c32bf5150630392748a7f18ac3724539872e16f227fc5e10cf64a12202c45505111006200840515a512f61518e76880b4c94200837b158510067a393248777449435043b99be61ba21d1cc1f039a301a1b8c325066631ca1b0c8010c8a16aa18cc5ff26ba0c621a7c6f3176d0cfe347963e865f115c9f842e38a8e05da16cc053010d0b5630686071a010b4e1d184b0856309a4158867b2c823512134c2b104d2368a158c2690cf252d46a5429d8b3a1752134c26905390a8685e9099062a40da14ec67915e909a63108268852310f421c828986d63bd2134c67b1a8a19ec2a58993132a19dc8d74257919228ea122c09b08aa4c02008c0111f623e8c1288fac8487401c7ec81511e9d08f60de91b884633c7c1188fc702be3c8a118c15902a63c5a111ca2d145e134c51a421f80e205c210ec2891c0107e67e78ba483eb11dc33c92570962133c1bb957683a3059c18a852307f647aa0b9c2392905050ea8a835282730ddc23041278a0e18ea092c38f09610316335865d05fd030e22281af0be502ee153930c80f701b41f696c080ef))) (q (ReplayFast.packedGroup 6 0x2afc1c0860d0d5d1706665846f0b824f3429a913519bd1706665846f0a62337466f85950b823984a8f45c187fe18241c293d4862f0c5c55d457da44209e21ddc5e115890c5e1c28317199632ec66896670c1a14c4400884b0fde333c8ae85e1199a59dc66484d307750c5e36a852b0ff2183418b8cc510221d1218bd64108de1bbc1c2857d0cee33ac673859307fe1834295922b29d6229c18b85c1226119de30683850d36234a2bec46f070218342958385110a0ffc2c9857d221613f429a8817103a184c37287f70f5e19dc68f8603062e1fa2442c3852b22339227ec3ff09f920461c292368ff314ac36a8385197e33842378cdf0c120ffc45391350a6a4f3466e867b0b2a381ca4446d59842309c60e8c1b070214c43068c2507fe31fc36a94ea8d37164c1ff846f070214c4998915d114e4f9c34d8e068dab184c36a470d904a524a36acda32d6d1abea998c7e8b4b19ec9574573ac862d42287c55529b10fae34286ed02ee0ee21c2c6b90d6a309217dcc6503310b5e35b913284630e3c25541f9803202cc43182b3056a4a3c0cb82fb17ee103c18e803118c9036e1af838481b304a492c40cb8c1a018a05cc12b271901c630493728047110c1db40198046230400c807109de239a038d4190032239a037c3251732445a00cc0190d320c42036c609255d018e35b8faa804b02e403c4019a19a1abc00c80251156226403184f11cda3a749e58fd7112e0ddc96f88a880c700640128899219a139c6ea40258032433435788bd004a018c466807100de22ac1f580cb0a6a01b433c867d0cf622b444288a905fa490437194b080db14b440886a11092211c3f687f9224201b4456925b11361adc23781e9225e0ddc215850f112d032e296806f0daa1334a17888508da11f433e82bb2866447c44d820110921adc38687d9107a0ddc2d28572804b13ac012406d80e201bc4338e0f064601b2012c06f11564bb47ac854b0a6a22b482988a917ce0092036c2fd11090096038928d21950066866806f00da009400c80cb090e0362065d0cd00de01b4012801901960366099823109d650c2065c0cb219a139ca1a40cba19a1abc45e806f00da032c4c489af09ce08c47e78129116224da065d0cd117a01bc03689150196139c0fc40cba19a036c06c80cb00e201bc0ee84f1121a0b441a682d7110e402216bc0db01b22434168834d00da071c45e8071127605647a482d71e75243606c80cb00de01b486681dd09e208c409481c7117a505c48d88b112192456038806f00da009400c8133131608c46288679099e071c35094d110a624543dc915705f91b56038806f0daa48ea49dc06f26664004196893a922312a4b5846afa8561abc06d80d910ee0d3445e887700e2008c488896f065a1bcc51786ab0d0e40cc4b44be780da550a517c07100de551a46fc05f26d11d1e5648b050bc62c2a2edc66b0cc2199c33685db2c1e54f224fc49f05961924327948c8e3f1b04a0846d38cea5a942538a3a8bef166c0f685b888cf0d0c23345a7884a095227ed10b090749c48ad433d9aba08e46274327864209d217dc09728bd0bbe76d93b8855b0c8413e405780ae0b62007cbe7001e0ab2152c08d01263e6a13dc69709923d64332866d0241075e27884b282e34474258412189fa366202bc05703da04ec0f68120827f1af43378485090600da09dc053042a165c9e840c7acde1f8202bc053229a033c98e81ed027e014c8a680cf263a031c03681ed03224edc09d85070d2a4a8402b96c502e104fe2cb821482770b1477e41218e3e3f7431b40c780a607b410a80c700a603248a640c7871a04fc15293e303da3f742e885070276031c029805700da4eb40eb92c1024201d45d341d7a75a3f742e88e052d8904fe029805703da01b409f8ef3045a43e406a80e31b8e08542da96c6827f07b48d38053042a16d4427413b83da014c09d81d70456038c10a836b027d075e1b581ed00a63bcc11680e3042a04fe1cb841682770dac029806d03da0f8c04d8057054a4f8c95081cb1dda0e5c193411b888e11a2063d3b702360fb41e0805300ae07b403682d1018e3fc488690ff1e0a054cad882150e8e0e341cb93031166442404d83e31be63bb478c944d0459031e0f68053018e4e8c11640c7878216fc09d80c70e8e4c0cad740c785a2031c08d83ed0da63f4482e810d02a604fa09dc0c70da64162063c11b07da0f040cf813b03ae0b44177932f0b7e09ec063874724964c0c3ad82fb0b4e440a17dc5bf2b5d09ee7f98feb08860cf413d42ef8a0e43cc1e083ed0276075c9d8931d0d2a0b4408d8053229a093c07e82790d96460c1888fbf1dee3f7a0ebc0f9033e019c0f693c11bb608ac8e991a704fe0a942df8f0d03ae440c85090ed2226110c0488dcd12b5075e07c819f00ce15dc1f8909b21d6441c0488351088e48340eb413b833e046c0f68ff121fe053c086813b2782376c115909f215a09fc152809101ee36dc228910e8277046c7f882d10a0e11ac7e08ef7049e237c759411b87da391c9db82fb1e2200ac019811b05de04ec782811b058a07b4029914d019e3b4c98e42ef80a6015c0f6806d02ae45348718f09019e3c0498e82ef1c4d04ee788810b1c8e0bec0cf93b705a20fb41e0813b24961d6c2fb8e37220517de085819f05a204ec3a3930301f2045c0f684430bee) (q (ReplayFast.packedGroup 6 0x86c09b8c8b18da4a5c35085350a6e212463587a1200646c209bcabd2c120b0433e911f252e3b8c3c4934b0f32212422981a3029e232409b87a1235a2014924421b8ae605dc1a382ef06e2220c33e85c1043631a405c8a0c84370b0410d830d143a3a8c752889f169a081ca92895502ae1e3a3ccc2c1223e4a5c77187892696212442984530f421ee4a41924925b60a04408421b85820e143cc84cf09b65a3c6a28a270bc2289410d85291bc2287a3ccd29712c61e222e0c67d197e02e4511457382ee0bbc1b888831842306c6038b230ae6307c88f852d10921704a6893c701ba071c30681290f3117061c285c09647301c59184db13f92c8ea68886712c7071cb34488382ee30a44418cc692bb0c84447c0b30329220e33e8a2b0173136c05c437182ee2f5c5d08bb506e22f3446489e886e32f5c5d08371176a1bdc92984e50252161429a857e86e319e45e48371017227a218dc33322424a2c41a85350636059c79f481181ee35f23ccd28f1831087619982c10cf23b8c88f94db1092211c429929703461e843cb87b908a6520c16e92db01ee08721b8cbc909b627a210dc6810fb235ec3cc886b0a6a0b7416f86d9043604d43098eea85df0bbc5da82ef06e2301a177ce55064a25745eb424ba63e092a0bbc2ef02ee1c36377962c8da70c94386445d8b2219ec22e46778d761bbc28a42ef9376308c177817711061aec37785150cee31c45ab86d319b2309c95c82bd039a1e443c78829064636249f58ceb0c261fde11c914a8cef1aec3778515070a204433b95251bfa13842c98cd68cef1bbc35d8515102219dc23a86c1040e4ae495a96290f221e54416881d10a61fdc91284b1099e0ddc350863f0b611fde23a87f70dde19d40978131111e377467e8de912c60fec309915b19c9223e4478c9f12c71bbc35d86211b7a262a447cbcd0a4e2f2a33bc6c10dde307c1038527256a19dc60e48118d1e2cdc5a88b23039a149c4088b4e9107308c17786ef18de334c6db81cd0a4e332c5a98c21179e1a44408c5552036223c37447f7a6c6220c4b142ef98461bbc0bb86bb0a2a1fdc17788111b6e183c5ab84e116a120465a9860f166e2d5c5a8881116452d4e6378ce119a63084408c1cd29b50bbe3fb86bb02ee1bbc28a88111b6e11d46ea84e105dd204635d81770dde14541c288110d861f643ca8849223e54445ab4811870a4b9c67047f78d7605dc37785151b9a1fdc4088b529b9b1aec0bb86ef0a2a0e146e684cf1b6e489423a81290d861e546ea84e1120137561c2965316ad37360bb8dcd0d761bbc28a83850d1e11d46ed96531ba9376e1c29653166d37561c28ccd16a13736377838518de2f3c6698691199936de67094e119a5366611c91149b13309c638832517a915762ae80e49aaf355c6c4842508423ed26c4d0c3085a3ee26abcfbb21a6109c862453f8d1e157429f42fb85f6065a68fd2a52a0646e2259c3770965339ea879381040233760948cc499ab0ddc99a91d0999b1f642bd488f82ce0c8c4474cc5a51e54844314c9f99aa149c6664c7f86424c8a632c1bf099930969b3939c98474f5c0bb46d3840e2d5a00cc0190da505c600c817097cf0064774427b803209ea09fc019027d048600c81209477006451d4ba780323a6a5ccc0191c2928be00c8d8893ab006470948e5803223923b2c0190ec9228e00c88a28c33006430c45478032151a122c019048926be00c917e933f0064795498b80325972003c019000d262600c8d568177006405d498380322e9a4b7c019236d25a600c899e927700648c7493780323c9a48dc0191e71245600c8f34921b00644c145538032154a1f1c01907c5239e00c8fae91a70064b6048cd803246ba0e5c0190395230600c9694917b00648f648ad80324eb2455c019261122a600c8f14914f006476c489b80323c3a44cc01922dd225e00c90e4910f0064722488580324552072c01901c900de00c803685df0e14a8e82ee8ff313b475e42d780321bc4b42417782ee0b5c1f5c68508fa1554a6c83eb277a0bac43b47e98c1a181c65a41778dde0b5c3f4847d0d1e15540bb8bc507711fa63a282d68f83006434891ae8e8b00648e585450f810b8e23e8e8d05c63832386c23906311b561a9823505524eba33bcc230c4237a22e0d557164513fe412942c862f136c38642d7957a0b5c33883170dde1aec1c291370b822a4c56184ff169e3324307867689ff13fc15e8b51250e27522e0c4ed0d761bbc33893c90f5a3b3c2064573ad6e309a27fc2070c1e14a42e042efac82335216bc2d7183632fc66287e9169a0af410384ff0e890b5e3f482d705de332c6688b4f1992183c103962109a65782177c6d50fd20b5c1c285290ae60bbc3fc860f1d851fe6a298cd28ae71fe43fb8529070a15cc7618b568ae714a464f85728ff314a46708b530ff220463058cde8ff30e14aa6964119b91f2e37786bb226e194c0138863275e07bc14fc24d28ca0a7c37342d78daa0c5c1c287e90ff21fdc16b8cd1169e09a466782072a464de216bc6af0fee0e1400c852908de4ddc377933106ee10d48d483fb05ae14d43e5858a8ff3332c67085292bd2288a3fbc60f0c0e2d523f4c3170dde1aec89b80b317ee009ca7c8f068dab309c60e85292bd227f2357c4cf1d7919de103962126f117061c29378862f2aec55e83170b82) (ReplayFast.packedGroup 6 0x229c31d4893a96a01fc40895d90af1204640889c515ee2a7441fc8c915611c9e57b8679153a2ac457092db09a651aa384c5e12c7617443848727156520462f0963b153e271c4648ab28f9f1f3c2f0963b09c2271a3e7c9c509c22bda384c5e10c1a2b522bcc579160d15fe35c857e8caf183c538464188ea13322e8c5e12c7614bc56a45798bc22c32257c47d13c10eee12b85e1073330444e24389973e0eec5cf8ac28287050c549434b8c461752178c47d0aae5ab2145c46d0a3904ee296853115a1042627387ce817319d435e84770cdd01fe03f80b90d320422099c39d07f201442574109832211d4273937f2966052c08486230c4a03941fb81030c4224bc610410988ea139c60d407f81721a5409d807f0c46288c2ea834b2c8212ec0718699062215e44f2407f8cae089c114813b0a6a27f405c85bf0322174433686670cb20b1417a82e505e254f49bf88931252184c2678c170b0601fc48a810924120c8473f410983223ab445388112616294c5058a4114b229dc3078d5480ff064429a86130b062d4403f80cd036e06f438481cb229a04241f9407f8c26064407285350b060b14335819100fe072c099810907e60dd42359371107d042660b83770712116c5b2828b0c824cc45ba96431a7101fe60b807f07e60ddc02d83990212116c5b2828b038e19049cc93311a65174605c865702761a542e885d51646188411486950d320c442bc8300964708a40c8814b097e12ec072956b1759174609d8657045202e42e886950d320c4418096410af1195e32b813a8f130d0407246578d2a02e434c81d922e65a1c2e8c191029212eca79899e8517116c145434b8ba20fdca7991770c6d0a2e60b8b65225d04ee4fe8191290204ec68686232d4647a431b859f133e50040568c01063904ee34a8789027619b417a84cc82771e2411380b91646224c2e88699062208a49e683c103222d3414586570cca12dc0909235240a0d2ca658f130e120fcc09d92090ff711ac73347099e2618ec1f986cb0e110a2e113889304524f3434a81912d5a13341a580e501ce2eb47248ead083a1fec7518ebb1d523ac47428e35035e01ac048828b1bad2eb695087fb16af1b2431d4b51864215325a6c1912966195c33294f302412c8e3c48227045202e4a40869503220a7442780370cd2301cb5680e500fe47a431b83f31c9236ccb5881988f1327f49e6917303b25284267869906221a542ec82ff0c260c8c8528aff15d21e244e649fd8fd202e2408c3f32d6231423f4c4eb16ad1d965e487e919bd1b7e33488e50959153613a8ef104f1050e2f38a9c817302e423a86750eca1a5434c81430c26188431189010b06429429a83230622153426682f50ff6177420e8021010d15360a186130eca18844808699062242941918bca82871b7ca9e8699062202e43b28695028614d460f8867097638220a1c0b9053a52d42ec822708ea0644a408037237a04c4258805b23d20bec0cc96bd2d46105a05cc1430a6a15343b28e2b2c82240433c8867175a2d444fe8789102202e236fd6411201050e9e689010d6615343b281430c261b7a480c90115951b7e7158679214a0cac5a88deb0dbe2a6a50ec5290a5a310a0a1c54d0d3213e40a14955804e4822480c5e7160d050e9e6854d0eca38ac34c83111202479487088530f72050a480ca1d12021e244aa454da96a189431186132cee1bdc3b28191164614d42a685430b0603945a6840d8c7604042064b23964652d2603c66909992f263f4860919651d9626786990eca2f246038c1f0c421894610c67508ea308c1888c20984717449bf814b05ea14849554c218af22f2a60fc475183717649bf8227053a11d40c881491833521401b4c078eca2f2423a84cf0d2a130a5e4cbb519791d9626786f7032252d43b28bc8979f1bdc5c6835297971a548b982fe979318943118191177203940a584ca97731bdc7b9863a976b179c26b8ae096af1bdc0c88b538f5a1d963b29230969b2d344804b519772179c60d49fd93fa179c5034b379b06139459b4b4d92aa553caf44b37875a3a72591c6250c461bdc0c889ae945719a40ec4a27947612c2512c8992461288e31185d8943b35842f38cda92ab331c2f38d38920329642f38a2a8173292c05c8c4e91070e2c01b481182561a84a72938f109216a43278f1a900b04bc51d427b829209ea30ec69505320a6c30e4799a5724a6496d478f844e07623c4c52d2a891c46097803682e304bc0b846fb8a5a57a22e0c613214915fe35a8c588ae752ec3ff967a874711fc4c54371815a0eb2096c14f02590c6e09b8ac885df0ddc141c4e51d39086e22991de826f05dc1778371026e086c14183a30ae631b450684e10df64a5c4238537063631aa2b9c573099e489409485c1144215fc2b688b08b834cfc0ab88b08ae70b0488f87890f324d2c424814f1192468448043a386e20a0c160817705de04dc10d867d0dee494c27281290ae61612141c17705de0dc409b821b180e0a0c60f89fd07461384a344283980e19f437b8283099e494c0948585057615ce16585350e221e2a141c6f710ce14d4a6881c722e9086e0bb8c2919c631cc10d8cdb050613845154283a9b60734515421b98520b04515821b24a604a499f828302ae081c3c7421b858219f49a594db029e4e3a09bc3710cfa05dc17788830ae6)))) (q (q (ReplayFast.packedGroup 6 0x24be4028039039e0d2c0c888a3026e0e1400c896b070a2f4c5e88ba10b2a0af4497496b9002597c8c086692a52543a402c0190d3220141e8c32107a120160e78699100a0d2c480d3d702d5201600c8ad10bca00e410e44bd96c631e44738c3087a308ec1c441cf839e0c8434c823b069700641c4423ba23605aa0e7c0192bbe073c26d8b9e839f006411d81cf2bbe3cbc0958b9e84770064aef80390bca135c10eca7116122a7c54488e71565085e563860b14c9073e01c8a7c80332ed400c4137826e2d2c3048b54826f182c3088cb48033006401c8699026d050e88f88530f72211c3cb867d064a085ca6d91d906a608ec6d081cf22e1006640280390696006440284bd069659042df85e700722c7c1a3896b1202050c715821d07a23b2419087aa86972ed4b2085bf0695225eb118f4f07aa43221a5c5e712d638ac57b890109ba289a00cd3b5195e3db40c896410b2e1a4c929834b00320d1c6e344bd976a201425e8b432cee225a5a1c039099e1a4c23a875324a5225e2f38039112e294c2f385bf1685225e4f984e3112d12f601c8b4d0c4212f42ec4b4d978e179c4b58a53223e461c5a64bc789ba138c2f38a4a977f436c36c498b88fa262a402c805176b1a64b20816a975b0aa43098fc2969b29bc581817302852d0e5138e2a94a732946b88b9118b6239e11c8216912f225c5fe4805ac82240447380390d322012473c5bf11ce38ac4b58a27a3ca211c8908e0f1dc6114c19688530f721e5c42491a111aa543c5e195cf29a20d4c0cf8ec692d700e454348e78d3200e42f38136912f2eac5df89e5163520165da81368a8f1ae435a8b30896f2d0c18344238a6214ac5b543fd978e55742948b7687eb4cbc40243df87ea428a10fc05900ba066203fc96b14ce18245a24039979200e410f869100fe1a640c886ef08ce2ecc60f854701ca18ec08283f3073e0f7c1888a5287bf19cc0c8814912de537c25b83f681bb22b49da40399792087c35d807f0ce61a640c8803908ea32bc06e83a70396481c4b7814907bd037603f8bc9007211d410f86730d3216dc33583df029203721efc6910d76376206ec21f0d7601fc339803908ea1a442de8caf0322289a01cc21f03220f7c5e4821f01ba577c5d984670322307c07280e700fe1a646ba889719e6108c1fe8ca70072017c02a84f9173e04ac7f78f1d1fd20f5411043fd843e2ecc23386ef00c20ff41084897843e1bbc06e8bb308ce064460f80e500fe1a4435d86730d320e941c881cb0c7618cc08088970b6a239ca488438912f16e45a6866909f22f3a06ec21f032203741efcda30a96225a06ec07f1792087c5d986730d761bbc60f85bd0b6e166461084230cd2577c3488699032235d45e28555175a13e45cf8bcf07be04ac51d8abb01ba3fbc66483ff19ad308631d92cb0879307e1a086292c792f26b20821e961b0dec2988caa95ab343c29a93fe94572c345848ad515de2be48968ae2900b08b414b8274898f2be42968ae2843f01fc4028a2b03222f245cc821f0dee13ac2408149098e15247924c0789d60fda5e4c07f100a28aca5a86f725f217ec15b8c1f1ffd2e3637b8f24948300741d38bc9195e19cc0c885b70cd2198c32e8a2684e31bdc33994b50c762904a788439236a09c49094a41a96a19cc9da8f6d0c4639dc1c89213148217725adc12f096127460e18560900b28ac03f867303222e344e8839b23e232bc33486630cba201425849d18d3201fc5158c07043e04ec60d8b8d040206442a386970622294c0a48b99182e27445b4912f2232454a4e8cc21278e2d6c370812b18be274209dc13b0a5a14bc566413b82762b7a610c67929c92e3610f869900fe28ac61085b902920c445c64c23845a3f74ac44c21832216f47f088ac9837306c56f84e1137d306e2699658843f01fc51593b50d2a3db460d81910a8e1a64188841d043d307e9da839f1eda1a5410885f72145175e34a86250452175a60dc057214530465af84d316b5301e6ef865d0cc619a429c949d0322151c3398dd91bbe166432e86630cd219cc0a48d0528cd2f3e34b8e5e95a313745684bcb8396481a5c6c66b17192f260c885bd0b720e9c4b741f18cd607c25d6c2d9163216f25cfc9bb0bca271a5c6c65d14a52d461c885b6969b064445ec5bd072222f20f8c1f10b71294e1818a5306012c8e34c816a95a3179457c4a538bee43e2515c69902d601fa10fc5970d2a19cc0c893572d8a087c5154a418d8a450470e863b087209bc90449fd8d220d0c2a886e893cb479442987b910921e8419586e120ce4b6a2c2c9150b09278630483ff2a1924be33d954d2262462c26788d988da598a1fac05707e9224e955863290f30e2c46944718cf21acc23848718c1a3cda206c6f708190ff60c888c880ff224c03f861307fa17442bc95bd071117461c488790cf22a74558832b0db2174443848798cf2178454f89c715660cac85295c109b6071c4978ae28ba31ee45e743fd9126184c03f87cf102215e437786290d2206bc4e28af706af2ac458081cd0cf62e34a6141af902215e437787cf0bc258ec46e88d9153e271c5598b090d72073430388790ba22b549ac94eb1b620d5c9cc9055047608e41fe81af18ad21e6b1d85e1138e2acc0e688110af21bbc34c863b0f960c441098a71230a081c81e43578d724e6443c83569193) (q (ReplayFast.packedGroup 6 0xc2c1a38b9f1d4a050a0bac39b0b79031e01c801908a60026004807f0032531c06387cb0af200e41a38b9f0d320c2c7528ea30287227c40840c78012006403f80b3083e00e4b208347173e093c1e08699061642dc7d980ef014a1ca43f38465088642ca004c07f049e00641e080390d3206441858143035e19cc5cc8baf006608bc64a841b0012038c070843f17660d3403a889f02ea066c10092cb018e2d5432187d4818f42dc85a8fb3084a03bc0638464833700e407180e1069a168c2de8c1b06ee00e4ae386a110921fb40cd8b552d5225320cdc3c1217242dc83b906b07da05047a4417580fe050c0d78673003206445cc8033192a106c01c800901c62ecc070834d00ea227c5d781fd2b8e08bc34c830b064218dc13a861314560804819833f134e190a004c07f035e0024190911a801300e403f8143035e00640c88b990066325420d810b0d320c2c1908b8d068e073c15988a71836066c0ba81db04024b2c0ca81b700122d543ea4009a16e42d485d903500123eca0edc07f0d3200e40a195c70d4221243f6813b068e00640c881af173200cc64a8baf045e0c2c19085bd0b720ddc334866b182628ac094903309422d544a641cf80fe2e3401c95c7064218dc309899d04ea080460d833e835f050c34c803900fe0c2c3f481af05520acc0ed80e117660d34ae38c170af2174409d83bb0ae21a8442987b9039e0cb430896dd1611073e0e790b683b701fc0a181af004e0c840ed824b8d763b5a0edc143035e0aa42bc8b8d173e1c2439341cf86b215bc43341af8bf618ec31b83bb0dde184c0d78578828700e403f8143175e073c5f78a88839f01fc5d780390c6e18940ed414380fe00640a182b5100a050c15481cf0c2659045cf90a510be1c2c55c4143839e184c03f96410b7e093c00c85fb16ae18ec362824b173e429442f8ab915fe2a940a18b10839f01fc34c8039061618dc15981cf0bb218dc03f82b32c8216fc1278039278208ac01a81df082e2e7c1a390b7216a42fc84a8447055d06fe0df86e8867f1a844239121177e1f52125c4cf00721a4c2ed41db84562a220e7ca230456167c68641af9232429203fc07f0cea116c37786bb03b6006401c869927ae29041e889af0ae21fa40d78b650d1e139c23a87cf061e092c84b8b6f21b24b9c2ba94da835f0e5431d92f923520ada03fc45b003213ac0d7845b00321bbc0ed8039067e033431d81010552478409d8c1b0d1e0ee429a8555083200e40e7867b225e01fc5af87b7137a18244e441cf839e4b9c3ec8bf3178215ec4fa433f88b61bbc0c8833f258e18ea19fc6ef2a06246c19f41af88b6006427581ae93cf554c67a852b1a410d5e61d8531185d06be0ed83bb035e116c37781db0ae20d5c4e241af88b61bbcaec861325f2076c34781ae8b07325c2968c8489d706442a58bb31b4613ac7468bb90176161a1e8c6b90d6a4afc1e8445b83b62c5c00c89e71482160c5138b6908b6305c0ed80390c86582a520c19123e20e6c520866916b625ba2c1c1db0b062c5ea5a94a30bf5160e60d8582962b27c426d8be294a707a44e04583944e04ec2c14a2793ce00644fdc53928ba575c6ef49e783b615e44f381db0ba3174430994b493cf076c40849af953a178454f491980722c7c2f08b16908b34ec26d8a5a8fd32ac42f08ab28b831ad4b3e84d31ad10d2e69d84d31ac9073e1a581ce8b07076c01c93c700fe27ec10e90db1516470c52f4571ac762bda0edc0390032076c229c69309ce11d43a9964e83b759042298019007206440ed949d12323db410085710dee52d497c8a25099e160ca1987e88ae3076c00c93b5071a5274229819119e2325442288ac83b700642e084cf0ae248c40ed88048ae31704229821300721a641858347173e42dc83585712b191fa65f0853117d105ce0b989e68b071bdc30986230b0614d44d745c180321fa42e0496b92d62f6c2988be292d714bc2968bd8909f12bc23e93c5290d1706229892f173e00e42e0884e925f418c57f484faa6e213a42fc039151d114e22987e90031114e00c9641220a114a422c5f71511114e2298b65182e006401c896b099e0fbc1fb8ebf006a0a74ab18daa8c8724bc57f44538072590400c949d173e190c4228ab908a62bfa422c0392c820064a4e8c17108a2ed4568885f09a629b4305860f1ab9190e3088a2716864d343218b4a88a72ba4269845290bf27ec42f93c693f7447c42987b91dc654c4b3d44538cfa305c897911f1092211c8908453055218dc30994bb14a6555c3038b9a88a7447c42987b91092305cb3d835314a6555c58a416988a605a20b9ca1913a605cc4fd485f90be2c6c3038b1c90bf182c3078bf8908b2e7c5b893c710be184c267853510892ed63b6954119412e7e01c8b5515722a941928a8e9727182c6b84b6f96de2d0a5b8c67916aa47025b7c6110472289a5aac03921b52d3631285d89697305c01c86990c22289c3058e95225d2d0e01c8a78961300e453f4ad196e22dbc3058d3495131a4c8514a278072297a4b5c039278e44bc33e8a8e8bb753cc2ed83ef1b520ec2497c4d315d12016267968a8c2300e454544bda96a18a437b863b230a0adc6f18f3308190f4635c86b518b90d2e30886091725073e68a84bd17b9006600c869907a2073c34c81910696228c0b5892f27ae201455d852f1581) (ReplayFast.packedGroup 6 0x2433e869f1092468426795732449005634c830d002e002403780d9142213ac2698a152b7a0d1c00a8ea31d4a227a06cc699061a19f406c86750cee227c1a380151d49036650a84dd141a3f5ca1f9579142d01be33e80170012136c27082bb00de13ac6418c092b7a322492c869f0666054c387406f802e1384271869901b201bc190812d0475036600b84e30d320c6c06c812d8f3a19d433b889f209a0d1c35e960500e9036600b84e10cfa133c0048c0d057a0364912406f9fae31b200bc0171516005c4e48135025a002433e869d10a61ee442487a12342005ca878a7300de2a8209ac12d001219f434e88530f72214440988492342005c34c8ce72a1e531410081c9061e24fc09a8171028634bc66195d319ed0726004867d0d3a21248d0812d298a005c34c830f15ca002433e869d1092468442987b919ce0c8433b876316222bec581847115ad04b655a8017802e26d409680170392182c52f41c98012072453c87771501072600481c914f61ad400493490d4621243d091a11096297c53c82bd0db64ae44f2831f025208045478167239e3db453f821d00c614bca4a8a83150a11b497d41c9950e54d452f412d825a002419080170d320c3c09a95bf028607241718609028257a45ec414186420502171c699002e04b4004830f026a0c84adf814310220726190896b0283531c11d412d802e1a6418780090d46212441588190d6a2a1c30385932caa442c10083770fb2174453f93bb0a5e209453e8a85150213c442740178cfa002434e8849234211cc00b812d0d32002418781350cfa1a7442487a1234205040e484ff298a29a4a258a9683930504004867d0d3a21248d0835882831a6400b8009061e04b409a89011eda1bdca5a85fb2ab239e45dd814102020d9a09ac6731d82227a096c0090392005c34c830f026a0b8c34c830f001204b2171cf6d0ce600242dc8ec10b7a14e4334865d0b3616641cf88db121a050430584a0826b005c1ab8134833704c4097896e826b005c7b6819b026a002433e869d1092468442386b5043a165434188d9270104d600b81750d3208ec365816b1eda0b8c0cd86990d1e002433e869d108e1e5c42491a10d6a0c3c10e859505764e0442f81291c7a04d425e84ff936e239c4d94135826a12ecadc82de897b31440e394db18c2090a171c0090cfa1a7442491a105c611ce100950e85c7002433e869d109246841718359955653144dc42e38336005c34c817502d60b8c1abd1cf243a04c4097938b12dd0b8e00486b50e064d242bc957e83930804941419b8d32005c19095bf00120c3c0cd8321061e08ec88d8b99068e01fc8d39547022a30920cdc321047605c67b6824f02822ebc1174143864208ec0ba8b9907362ebc10781708283168c1e090e30b7a41b48428e3d1eaa050486e412d89f2438a00bc12d002e13fc004867d0d3a214c3dc8847224221243d091a12a1e07241ac86f7028615cc25e85031a71050e33e86b516c244bc4f3835705c6050c473869303350d66ac6835b0df6140461d41c9aa1e080435a832119ce54041ab92e70c12557ca628a30825b121c00b84ff001219f434e88530f72211c3cb884923421ad4a8793810252012492983590cee339c09692e70c12341c5188d13065a465a096d567178655a4a68812d0392292a00bc00909fe19f434e884910324404885882b0c0e211c3cb87a123421ad4897951108e6005a42fd1a10576587a408c6b5269113fe0048ab10cfa1a744248819102220ac30385932202442c10083770ba213fa427cf031d72227a27fd10b06ee19f4427943f155613fc554484f95524eec55348119562555488044c5895e150c38b84c48eef04ac9c947638f56139475c47038c16182459c45798d1e1f3c2578555029a19020cdcb8b03362e42281d4c514b111ce303911f108e1ad433e82bb087e44ba1acc0090cfa1a7442987b910921e848d084730d6a19f49c0812924a60d6c28083592b922cb21adc9db2896281a1acc501189e0d648cb835b163d14064738325232e2e02239c0090af10d6e3778ddc802f013489e85930d6a19f415d9381040a474417083630222005c381877708e61404281915b222a0d6c14692e28abb157c2ae420b8ec6082a402c177198d1d1e10083770ba1187614b861c83f30c840fc438987121d1a08dc0fb02351fa632c8dc48fab03a4516407d888a01f2308c0f90c21075607c81d48ba703c42e947cf806632523dbc6f113f91ca62cc8b50854b023c152412588f20492028c6c70639013e00e86c70d7a013c02882fa8c33129430c40838d6a459a034c06901051c9e01988748e171a24463407b80aa01ea217c37b085d1c2614b887a8e0b03dc753400b8346002a03ec1a300f918462218e6a83ab068c0ea45dba716228a2e8cc7f2d1245822bcc6a31092468440c86b50b2633548854571a18e433c1e190dc89d713ac26d84d7141913ae50884e318d11286004841919e24d22232d4650bb1116e4a29348887f164c977848b0e09101635e934513150f466b4852d1a7d0eee69c852d1ac10ee603a840509990d66627852718890cfe61b852718710abe3788e4a83b7390480c41cf89e23a720d7c17d0b0d066e30a8ee28287150c42740c79d162c5203fcbaf0033165caf68a888013002403f86770032002452080c70cea01fc01c86990af2))) (q (ReplayFast.packedGroup 6 0x16e400a86730d321974451401b85c23f5c2de801500360b8434c86ef0b720e7c1118ba30c75088e3488673114625ba00dc01b05c20e7c1bb80090b723f84335865d08b633c411184a088b719cc3e78241027d0b8659182e10d761bbc28a8fe106420c740568ca685c300545918691003600242c482e10832116c2dd91bf033604a4037897b1fcd116e00a8b230b12006c35d845b099e228444b445b8d320c441d383931646006c00a800908b6072c34886bb0ce611d43ce82a382920a8a22dc97b08b50b863e7936305c225bc37d80b90726072a2c4c01b001216242de8699147e0ddc25045898d32006c27c90891645128635185890941006e00d95bd1195006e46593d7002a232c199801b194d15168e585451199232e34c816b0dee18cc792845927b9228e0a483111145142635c86b51879088e1118c110a124aba463c0e32365066e334819b096112de6bf84b6914719a43318e00912f11d45e7887b874e0e4c17142fb803a04c417d445ba6c64e9422d41ff858607fa43ac3a30cda133226fc4df2371219e61b812b1405217e2dd819b237d213e082827c907742cc85b83cf1e9120de34b866f09920bac03a48258dee527a408cbbd15551e761d3839305c62e8c008455d9766157445395608b4b29b42968a6884af095c9a440118132004209fc96f027d00460c880950021095e2d282568f2f30d41ff8c4a84ef36541fb4011802209da3bfc02d005e16823bbc3430f111dd6348830709761ba23b7c1f31d951d8e11c8083a69a4e84041474789c2449a387c70f2c691cc626d8a048e1f149c2978ace8e0736542c645c380ae170c04246fb9bde16ec04b896e8dcb115c37246cb9c5e36a42d0469d977608643734631836a1ba2132c03f04c9170e49e82fe8b8314b462745aba9fa18c22c3c5312aa1119697b84648af34d9c25d8f3e8ae75b24633448f90764974998881d091d154e0108035013604fc38045438a8634dc1bd837f1a21150e1be837f19f1149648482391271148e292953f1d41142635985c08a07058482745019bce0d844e884cc882712bc209855289ff232c80044718d7a01d46e3847089d7533c019841a89bf06f426543a3906e0e8c01b435987b60d62262c4c5139613744e144c589c6137c57e44bd8b3616ea209c41301c912462488f3a82b342040ac8ffc8927124c2e285c721a1124e83d85c3210d124683d83cf20fd120e02f83ae88e703ac9054471887a1c02229c4832201100e3bf876b07861dba1b3c89706cd0d8e47a836328763d3a1b3cf5521ba0f3c8674363a1820f0c7a5436181c64a221add0f906050d661e4903a869720ec40e837f0b56192c99843338a961f02186c6bd1f990b8e4b78bca85c30e9c098925085bf1bdc5a941afa4a621b42a181ae802f11dc00b836b0a450abe956899f1305088e33d8679069508764318c7f052a4642102c6912c89072635c880082e7150c23e94b282e31a7c424884b10320d820a1c59325de1d1c880412d892634aa088c93f114e142407240d9973208ea063d13d22b64454146877480df4d8c4a2401788ee414479f4015802e005403789f709c6136c2708bd317ca2fd4736828308a62f7c7eb837717fe53d45fc406f802a005c26780090cfa04b450c869f108e214c89087b901b228f42698a4f00de29749d58e0f038e14d42c3406f8012152c74683231a5a071c2c34015802e002400a806f0222050c4f989ed09ae27a406384cf2b7a27e40b894970d32182c30489cf028227aa0b8c5290a6227bc4f5886d0a8647840bf8586828701bc00a8017022227b426b89e9018e0024ade8d4513f1044600a806f0d6a005c2678009022217f44f58609099e17f44f58475244a3f5c09489e91fce137429589f1098a27ba088c01500de005c267800913e611d49128111095501be00b84db00de0054540406f8012005c267801509c6138403781431fae48949eb8bd7025252b45d041439fae2f32037c017099e002400a84e309c201bc912812905060ddc9eb946d17fa52b45d54135a4ae49cc088c12906ee51b2037cbf1179a181c229943f2cf22fca00ac12d01b2005433e80170012044434f8849108e1e84890813500de050ca2589b682875a44ade89e32976184c30a950913b901be00b801501b204b408881350cfa002434f88490f42206435a806f0286182c398849122160d6a0a1c0092d22276cade8d4513c501be00b80d9025a00240378a38826b19f4004869f10921e8434c89d728964bca088c12d01b2005c27581112b7a286c00a800911c621243d08172825b03640a1801709b613840048135187219f434f88470f2e21248d0812c8287005c26d80d91555044650884d3142901be33e869f109246849c09283108e1e5c15d82e1022100560048017002a050c03781710cfa1a7c42987b9108e1e5c42487a123420c8415d950f2702339c170820102220724339872d2a0228044ff8a0b09261824a4b41c98d6a28e451884930c121cc2088c0490d3e212441586b50b2644f49778205107a04441b184031c3505c633e869f10a61ee442491a10d6a1a649c08ce70446182439884930a5e28da0a1c67d0012005434f88470f2e21248d0801701b204d409684e109b630e209ac67d0d3e211c3cb82c1064a0b7c0ab8d2c825b136c267938102a605745e19333055e310206cc01700df) (q (ReplayFast.packedGroup 6 0x216ca24955b01ee068c146821a85e300e4a6a429d8012525a128d4a70836529c12882630c6d094614e8251047e07d471094a701364f141649401082d0b26107820d006d0ae6184868b06210a762dc93d9294e542c2cd82510a3608fc0fa8e2102d616f41cf8e3884a32dcca5385b70136105c07180d108aa005c28f925f090a275415b423f8dee18cc9ec84572b5a16da113c9cb1dca26da091c66f03e6048c4c441ff956e2a8c1958b1283eb45b42aa960482f301ac049844924c902be08a8da91475007e01080af087250048a089192b0210f44a281791dea01542d1848307f64be48c296331e263f240b3851b0b1607d436680550b4600841bb801f03fe5904102869102ee168480b836683ff18cc30981ff13c2305c11f82270c9a0b243ca86c30ace2bea11fc60f14e5089e60b85b11b9e205c1e885672516326c23d8c5283ff181c8ad882d1052205470f8575281a29da0fad2092802168c96681f529b23c94343967483eb0c6c185836682f3008490485a309061bdc4218d3081e7002403dc0150d2a01ea043c06100b60c7203dc0f300f61a641888179064219d444f88250cca107417d891f010d05e603d80f32ca207d41bb867702f207fc35e817901e619dc0fa837700f659440ff84fb002a1a8c424881922161a6418883210cea168c36784752c9e2e9417883210b7e1194867854d081618744c290d7132634c20ffc6a310922064885885110261c3c0b8860d05aa31ec6848a331a360734b3241f580f60da2079c5a302f22d9403d80f303fe168c4f086b5044e14bc295958d2af607d42a28a76844f05c4259934883ff54d453340f38d32168c109831120d901ee0798321031601ec34c83110b46084c836904f2aaa275c0e682832b1901ee34c80f30622168c190821303161b1c00a8675094e12a45d2807b20da438c7aa850313ad03ce0978131002a19d42d1869903fe129c18880f31a962e9410a83e3002a16fc83682270fd22532113d0e921ae113484c8ff903c654d411f40f38d32168c00a81ff094e0c4433a813106ee04a43128ec1174a39fc8c8821500f641b484c90a71eaa09440f180f328da1e0a03dc131229a021c064807a83ff3a740bc80150b461a641888227005e035406b95bf26ca07fc2c093cc844f129400a82270262352c0978675174a0a7401b4227802a05e434c83110c42188c31286750b4607fc01a859d0e8e093411380cd127a044415c83750aa60bd46d542b98c420c043338e7f213241b485390bd2aaa29dc128832b14c1089e31186250262167401a84130e020dd20ffc4a503fe56fc2788b3683ff04bc098867511ca072c01b8983044e1774b6d952c82f319d40ff86bd08ee4d8c8de801502f2260c208966082f307fc9b1801508ee46f44cf88e502f227c20ffc1ff0cd2163c9bb86df11ca133c2588377057207e410091290d450ae626782b90c1e509a15cc4cf1e42442c53941ff88ea46f450c937708ea46f42d1801503fe234c26786750cde260c15c8125025243ec3514a198d8a1cbc8bb863a83ff19d401a8ba5044e07fc77a82198c46177a0ffc07517ee086410981fe942f0024a2c4a15872e05aa465c52b11952846100881a941b002434f4345819e03341a2472587861c92227d23d243e113c5d48736941706d40db94d893eb06644fa8196941311ac4278088940f2ceca854a0580ca01ac7a64a039682584c5c04a01a0f6113c84149ff8072216a292c52513550bfe8a68057239a0bfa4fed1d7242209e24fcd32904f127de1cf838d13ee22b20cdc39b033616da139c27308750a8e33986690cc6166434b81cb054600da4fbc149139e28bc11645bb8b3608342dd49f58362210a4e7c697139d0a2e1fd8535051527ce33886bb0dda44da4f8c2c528fd27be1cd9386824316dc2dc806102410e96602961087230e441d281ca93db34f42968d6693d72bf42968ae684b311845fb837707f609624f4c9e915be14a457549e98a4e47da4f1caab0a5a2aba2bac2070b4915a61958a928acf15d42b48567207d15d6820857520dd27861038a7293bb26f41c089be93af081c4d949cf858a36ea4d7c14b036e358c91d49a7a7ca106a4cec4e7073a21e246fc13111be12c21cec131073a12c24c5cd6b0a5a35024b5c6b90d6a2822322cc870a5a3272247c48f0c8a191c9cb85b092132944484490dab4e036a0ecc76725ee0762209c41312190bee05682fa929b313497b82fe8c5f037c070862e90f321e449b4945815e51c248cc0af28dd242664085271905234e11888d28dcb53748dc4245848a1b92480ca3b0e8f00d4a3c47318e8e1cc461c48558db6215496b48f59c5e4f4c00348e79c6230021cac2a90bf5075e1ca93fd09e24e1c0eb858d1c2e062421b479d8f3a1a7a063c3fb018d236e306838102e305c431f863d26b523667f3863d0c9249622d9c5a30b6523363788f528b57168c2d54413805e104a0d7c4e5035d0b7e9bb82de8bd348542f444798dee4f3a0ffc59f03fd08c623c82308d371adc34d48cb8d6a278230cc12f0c3105a61498168914703e46c348a18d1e49122f4c2990bd101ee1c5807a8967133c259479da5de2124423837723f51bee298860d0fb116ce1c0837d100916261c085b2894351cc1db445bacae21a2186d5cd27c90b861038a7084470c84186401b9eda0b8400d893f1732) (ReplayFast.packedGroup 6 0x1541f684b9083e109483e836b08a20eac81284a9033a3f4c20a81ad210d12e619f810520ea12947d2907f20f6110c16080e7097241846c981ea89730cfc03e82c11cde39cc1f68055097212ec25a8da9060619bc2da8e630eb258bc18d433f894a3e9483f907b08863cec2ba833e8b0741fc07387250af71f8c930861e84cb41d4830826525d607aa2bac41f00fa12947d2907f0acf109483e842d268241e22b2d025098f505483e44a5a0fe01f483d80fd1e7603fc82184698976174c7fe443181fa3cec83d82c101ce010403c871320fe105e90f861e867f0b0483f80e71bda36b203ec07d04c741ec12dc0cd019e034483f90830ade410c44d8fa504b641f413180cd019e034483f856f2086226c7d2810720ea051406680cf01a241fc2b7904311363e940818f3b088a0b040738d9304a9096e83f856f2086041c83a80cd019e034444d8fa502063cec160825b2bf2169a12dc0cf028b093c12d8253067e418203ed08320f605147d2807d2086040c1d7c3bb075e41f21ddc1031e7600ec83f844505824c4c131d07f01a2107c21695ad20f101f6046806b20fe0b04451807d20fe1114160811b1e76041483a828120e60eec3f187e124c249e413188b320f9098e83f80e7019e06b40f59061227e093c05241ad883e10b4131836b20f1046e0d1907f088a0b0407380d102361f8c4038463083e1094216907d20f2202c9f7411b807601cc0e382c120fe498494a8daf0fae1d3c0ad90811fa6045430f891120f101f6843811b20ea041c821806b058241fc0d688690fc61f7c20b88030c3601f220bc2c105f3498471641ada086023483f82c11145046e046806b20fe111416080e701a203347378e73050e046c45187e30fc21f7c821929524f217cc0618da7020609940d69077204a3cec1d78ffd007641f408e80a1083e10b40a6907905f210c40f98988828b41ec8418145210641f41b280ff2086068c080907500d641fc22282c101ce105c83986171d31105e83e80fd20fe033c20b826504d644fa132cf3b04ca418220bc36520fe1114160941e828b040483a907f088a0b0407381450e261c7490f87e7082e118c08d835d083e098c8434145a0fe111416080e7028a11a220bc2c120fe11141db414581fe410c035907f088a0b043f187df24c2051477d800a828b040483a80d1050e0a048439073028a105c01a9464828b03f479d907f0866051483c4413a52a36b21ddc2c120fe039c23443af9e7600ec83f844505821094989433fa27e41ca160d07f20f60f34842421b87d24212106d14520e5074625d874e8277410c79d874f02b61c5c7e9412d8fbe3d1200fc9e30b4a04b42bd801f067e512c3d191810aea4ae2096c9e3067e15ec09689e90b4a24bc0e884a32a0e131a096c9e32236007c2bd82c1067e1694b2084c7047216543d88bad0435007e106841313d224bc120812d0de604ec19f824f003e0e44503401f867e15d400f85c10b06128c252401f825a2db488891e9025a0cfc127813b0de639e4055801f235210e420885f5075d04b6096803913d504b609d833f049e159409683ba8acb27ec0b5412d825a0cfc2b28567057a323c4f64565aa6a0cfa096c33f0b06129430e832b295a159409689e487770cfc4c595350775104e20989e90072188c4f54413882627ac4f48623916a49ea209c9e90826131c2aa93cc882719ec34f88490f42468419f89e913c615ec95c8413064615541024575867e093c2ba958d0a5a2b822e0cd5d0a5a34d22d2cafb0a5a2b922bdca9b0a5a2a5a2a2c0392a6912962e08c3a867f0cfc09d440f899e42221ccc197046a452219fc33f07321694252864487330cfc2d28399016609c42bd832127121514100886313d210e420784af114d1516360912a873309c42bd85830c3a15146278271073213c615e86a32726526427888528a8b14b43e585448c3b34dc2968d5e8af700243228921094b0c842b384a50f96262a2b3cc3f0a5a31522a6cc1f01c911eea4e816a86330b4400a41d1857a0cac35f86c10cfe18542ca9311063221ac3d0883d08f611b40e8454584e20c842c183bb094a30ea106ca810a5a2a1209fc20d041e04fa1feca0b03b90cfe33886f30a8a0ff443986bd0a9a287419f454d90e61aec35e8d2912120cac2538cf087fb527c1fe45458642169228fc6c115aa1b5a1c8c68b0ce21af49da8597072257d2182c1cb060909c633980b304e2147c89b86630ec216da28fc6c502830c84933814084e302cc19086730282499c1258b6d0f3e1ca403a8ef504e25a8a28dd4a52375140e6d8913b0d86071c1548795251e516c43144f184021ee466e44b38d721b0c3d3881b040244ec72182a9046a0c9a253c4a702521b6c3c591a125161ecc36a8e42894f02cc190928f032e071c72d44a5865602cc25287b323421e8436d94b925ad129630092db038e0aa4447886302ce374a1d2d1c9043e12941d28214876704ac38f83b2894b239c1094485802a23da241c03d1d0d114628c89d8882b010c087808f00d61144143874325fa1d4493c816f014213ec20f841488cb560c582445597262e42209d0672ab5102e3619119255d0f468c686da85bb1a0416e879b10690c0615d832d2c390bee296812b09aa15ec8d087ed0596193c24d42f58c1608e432886da8437182c36940f78656178440794af2a6a))))) (q (q (q (ReplayFast.packedGroup 6 0x3c8218e6f210a064401c80ff006a0dac83e907b01465ac421283cd10ae21e41c78cb681ff017c2f4830481cf1c9c83e8eff20f502be04d907b1cde39cc2618a3b04ca107c9a040a5a6a6240204fc00100fa41e42f684911f4a000403e90790bda3cec01d9075013e418418992eb1cb1027e7d2800100fa41e42f68f3b007641d407780611b5a1c5493c87d5013e41cc12792fe81470454488408981de364c050407d800201f41e083db01123cea03ecfa5085a0ddc00790431cde01f405285e9014502960079043008a10b40778d931c7d028e83b80970132026c8129073086e0c54491407d80fa3cec83a8fa5082610b439187e304aa07ac6dc824f04a64184106908680fb3e9403e805320c242142d4907b085a011c1af8387082e1ef2022c447088a421c48a9082801f00040078f3b008a3ff40a78d911fa501f6000914c80e710b438d4045a10a003c79d8073008a41fa039c00f1e760004840815d105e3f4a022ce3d097641ec83c9083078e20cc30f403f88d63e92007c073038e058484081d1140241ec0ad8fd30e9e0454078891120f24ea40208ef91cd1002e046824728ca093c843809f052649a2000c0011f4a040483a800f2106028c821907f0ade1114160800b1b3e1d7a005c0011f4a01f4080907501fa003c84180a32086068c83f856f007e039c06681d503a60d4483b82f30275000600790830146410c83f856f088a0b04073808d082a118c3f087df0fca49e43ae81d501420004022803b0016418479d850720ea0aac05240a3807e034406680cf1136041c7d290750146093c129907303f6091a051c0ff0e46033406780d111363e940818f3b007602bc83f80e71daa169c051907920fa107c9f740ff819a033c068889b1f4a003c84182c124c241ec12d88b3023502be27d800f04c602bc821810301fe3e9400783af2105046e1dd907c815f03fc7d2907f001e420c222803f0582039c06681c70ade068c08d9077015e3ff40a290790a7a201c406924b0ebe370c0e98fd30e9e055c0329080828b10b4b258e3e8237003c841907f0ade03fc7d2814503aa0d4483a81051e76046c83d4145801e420c83f82c108b503fe83f800f2106111401f80cd020203fc83a90430ade068c03e80af20ee0d440ea8757100614f2057c11f05e6053203ed07f001e420c07f90430ade03f40738ffd0e9e172c3ad9295015d01961f693c2801f41fc007907900ca01f479d95710e26048e90f861f20f50196032807da0f6003c83c80fd1f4a011c83f842d0c3e1f1493c83c480cb003c83c803f20fe41ec221807d023e12ec740908105e61a9483b80651f4901f6007907920fe41ec06880cd019e1d3c44d8fa5085a160a007d07f00fa003a057cf3b05824cea007c03f20fe03340578123210212ec83d8ffd028a003c79d812d22fa410c8b185811bca409490085550f75003e0a2907b0582039c0668105020641d4821819f001e0a1c140908720e61b8c8eb41459c7a00fc79d81511fa604644884123815e133c01f86610cda132401f86610cda0bcc08f968c815f00fc33586610cda0b0483f80d1019e03247378e7320ee01947d280af2086040c4558f3b20ea0a140a29081038a069c812907b067e36bc389921f004622cc1ae907d08a2048c20f8264867f057c0be8fd2838b3cec01d808d0582039c0e24145a0ee032406880cf015e410c4559075050a01947d281031e7600ec04682c101ce12ec7fe81ab038902be83b80af1e7601540a281ad9c7a42020a2c0af1e76041483a8351050a06840328fa5011a00fc160907f019a03242bb814502ba055c7e98ffd0e2e41ec0e5806b06ba12820a2c08d111a11ca057c1a100ca3e94160907f007604b484085770fae1c643ae853a80cb0b0483f80e701fa040407f8f3b20ea410c1a881a1025a4204057800300c904b6234907a815f15dc0b087a90fad00fe83f803f00fb110c83d403f828a3e940d69081067e3cec07f904302c241fc2bb8e87075641e40a28fa501fe410c19f8f3b00fa41fc0648e6f1ce600f401f8fd320c241ec2e98ffd098212fc057406580ca1c1409643ab835a420419f8f3b028a3e9407f904302c210c20a2c1ad210241fc2529079028a1a9483d4145882a0324068807d019e0eac82188ab20ea0cfc79d82c10289129620a80c901a201f406783ab208622ac83a833f1e760b042528145828a3702252c4150192034403e80cf0756410c455833f1e7606b4840907f1cde39cc0ac815f1fa6045426084bf1b5228ec132907a882b01f483f841f0acd0eae19f8f3b007606b4840807d058241fc2bb87d702c21c5438c92790eba28d4812841520f20eac20f8425098d105619f8f3b035a420401d82c10fae1c5493c8e3f20fd0cfe83d80fd1f4a06b4840807d20fe0cfc83c8415083e10949a0907c882b41fc2218103208606b484082c10c221f8c3f0926124f238941e2c0fd1f4a0eae07380a0867f040c82180fd1f4a41fc21683c50c2106b603e907b094a3e9419f81ad20f2041431b806b20fe110c216841520ee0b0407383ab211a158c2bd8462882b040c821810520ea0234160907f01ce0a140d08706875741fc216844300d60b0427d83ab204a14644cd907c8757011c83f842d0206410c08290751aa60a142fc9076835b0cfc0819043020a41d42528fa520fe41ec03e80e701a2) (q (ReplayFast.packedGroup 6 0x420483d806b20fe0684003907d0126002c70c404581f241fa014c03b2102003c7e9800b20fe15dc01484831e7500a601d908120fe000484180131f4a02544439087007e41ec003907d06ca421495492610fc600a201fc3c10ef100ee841803f0076004c0228490808f21943828780808b1de47d2403ba10641ec003907d001e00ec7e9403fa0f6001c83e800f1fa60f0401dc4bb11663ff48b28dc2800f41fc0039079001600fc389957100763cea01fc007024641e201dc013007d001e00980071f49004e83f80ef001e3f4c021800b00764204022907907ae125471f80730e46004c95e40458076420483f800f1fa6010c83d83cb0886022420f842520fa0dacaf9907f20f6110c840800b0002420c2b58e870bda3cea01dd07f001e3f4c021803b20f6011471e9078808b110c21683c3011100ee83f800f1fa6010c0058f3b1c5241e4248809f084a00ec83e4007800e003c912800100b610cc1b583b101364c9c0228077278a0b244b785b8808b10cc9a04007800210cc9938321000e498c47a84e90475001e83d805b08660004993836b001e3f4c00583c107da139c79d907f210a0ec401e80f508862ebc03c80a3000e1c4c3f1810b243e01940228ffd09764f1201dc36b0136002c000808d00760f041f6907b1e76281483f908501ea36bc22180a30e261f8c90f83b7077a004c249806508ae3ff425d9083015e410c05d8740807741fc01d80471e7500ee077803b20f6110c0078fd300860dac005917d00f21d4438987150e3a487c93c87e7076e004c0328ffd0976420c0579043018640940d493ed014213ec20f9598815f15bc05740c386d641ec01d80ef0016003c7e9804300f21c743f384430e26487c1db801300ca3ff40dc84bb210601ac046809b0002039c22b80e5017702ec13f80c320ed039e83d84430016003c7e9804301de01e4389921f077a124c8424065801645f48b184431bca1cdc812908306621142023c00111f100ee83d83cb035a1242007c00f1f4a011c0c78e6f1ce6484a007c0470ac6039c83c800f1e7600ec8218065204a045c83f80af07ca244484040af81d2002c6d780af0e321ce484140658076410c0078f3b008e158c0058a350eb64a542488dae8077003c79d803b01ce41e4023800b02fa21b483f811b0922027c20f8425083641f2007c00f20fe011c073907901d6000403290810ac6002c83d83cb0886036c4178ffc81b7067c2e580db0ead03ae077907e81cf039c07480eb001e3cea073c0470ac600040738f6520fe41ec1e084430289039e0058f3b1c5241fa04fcdaf01d23a22023c09f2102011c83f80e70aee09dc82140e7813e421442b800915f9036e90f923d076e004c94840af81f2002c01d8daf0e2a1c6493c875d01424b4451a841f0ac9028e79d800b1e81027e83f8001013e036c00580a320f255c438c875d208603e47148fa5030640940ce81d30ade04b484140a3a08602bc0518ffc815f011c83d83ed0ba63cea04fd07f008e0f0404f907907da41fc79d80f520f6002c0c4817d1f4a409401d8daf0e261c540bd927901424b4420f907d1222028c0858ffd034a113c0b793392105027e04f8d951e75027e0058189013d011ea128046813f38a47d24047813e011c27c409fa102011c42b8a3e80fb38dc83f4047a0f6040c04f908120fe121c0058e6f079611d40a88115027615dc2b59043210649fc0c4872109823cec7d28895008e00ec03e907901ce41f407f80ae82a311d404f908120fe0f2c0818ffd0996132429a86970d1e054479d927f208615dc1f88cdb179a0cdc15d82dc82a3002c8be85d322c6410c6f2817d204904ee04f908120fe0f2c081800b1441011e30f8047085a2432081c09f07ee040ca1f409f89ce027a06dcd911e75027e83f80db09d2027a06dd07f095241e409d8487001600047b28f3b008255c438a87bf01b641ea09dc3c320f5027e2549079099e04a40058429085a10ac7d287791e760f6ca318a2880fb0f4c1b28449283e36ba005c00b20fd003e6ca90428017002c0079043000206247e9807d1e7605447fe81b303ba002c007904303123f4c03e8f3b02be42040c68e6f1ce637fa03ec46b0015011683d88b3077a41f4197849280173e940079043008a06dc841807d00163ff479d81511fa606d483b809f00ce03bc0468e6f1ce642140ae818b1cfd01f603e9079020700042f6404580163ff404f8fa5001e410c09d815b210205640a98f3b1fa649fc84283c1008a41dc14c834d0206210a022d07b0322011403380ef011a06ac0b49083122a421c24982f912b505a683d80ef011a15ac0ae840920fa10948a1415da10e124c0b4415b80fa41e404f800b1ffa003c8218e6f1ce638f479d81511fa63b44421413b801e410c73785e905f9040e16b81912109002e7d2800f208606cc08187171fa6010c04f814d0056011400e80ef000241ec035800b20fa3bfc1e080850921002e007904303661c5c7e9804326ce40940a6810b0062000409d9077034e3abc8398295001504ee0d9814d00560a644548ecd06c21a3c37882448207027c00790431cde17a47d2807d20f2027c0818fd30086273c007904303661e1416190850322000483d83cd1dfe41f41f180551e763cf4249829b08ae1d0208dcf3b00760dac83e907b09223bfa081c07d20f2017c4e7809f1f4a) (ReplayFast.packedGroup 6 0x2afc06e85550a6a2b2c55381cd277e49f207dd5f10fea1ee48cb8aa681bb46c406e8a9281f30b6c077c0fb040203bc55d8ac70c122b24004838501f2102a07dc0ef158e2b240048015003605dc5618acb0b2619e407692ef1092211c1bb840123f62a4a07cd5b5158614bc03e8ac081df03bc56080f9159601f40bb40f9959203e41388ac3002a00e40598679087a0ddc9778ac681f303bc5608ac914ca01f456182f1002903be2b18ac9001203ec07c878707422b1433d869f1092211c8d0933501de2a4a07cc00902ee2b2c47188491056206407c8ac281f72b240048aa715820e1455e801f09a64d2407d8ac32a6a29942788a9281f709c410b40f98cf254d45328ac701eb181c0a140efa57247f4100858f017503b601c88e281d7185428b40718b2a01c2074c19b02d5039e23a899c8097081c2c9860b057a08e495c947528361e443c5804b0d6220a49458c0b04ba17fc3018e4301da109c149844d034e49aa06ec1671b39036e3fb93a126410316188835a818714bcb2940bba43a006a051c47706d901f637b807d0146162a057d15f0b71029e305829c81470b6c2a5816b000e301a050c81b184d01f603e86730dee18ec97c80a1230a09b4367872d240a08fc03a40a18dee4be431d82712309027e4ca8979126214ac40d40898f2e318a03ec6f700fa18ec08385b90cc6542c4398e7880fb0c44a5a85fb0ce617a42fd85b91eda1974331829b0ce61bdc3848985018a06dc0ed862e80f31a5c6bc40778926253a039c67329d101ae52f8207150d019653b8b0680b3275c4e2405784623062024c0e101a2035c44240458dde18ea021c6e123ca080442487a1007f0c84059839918fd00f616c8a0880770cac4ff401980322a24b038001007a00ec01c8b0b0b8e00fc7db8019000e00ec01c800105a2168c1e080431e860cec3b888270bdd010e01d80390b460f04468403b807a006400082d1000e0f047aa803f00763efa01ec007083a0064012803d139e1a5c339805912de27548e381cb06062e541fb403f800e00645448025007a07bc4fb83f2807b006400082d1000e0f0404c809503223efc7aa803ba132380c6d64019804a001c1e081ed007616fc00c82d1140a00f404b8099012a026c0c88fbf1eaa426486b90cf206e03a4a0984490f9249848b18d8120160bdc85e81a71d3d00f6339803b0b2e00940f68019000e1074b6280dc807700948d3931d01aa07b44fb85b7004a469c98e80d503da4ca4151805900ba037c0678fdd0bf63f0c0ee81988053026404a8191135625f49a889991cce0ffc292909c804b14e400d960702ea2b9c2de839f15b22c3c30486b5071a001c0128afd0c56272a012d29d07ed001e01285bd0b720e7c1f68f59229e001c4b78115023a3b12003c0250056001a012c02500ae2a246fd81050c761bbc7ff40258a0e18da011c01500270c2c005cb0b11ee002a007c02b006209ea005d0332179001e2de85b9073e17b4064896e80030b04011904300263e9483f8001000e03d40124007800e41f483d88b326061c74011904300263e94000800f1fa6002c43780258e563cea000c029001e3f4c7fe810d000e41f483d8365089201ac0119043012600ec39f87cd24f236d420380012106142c812817f1f4a010c05080ed014e1bf483a824f03be08dcadb907280033ff4014803b0e7e49e49138025007a0004812403d8046410c0078fd3012e05fc48a8fa520ea010c07680a08003008c82181b700022f9c839800f1fa6043473a9077054e37e2012d07b000e41f41b284491ffa00a401e83bf00761cfc3e684070b2a36d445983c1004a003c7e9810d00d6024c0008e71210e17242f8850d20c2012437e81e5007e1414812403f80d6001c83e8093001e3f4c086836500921bf40078fd3009249e4011904302fe3e9410180a68077001c83e907b1ffa00a401e88b307820d942248025001e3f4c086806b0126002c00095b10e6e3794ac982d12106409483b850d20c2012401d84070fa61bfc0f192a720e500ee0008097110e001c01d403d801e3f4c086800720fa0d94224800b00021f143e487cd22c6101cad887371bca564c1689083204a41dc04b888700774a9c9d340259ffa41ec003907d001e3f4c0058f3b007a124401288b280533ff4014907e804b1f2498191630e3a00946cd4029883e003c7e9810d000e41f483d836500d6008c82180930016000421284211f4a41e4993817f204a069401480f501f63cec83a87c304ce09bc840907320c245a40f18e32805306940078fd3021a41ec0119043000e41f4014873f2496489c0bc816f04fe142c84181b7113611648438287051a41d41339072805306940078fd30016366a011c00b0052068c83f80f90ade074c3ad803b00263e9483d80230ef21242011c00720fa0d94930802320fd00ee83d83c1005241fc0d1800720fa002c1b2803f20f200ec84080230f921d7471b403f800e41f41b2802920fe15bc07c844b0842118c3f19261004500ee1e0802920fe15bc07c81a300160fb40518e968053001c83e8029088241fa014c03b210200a410d8f3b002600fc7d24029a10601948438001005241dc022807700e60a3c5f381c11ffa00ec840800b20fe15dc06d907a80ef01ac83d4073805241dc01d90810342001c83e80930be61d5c005807c80cb00a483b82930076))) (q (ReplayFast.packedGroup 6 0xc4405041378d2219cc0fa95cb0e020bcc09f40a1802206a41b182010052590435d8cfd0142106401c81ad059204dc0d9801f04ad06ce23a84b102620b8a0d6c59906e902861b1958701425a8465b40a186c602820c8c22d263a12f204dcdd104f100a60088135176606a43948045020210f41d080291dea10e2014c47d0aaa0fac5e240118d7600a40a080c9183e4d7c15b80108053026c377863b0c66188401480c907fa57ac5d1409b92f60c84adf406f8b2e1a32014d35112a606b4037809b013e2844014409f80de254c0c8801b04024abc33d809e835b01bc0c88931127224d4491867b00d902660c8809b0132025c150897721ad06ae18882a283535024188801881f31a5c33980f91512165ca84800f021a006445682e505d20bb40698521099624a495541a7853e09e20d2d3831ed5068e2968540834312ac00f419f91522e9a0cec8f71075063636d8a9a82f71d1420641798de2154431888cc82d3246c07291d50dcd057e376815d856618a431a415b86fe0eca0acc6c31b9e1e54ad441538256127a0a8d2b91535051627a86f30cb614520a1cd111aa235bc4658d72826b2ecc233854c825b00e434f4123a276206c36182a904021e9c4208274822f181c50b40bb9cba006a00ec123139a04743fc8123139a007408e86850dda045c36080bb138a270c29389c113e611dc4db89b300b20af44e48593059a1e8c41680da82470474b1b89c9022e26fc05d811d0ce2007c37a89b70a52270435e913700b226cc25189b8823b045c36080bb138a272c09184cf023a273433c91e510922064415812d137e14c44de89c9001244ac0a18058825b048c26789cb023a27348f288491056206433c81170d8202ec4e284e701ba179c895805913924eec0a189bc823b048c4e581170d8202ec4e286bb003a19d427380dd0bce44ac1008059023a11dc3a289c30a5e1a3c10e89bc8247272c08b86c1017627144e480090b2644ac10080590246273433c88e325de21244238377105604b42e889dc825b47ec4db41238176271408b86c11396002489580591392007409a811d803a1aec08b89c10a4e0c844e186f12355007608b89bf003e14a400e41178176271408b89bd0c1a04742678123025a272c60d8ebd053a2732096c1170176271409189dd137e26f4306849f0176271408b89bd0c1a04742679443139a1acc42c8123137e122437987d12306271c34585910d0626d2091c0bb138a045c4de860d2c6e272c07989c70bc2525c4e6867700b256d208ec0bb022e048c37996070e16045c4de80bb138a048cb0380dd025a1acc08e860d069626fa096c123139a1a1435d86f30ce202ec08b89bd2c0e1fe406e870b138626fc09689c724ee04ee310892910724fa2096c0bb138a0df473287dd103e0fec3f98cfd14a5047609186f305b6581cb1689c301ba26fc08e89cd0d6604b208ec0bb138a581c06e85e3023904b608b89bd08be02ec4e2860d180610bc4048d8f05162702091c9cb022e02ec4e289bd0c1a4f1c4e695e100b21aec377851513ba53d408ed641138d045e05d89c5022e272c091812d02520474a31412d9372045c4e580bb138a005401c81230d46214c3dc95351366331410094ed1391048e08b89cb0176271400a80392a6a26cc0598321024604a4b288197137e306c0b3849522ba195428992128247045c4e580bb138a005401c811d11b1046e19584a6822f045c05d89c50236047630389c8823727344dc80bb136e1acc195881b0a06016208bc0bb138a27cc4db89b300b2183c40d40bb80fa02ec08d89cd10fe542c3148bb30de64e7c184846701ca045c1f5863b02020a4208bc9c30176046c4e689c90de617d406e8117137e26f4aa48bb719fa270208dc11b276a271c4e486150cfe16f410089b90a2e26da08dc9c30d6602ec08d86f30bea03743448117099e007c4df887f06ee048c33485990b2e16d44e389c9025a12643f591212a9614d429b84cd1382148c08e88bd161a26f2096c9c9022e26fc23789c10c9e02ec379801f044626dc4dc8b7f1365048e05d811b0d121bcc2678117003e26fc33985b9015e048c24c81e908da270435e81f304460842091c5b904021fd43ca812c8237506405d4117ac6e02ee08d80bb098a3f5c06e40bb8236272c0918849234202ec00489cb136e089c9c682010252473c00d40bb8cf6271c2cb81170175048e35086a30cfa00e44da411b9396046c00d82011836007c4df89c302462734b2089c70cf61a8442491a1025b4ae44db4123939626f443f86d1024626cc0b58b9913921f3c89689c0824751844e5411b8246046c0b58397000e0fe2091c4f9072e001c1f9411b9396306c00f82710622046c27c89cb293a271c33d80090a720804113411b93663adcb2089c72a9a182c4e4411792be26da00ec7451381003e00e800e822b1af428d4111836a26ba07dc52b01f504362cf878e80df01bc00f410b8d2621d2029c0530b85041e190855c820b1ad421f410388fe132207fc321022103ee304961481f30f7cace40dd93762a9c06e80ef01f21fe407d40f9954e037456080f901f715a456540f9954e03e4077868911861aec376817705f62af4ac584e9112d03e65538a7d01ba0c9454940dd937603e456080ef01ba2af42748475095a04a4553961d057a2a4a06ec0f9158204ac29684d501f6) (q (ReplayFast.packedGroup 6 0x15e44504041a60a09f2019c32100661eac0a28041287e0e6c273802d08ea12b433b8129002a328c52b8bfb1abe0c046b94041a87e0514016830f09ce39b423a8041008a12b433b81292b3216ac1a388f7014242d415e8088808b0c84a6986ef09ce495c020943f005a0c3c736812f095e053400b817d068e23dc82390012172055c00e4041805a005201ac30b1aae2b62019c02d0d7639b435e943f2b320d1c03a402d88ea015c01680331cda139ca1f838b006a1af420d80750d2e132403086970292029417582fe806719d423a869700ae026c016803300ee011402040518d76014c20e404587120b6439740418e8e1dba019c033006b19d434b802d08ea07cc04d9565042900ce016809b0d2e11d4331803304320144a6b84b0806700b423a809b05b2107401994d705d2371c2584033805a11d402b809b008200cc16c80350d7a198c35d86970642177c37c94651e0209e492984b11326340405c8640808311d4ab286630cea011402885dd2282010427288370131014635e86630d2e0344286841d04320ba417683b8808b198c34b8475050612c402094d70431010635e86bb0d2e17748a089d12902190416c80b8805b026c02b869708ea19d4022802d0cee0102016c02d012a1dfc028866e80830114020943f071611d41ce964f025e01dc34b8675006e015499781f706221fec20e405588ea010427393b300ee015c34b9687008239b4a1f934108ea0e741c5964f025e00dc273807700ae1a5c33a814b00aa4c7c34b8d7924220c9a02ac0a500ea24f441740458082139c736847526fe04240a480450d7a12b4b028075017247344174045808211d433a8ba501ce026c4454041808211d42588321008a015c04d807708ea19d402a827d0ef2016c02f86c5255a218c1d6405f9eae1b3a02ac321013619d402a87791326017c367841d01020ba403a405f808a026c02d805708ea19d436292ad01660eb202ac0451cce0a540ec404d86e212c2022c0410136015c34b84750cea01340928045240e02b42d040458082026c03b8044809b010423a84b10082026c03b8057009a01161c48044809b1a5c33a86cb240d011619084750e5e12c402a8044808304c419093610d2e11d433a804d00be01040fb87108083010434b8057009a481c917832108ea19d426486a70d9d017e02b804d240e010419086970cea040c367805f0d4e48ba02fc321009a015c903859d006a0fd2026c0410642011402f828305a21cf43b5873b009a019c058803506ba0c740c187730e663604089873f0dfa07840f1874b25ee1d32058c41d0d7a1b1423a80b1018a456403a82e90bd6020431c40c58d2e1902058c41d0d2e133435e86630d2e456403a82e9211a177a02fc69708ea12a4264404186424d8404d80570d2e11d433a8149008212a402f8045014a36a41d68037015b4c7c63f40a58d7a02e41b58eaa80830a0c0a5814906424d8404d807700ae11d433a84ab026212ec02280a5016202e415780ad064201140c483110712433c2b890c71eaa435c827804101e2088205cc41d253e01d2058c321008a0a0c04d80570d2e19d405880b3134e100c39e876b26561cba058c14b064202b613e8d7f10860652052c1310292026c02b869708ea19d435e80b9080a147479f94fb03064c7c733409b9fae0c8403b823a813310748e6808480ef13a434b88730d8a460a02bc07700ae549a03bc057013250fc03b409980ae562a03bc05700ee00e4188857101b901de04d847500ae12c409882c50cea199c34b80a506420b0c3358311063a026458583f5015a01da050cc172b0e462a04dc05701360b14161866b08ea3b74058803706ea257420880a0815b025434b84750cea00dc1ba8937096204fc22b818305fa12ec06240578cce0c84933805681331f1c09b85d480af0c4402b80ad05860b1404a803707161de41b380dc80af026c23a805709ca21740d793da80af0b0c16280cf00ae199c085941910f600449b1809882170b0c190831d015a085202bc32108ea015c9c593530639033e190809b0952066204cc2c50cce0c8443d80d3062227f404c40ad85860c84043409b8586026c06784e909ce360c1908087015a0c7402e834881630c8423a80b105a6017418e40cf88ea521204dc66706421eac190809b2b7e072a062c47523621c0430c84c281370b0c01781910cd6199c1908675033e03140c4809b01be052c0db81b51ba20bf408589f8818b06441908475018a04440bf809b83ba210c067809a833f0b0c1908475033d064616282c3064256fc0c88036833f0c740c4817f018906460c8962f06210646161802f01ce0b14333869703220e3c43d84a90e690646ac58310827f1a5c72685f9099904de73f8274818b437cb5695ba81430b1411e96ad237101163bc884f010900a60a482c500621a5c0628da4802300a45d980a12b5a33f4377863b002204d408086ef17661a440cf8467035200a405080452c8216e42cd836f026e58b41d381aa826f45e47af969e808b119c5d986bb0ce601842da80452d8a229c43d91c481431a440509245176600a400885bd0e0206b409a84670dde06a435d8673026e3c2c0d98045033e0404b4f836d147504de5d986ef0642229c2dd80a9034d028660f964103220284377927b28320bac1738774814300442de8149176600a409b81a905b2) (ReplayFast.packedGroup 6 0x240298c2b2a6a2ca4b208c470cee53d41c08c3680a7021400486b92a6a0b540298677003e4abc9a4805f05610216004953504d21a7c42491a12572080400a82d500a61a4460f87b7127e153c460406180c205dc7368009010a3114a9a87cb1651021635c87cb002a0024044801f010a022c2699349011a2de43058d4e811b0134b1c408b96d601346904089983e1a449bb87b70f82153c0bd80e4810b350c0268b7680c301846ef88e1176652da030c69901dd017e269867715b9016e27382d680a72df45ae805b00a605c202dc5930a5e108c158879c809701f4489403f8006012a018c46117ee0a243194005825200fa001c003000a00540048031227a20b4425881501da1a8c88584cf06ee3a7402d8085131a136c457405b8126024400f93e680630014001805f009a24144d0800900621a8c02d88488063001400a84d30061017e002801500b6212407680851359016e3d0805e806300b44c34003800a016c00a8031011e024400189ad01da21243d0924d126500c60018005002a0024018882d109603b409686a3134a19ec46e808b099e0014a4e85fd12e2135c4c64031800a016c00a800300622374047809100c2022c4d280ed01122122045c005002a165c7b685d7000a002404980912442427465494cb04a101860028015000600c446e8061134a022c42480ec8117016c047809101131e84926892c80c3001434c847a8063024c04885950c0a180c4d2860b0c12242c138897e8007000c0028015001b01f40084003800621243d080608007001400486a3081e001434c808f0122000c006831120550036002801500121a8c26780890d920232001c005002a1a4497b8003001a037c1a084b6801b35fc97b824d1ba200c4952830680074bdc0458005002a04b433d88dd05a2025c1248767000652aca584003849e003400180bf011e024c8109027044a082c3b44097800a0054096867b11ba02dc06080bd017e023c04980e30c5a025c81381e72071022e0028015025a19ec46e8691011607bc97b937b24425194626826b01be038c25b82a5012f52dca58408b8dde022a046cd7f001e137a045c005002a04b433d88dd0d76023c049808d012214fc0448e111f3240c471891c71de90226002801500121a8c26786911afe3b9c68f4085800a0024040c6af0d450186907892c80bf483c499405b800a0054040807d12961bdc2b18005011e024c4a8805f227a23cc416883100c2145442587fd128203b4288805a8103252404088490f420212040c891000a138489c86a30072243a002c00511d101de3e780d8800b01dc45f8005011e024445b88ed249a0cac3d087b3119e465c43e4005810219c435d86850dda0224ae18005012e53647b8869d01160c3498a408b8686022c07282d1011e02446c2902b113603f408082eb05d2213204bc099231200140408089012e3614ae186ed0d0a1aec338808f0122143c9f8958b1d9e407404d94912b9a456204dc091011e3614ae1850f27e240b48c486850d7619c42358f2d0122023c81580b7018202f405f949122b20b9c817835929923bbc7704099800a020404480971b0a570c34286bb0ce2022c0e185552b8a523c8ac80ab0f12573204bc6ed0d0a1a72002c6ed0d0a020434e8089012e570c0028519037a1b92002d5c30dda19c4046809129b206ec7d38e231f2e1b94a4f8185030200147ce814f0039022604086ed0d0a023c049809101121a7481840898102022404bc6ed0d7619c40c386ce81131bb43428093011a024434e8fa8810b483c48e407780ee020643980618126023404886bd0ee602046df80611b9502063b98c050d7a02cc0408c4d049a01d4071870081031dcc8f18093012237c474783351d063a4a03bc6f50126023404880770ee64adc6df8e8f02fe3a0c2c5407789da499c040808502564864478807d00ed02160478091011223f4042892481131bd4b17818b0b190216a3a820700fa2352040c08d01222204444920f0f4a1ac4605807d114901de04680910256097c90c892c80c3533408a405f811a024489e877b1815016e4a189590e8a252202bc0e9003d01560798b8280a70ddc1c0943f16d501362a28014808300b419084750082014c929804d0d26309486f84cc809b19dc23a80530962010419081970166005cacf803306ee064c929804d005a0c3c00a95bb18fa2c2cac3862f00ae38bc489823300a9014e23a8061064200cc02088df00b6014c094804d0cee00b43d5830f002a017c1a388f721723d241f490bc80c319dc016834709520c84019804108ea237c02d804d0cee00b4187823b063612148588f4907c242f202fc01d18e233bc66c830117a9016e93f808501fa0652029c677005a11d402984e509521af432d850100ea118427540538cb61d4a026c8730d8a58b2020c04d0cee00cc016832100820ad47b28309069e10743d580150252047455b8b1315fa0c045464041809a060c190827d026204bc04b8041006e09e401692a700a61bcc019823b0e8d014e28a811500e90136016867700660c8402992530642015c02680b3251e27d463e944f275d015eb178033064208ea026c4750962494c0198321075a0134ab289f50559014eb178015061e494c23a84b126ce00841c98053033231f40d8916b069a067418d4055892656440a1405382fe1de4628801c808b)))) (q (q (ReplayFast.packedGroup 6 0x307c00983212b7e04d45d98467056a0222009c015001e21240098c1f0f6e1a3c2a7807d0d760c8407f889f2712009c44c80e5043e02a498340138e8a0ccc9bb897312a625ec3ec40118e8a3ef444d82908017004400586f30026034c06680208027008c008937d001607c403d807d0ce6004c12083910a42166c00c4023a6fa1bccb03800b03e201ec02291110026500435e80a326ae5792010c63b24122212009c0110de601f44494011801601ec88886f328022e8c9be868b24f6460c0f884ef0022004c8518f24802719cc17685f705d2404c2ee8120802300848e38caf0e52329a005c0110cba000437986ab06120c8403e95bf00150046b1b82710b7216dc37981270ce617d4344941906da497c8bc939f0612000426696ad017204f2005d4810b322ebc1648037010e16f2003c01500022ebc03f88eb000e0d1c1a286ef0d1e01740408669090211fc16485b8800f0c2c117801522da002a000cbaf0ce6001c008801301a6037c07081c10386155ca548075004600ac00a88f7061608ac00090bd005e165c05783a2805f18bc58585c5217d00ae339812100f2165c11640238de61a24a0c939f096a0c24039896080270044003807d0026165c68685610d7a022a009c011000e2ebc00c802300220c845d7802b002a0d1c1fa801280570c845d780230022001c1fa8079242217ac31b402380220c840038baf0402083c00c8023005600bc04a80a1011a27f403c80148047004403e8007175e006401180770ac1008e07188c7263a01e401140198de61a24a0c86ab184612ec1848307242217ac31a401180fa1bbc02f805b0022157c00a830910ee23ac0834007800e1bbc00c8661149a157c4644019800e2ebc03e802b00220b1a003c07d000e032406980d501ae25a2003c049062205ac5cc8019000e046408f8015068e23dc27f801c809319ac05786610de61aac18481cb05ca36ac02440a1961624e44d889ab12ae026e33f80ea8133156c10240778d7a05041908076812f19dc01a408f8d6e39ea024c6f30092579201ec321007902062af8c652a0501ee006807d006a007c3779641002a1a3c18486ab16162c3c53a8595010a2a8a02eca4d0dde05a2022d2090c7500d603e8011002a58dc475868f08ea01f4008805d2c6e00d43a984a910bd00d623a84ad00fa00441858015008a1a3c03d8bb32b961bbc00e8035011e12ec04086e9028e37da047c96d048500d605a8b190069020625d81bf0299017623a868f0d7619cc0f98f0b00ba24ec258407b88ea1a3c3398d9700ba05d2022c6bb0dde46ac1d0807d00222ecc1b485fd008a4fe40c7843a80bb017435d95a080ab003c42480390fb2525c35b8af4801f003c37b80390d46133c02a937716a50156047809700aa00e44718081001e01f435184cf02e62bd403d954f013232e43b28ced100a1a6c614409989ae33ec69f85b3198101ee01c807a812f0154007807d00721a8c4718ac309c62962047c081001e00e435184cf012e1eb42a4967f011e301c16f807d1d7e00bc5124097980e1bdc381925281030154007807d0dee04b433d863d0c7e00e435188e31ada35dc3038081078211e402988450506075c1bb8d170a564d6a040c12d0cf600e435188e319d2135ca9a8d3b005a2e5a02ac00f00720202007c055025a19ec01c86a311c6003c6b284e114b5003e01c86a3099e0154007869901f205aa007c097005a00e435184cf025a19ec471809909ba026c0078b97009a35b204dcac3009a2d6204ccd61009a2e22007c4750cea04249bf810d001e052c04c80d726c6158204cc4750266220c1f7409780721a8c471864280ab00e435184cf025a19ec02a8099012e2be204cc0390d46133c096867b09a62b8c04bc62112521764a5f82f726fd015601c86a300aa138400e4055805a0044096867b15ee013402a405195462a740268a60808f199c0288e528007000c0234093800603da034c00300d1024668c8b67047230d2047c229169902364b3822c811711f4039406d80da0234abd8aef00da29ac30786d100a6022c94088210f2a4ae454c408d90ee1a1435d86710275022e2f18aee80db0b6c0af86d1064219dc5d9808b08ce01b2045c5a327121bb43428169114e022607f80a90af901b656e805300da0dfc00f8af50d0a1ab426790570fea1e54a628a8280db2bd434286ed148601b457a80530346178cb208a4680df13640ad4061840e123a029caf500a601840bb960715e5018637786bb00fa01841c28cd118d63324a858627199e52a40378a1f039a02244d4852f0bb632c2044c6090c1632c45a791ab06ae0e84139406f99921a143778cbb05f60072030c68f00c2581c649806f0039021630582bd0ec501be03e8d490dde0bec0cd8d2680db351c6488d2505f62922030c07d1e5226644cb898f12ea1a1427a86b50c122274315898080bf1bbc0ae405b975e07f4a3282b30c69014e030805302ee3074658801b00fa0804664852f10361824667405380a6016c6228c2b00fa01bc6168c470cf6002420c806d1891016e02986b900be09a403e899119fe002400a8d4f183e1824957805b13cd017e02986b900be080400d8cff1a86563c6a189910012353c30492af269219ec26784d31a9a348436f868c80bf4ae43ca885300be0ac4506405f80a60af40048015293213840d48a4480a7) (q (ReplayFast.packedGroup 6 0x21248d08271002f006c1008150800b00140208016800b005401c800f1092206401582012202005c3d091a100260014555832125b2008c61e40058072003c4248819005608048808013000a005c0438321004100ae00b83210d3200ac0368311083a11ac027917704f900ae009801f00720014015949715d2236c56d402b8c0e18340028ad68043003c42487a1234200e46198c7b0046346a002c015001e212440c8039002e00140fc820108c20ddc3c64005802e005400788490f424684002882b025251041008c7f046a02cc21c83fb222a2a8200cc00f10a61ee496d87ff0075005e03b91a1002a00e40078847002e006402680210056181c5cd8b31057a019495c402b802e013400c8c17002a003c423803900ee20ac40c87d900562cd459888ef164e19e488591010df604141bb837907062c9415f80c7086900ae00c8077002e013460b87d9003e005401c800f108e00848d0881901121b6c5cd8b75092e442a010cc170eda2d245908b4515561f6433c802e803301340798017002a00e403b8819004200ac17780188043005c0798015001e211c890884b007201dc2d1802b004201240478a9b08ba0112015c5a30c0e195c5da8b9b120600ac598402188ee305c415881900321f641bb927324a2133c0949393166a2cc428f8b2e802f0054007884b007201dc40c8013002e4d8c0248021019616b447d4021812a10f402683772216241a00bc0150026003c425803900ee206400b8333009a008454d8b310c0e442c047837700a60122010c015002e01dc8d080630c0e0082031c04d002603cc01c881900320ddc8d4813480a701cc19c92508033442cacd4017802a003c42580772342168c34c8b6500321ae4029887100c601243a280170319014e00c85a316ca004c0798015007211740294019802a003c425803900ee022c2d18b650032018c03a408b8b5a2c9200cc5a3009a006454d88711649022601c808880ef212403b4089865638ec4b19448810f18342c440178e8a2a6c15e86b9025213ec043800900260054007848724a221241bb881923421e8495c80891702357464b860b063e4c8419487d902ce043c0b780170eaa107c2994089840e442c5c240879536268c6b38b87007e2c12040c37b01b9005e00b925080ff0c74602819480f31af40364077801e005202cc0592ae9001695c86db0402001203ac7450091009e01383a480e7009c125406f804e154a036c027113d0176013913680b7009c7674059804e36a202bc0270cdd014ea9a8b6280932ab4029801d0092073402c8057040e356454c404980a62bac02e8059040e015c00e804900b659ac06e806f186e128c692405b80ba012402c82070c1e0074036805b09ee037403796191a45016e00e805700b2081c02486f500ba016c56e806f01ba5464b388917296a161431d406d90421e5495c8867059d017602486f500b2081c307805709e6016c02e868b28a1017602484f30fa21ab45f6865f0b222184255812906ee585c167405b80e6544202cc05915d629ac020801d039a015c56e812b11622a6202cc2db0091015e0248af500da014a02ac32b0245014e024800b15d90126579805500922bd4009809700a62fac007884910561e8433b8b7900ae1bbc6228d4f0472182c2ca8e43258a17fa029c0570092014c57985e515ea004c33b80972a6a01da02bc04915ea2bcc009867700a6015c2f380f32a6a2dea02bc05500922bd457980130cee025c6468beb16f2353400789291092214c19191a10f421ee41a990711889015618c8af280932bcc00a8af300920bc457880490c161b4457980a700aa01f40b5801f01d2467c2ed809e80ab0124578805504722bcc01c94af1919015657880490c162bcc368805500ba249c02b8c4480932bc4579805900b601d402e8c45153609c4595804880eb016c02c832115e6003c42487a1234200e495c86db040204a40fc801b0046323202dc05906422bc4579800f109220ac40c80390cf203d402d8af115e6003c42488190072442c1bb85930f424684423867923f6008c03a405b95e22bcc0078849103200e488583770c0e19e4415805901ea1b44359807918564eec06e8055039e30b202ccb29167a2bc4579800f108e448401c880f007650e4309861516f6016c2b686eb2a12016202dcaf316ee01f402d8b7880f330ac37d8c3680ef2df45798015001e212440c800916f2442c1bb91a100262ca4acb86da80eb2bcc5098aab062e31d202dc00f1092206401c85a32af6440402d4073865a1e2c8d091210f662594707406b86fe0372032c8530f7221243d0860125b605b4b5a405f801202ec8d191ce80bb01f4622405b96fa0bc46a740598d821acc08b956e80930024a4b8609185501166ad804d1705009e5ab8045004e2554338830b0ce619d41098e4f08ca24ac03580132d0201941968ea2808b255432986590ce2011414c82971af101160139401230a2e8c7568673042619c41888d8d1b9238d4495805902aa05840e68df51d6a563425d8de280631af43628030806f4a1c00e402f857a0412011c80f038e008a015c6790125008e19588548027004c00a402193c24ae200cc547009a15fa009c00f1092004c00c800d0fda007c01186b90e620082011c01f0fb22b44af48023009a181c4ef402393b6182c52a40218c8e142424d896a8033) (ReplayFast.packedGroup 6 0x254008802f002e029c3048093000300040078b99001900be008802f018e014a017c02f0022031c046402f802200dc063804b0111004600880050c0e005a008c035006600bc13880070022019201ac271002201ca019c2710022013a017c03500a2005c2de80af0402026a016c003003d00a606087f0802b020403d81e88007010400a8213000658dc1878015000e12141a380bf20d5005600a963700190056b1b800308ea39b401984e7000e00a44f7839b1b2e05d40d081290402025404b8014805358dc01980ad2c6e00142738475287e12b41bb81292a5e005a001c003001600a4098802900060e9c1b440298006003423a800313de139c07c8d97073600a49fb4003800613a48ce400380ae04a4016801700060a0c1bb80388007001402b8129005e005c2c9802d014a39b400e8475000e016402382072a0a54bcb148793011601fc3d1882d0e92058c0b2806700062a6c0e6808e8007081c2c982f504721df47218d99089a000a02cd56d008f01d4039804f11fe0192017c057005a04a4017943f06ee005c01cc005015a54ba017c0570d2e00b423a80ad04260c4400380471ca200bc14184e50156016426482f320d500be002802f0072030c0434057815258bc23a84b106ee494c02b80051536032610380c880af58bc0038097000a02a4307847509620ddc929801d0d2e032c8de81251b16081cb2981cb2c52149c3da804900ae163c2d888210f2a4ae404781cd01560d52065c007012e001410396530a5e014c064c2bd2836005a054d62f005a013c15e847509620ddc00280170152506a063c609002d0096012800c818b01ec12c4015802a3a42060c7db01f502fe02080ac817b0ed406e40bb8786037205cc3cd01b902de1e480dc81630f3c06e40a187b6037204fc3e701b902761ea80dc81330f6406e4091878e0372045c3e101b9021626c80dc80ff0f7406e407b89a20372024c6bd0091011e32d804680df0c8403f4031806201b2028c00708f500d60038a1480471bdc31c401386e601ba008c60b002d00360b580078dde18ec003800d006a0124003869100221bbc028807b0026460c267802315c2007409580851cae2a6a042d28705f60af46074023803e1adc0118a73003a2bec55a860f1999008e303801f0d6e007404282bd004629a49438a6c810b2a6c6668a90802701ec0088051003e001c00980ad016101ee00382b506424e2409a40518cee001c3868013006a012400880ad010e149c05840358aaa00d2026ca9b2b1a206a01ac6ef0c76001c3488205006a0034154804d1cfa4912026c6ab00a2005c056877d005d00d6377863b000e4d4415a86910ab21ddc04c88a6800f001c34286ef2ce9008e10392b90f221e2c414928b057a036a00ac2bd05760132003c0150f96001a00ad641015e005c2ca8007002a39b401a8389000a02b4052938501150056b2080af0b2a0044377801f0d1e00ec042802e800f00e400a800700f50056002860d012202b400a803b004600ac19284b281230014306801101164604043803b0a5e0722045d2b90075005600886ef0d76145400f401180220052041c2070c0e54bca8283770f2210f4358809d072a098200ad3d70ff21d1404f868f00fa001405080150116005c2c986070dde014c04882bd010502863fc87450092005c1ff87f9002e01f400295bd2cee368c06e80a1015e184c2f184528143005c06e85a30e8a368cb3b93d70092184c05785e3002a004405084fd040e022a008cda30c521a3c5d98179002102d622f80dc8163206c01d407980f2012201bc2bd006d00160028b04809700140254091800a0242057c005161502b60028464815700140ff40a9800a560a053c005122502960028b8e814700142b940a1800a150a04fc0051a05025e00295f6812b0014ad24093800a25f2047c005182902360028cf8811700145b34089800a342a043c00515f901de0028b1280eb00145c34073800a2d1a032c0051739018e0028d1c80bf00146a04053800a30d2027c005166501360028bb0808b001461f4043800a24e201dc005154500e60028ad8805f001453a402b800a2ada011c005151900860028ae6803704ac9a340198bc6037200bc005161d005635d806c802700140068b8e801f4f14024400998b2182c5964005802e158c0028009153a003c009801f15c22c1c26993f5025200540218a6f13ca2ac200ac009000a003c0098b07153a005c57084d30dc2158c00f93c723ca0af4569860900ca2ac2007c00500122a7400b8019160e003c569852f002a4d3c03b40158cee2d92007c009000a00645838ab1153a005c73680dd002a137401c800f09e221244258a6f0f422c0c305831f011e059c80d8048803300140048a9d002e1a6441f811c80130024138801913f6004c5914009802e158c00c8c1b0036080400c8013182e005c2b1801f00121a8c42491a125722a545528679255e182455040198042006c1008699002a003c42491a1257222e400c40218d324e2c00cc09701d1005e00a8005002e0084558800511ae003c42487a1160600641908a9d14de0af411c96b506662c1a00cc6f7000a01cc54e8019160d008603e8017802a003c42491a1000a2bdc557802114da005c54d8151057a080402f8013003e2bfc0538064802f001457b8015001e21248d080168043001457b8015001e))) (q (ReplayFast.packedGroup 5 0xc555807b003e00543f887db01f60164656402380062ac43068aab003e01ac0038c1700062aac0a98056803303140244005808a001433f804f0032008400e812b00461b6443591a10db62a72011c02115620cac54e40198006008c002c003004a001400c8acd005e59cc02488cb15c900be0018aab009e19fc28b8a96804b000c00c804f0cfe00145558a97023659cc28b4019800a000c0038ae8800b000c00e8025006604ac01a80050d82007c021801900d63dac40f87f3009a193c24e4005803a001c005802f003604ac027867f0b220064035808520ae1fc43f5881d104644842d785cd0b9e082405e953b000a1b6202dc6b310010136035849d009a54ea02cc53723250126024800080af274c103815880ab526c323864926d5014e0018a9680a3000c572404f806e546a026c6c1091a122c0d282ca8097000c015801e8063000c00d806b155500be1688032804b0ae40184013806201040078c7d00264614353863a801b0fcc00640138062010400796a30d4e001c3dd801308c2371c02e40138062003c02080070f765a8c63e86a70072009402d866700263b7a012c00f2d46001c3dd832108e200ba009c0130bb9003e0128040801b003400740478c1e018200bc0030751003e0238017001d011e7ae90f7013a43ba022c0070015000643980008087546400040418fa2000201dd183000100e63438000806f1bcc0004035899e1aa40004033861200c6a128000805f499c000402589da0002005c00100162c1c00e802500562bfc0018ae9182e18aa015c2db000100963038b10804700040058ae08043002c000401bac0e000200bc08b01223d8a006c00d013e026405c8f5a801b00347b080bb1ed1003e87f80b71edd003605080b121e900060018000800b0afc0344001800a0004007801f001a206c100802501590006002801f0002003400b8044801f00340008005003e003c00bc1530039003e015800f00890016010802b0002003400b878b0f2a468489087b300761ae43618529009201b4002832b0c024b6c0e382a91bc61b74011400580fa001400380c900c9005e01d86db002304ac00e400180560004010400f800e017c195800d023612cc046801f0a5601e2000c007012e003400783210022007c42c87af0272006c1bb8007070200149da85bd015e284400b80a3008601c4000401b812e018c02a8052802301f4002838100da00c40248053003a14a400d400f86ee001c0068011001e00bc0028381006600740958017006a019402783950f3100d6003808300ee128c0294033801a007c026402f80fa021a008c007012e18ac00e400f840216f4056400d8022) (q (ReplayFast.packedGroup 4 0x1400180070082133c0058001001a00b400e812b00aa115400482bd065622c41e8961d067a280a006c00f000900060028013001a0c8400080b3004e01ba006c03d002e0032005c00300d6001402084cf002201240f487ef08de14a400f80070056002c02d85870c0e001c0058afb00322b5a008c00300d6001402084cf0022012c02340118096001402084cf000601ac53082bd002254ea00fc007182d000e003804500460054028801f00a6000c024811b0a5600ba001c0030946009200fc607003e016c8c0805300621b6c01f84b3004900160028029003a00cc0358005010a04ac01a8049006e0af436d953b0f221e4c360881d0fe6127432582e10b6100de0028a9e806b04ac04280051c162a7a019c0051601000e0019672804f00dc00180268063000c408402f80062b32014c00315c500960018a688047000c570401f8006231200ac037002a2ac40118039002600ec2678ab511762a4415e801f025200fc9478a62803f000c55580310056007ca9d4023800a2aca00ac01b0056005455780b5155100560018ab1155601ac0028015193231dc02084cf1936008c024802903d1008e0018c9b128e007c5558b3f040e504401f8a9a802b000c5588aab00d60054001801f155631ec3038153141d005655880070046000c555806b0092) (ReplayFast.packedGroup 0 0xd8021002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40532 : (runProg 6 (evenMask 217) (s40532,get4 s40532 0) p40532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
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
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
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
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h64 h76 h78 h84 h90 h93 h96 h99 h104 h107 h110 h116 h117 h118 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s40532 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3749,(R Z7248 u28 28),(R u1 Z3 1)⟩,⟨Z864,(R (R Z4816 u76 76) u93 93),Z864,Z864⟩,⟨Z1885,Z5502,Z1885,Z1885⟩,⟨Z2743,(R Z6216 u104 104),Z2743,Z2743⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z3983 u76 76),(R Z7593 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R (R Z5092 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5609 u96 96),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3031 57),Z6448,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4232,(R Z7827 u99 99),(R u71 Z363 71)⟩,⟨Z1390,(R (R Z5178 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2300,(R Z5728 u117 117),Z2300,Z2300⟩,⟨Z3322,(R Z6680 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z681 78),Z4560,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1729,Z5292,Z1729,Z1729⟩,⟨Z2487,Z5968,Z2487,Z2487⟩,⟨Z3545,Z6890,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3783,Z7314,(R u65 Z23 65)⟩,⟨(R Z941 u20 20),(R Z4842 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1925,(R Z5526 u93 93),Z1925,Z1925⟩,⟨(R u120 Z2856 120),Z6272,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4024 u76 76),(R Z7683 u116 116),(R Z269 u14 14)⟩,⟨(R u71 Z1171 71),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2162 u58 58),(R (R Z5639 u96 96) u117 117),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6524,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4374 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5222 u93 93) u96 96),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2345 u110 110),Z5762,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3373,(R Z6746 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z713 7),(R Z4659 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1755,(R Z5419 u93 93),Z1755,Z1755⟩,⟨(R Z2556 u117 117),Z6014,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3591,Z6955,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3839,Z7408,(R u1 Z39 1)⟩,⟨Z1047,(R Z4867 u76 76),Z1047,Z1047⟩,⟨(R u7 Z1981 7),(R Z5550 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),(R Z6330 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4142 u20 20) u84 84),(R (R Z7741 u28 28) u99 99),(R u7 Z310 7)⟩,⟨(R u57 Z1248 57),(R (R Z5131 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2234 107),Z5667,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 Z3191 62),(R (R Z6564 u28 28) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4431 u96 96),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1597,(R Z5241 u96 96),Z1597,Z1597⟩,⟨(R Z2427 u43 43),Z5788,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3425,(R Z6816 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1818,(R Z5438 u96 96),Z1818,Z1818⟩,⟨Z2618,(R Z6062 u28 28),Z2618,Z2618⟩,⟨Z3641,(R (R Z7029 u104 104) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R Z7491 u28 28),(R u65 Z71 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z5059 u20 20) u84 84) u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2048,(R Z5580 u93 93),Z2048,Z2048⟩,⟨(R u121 Z2957 121),(R Z6382 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4174 u20 20) u84 84) u117 117),(R Z7763 u28 28),(R u71 Z331 71)⟩,⟨(R Z1365 u28 28),(R (R Z5151 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2261,Z5696,Z2261,Z2261⟩,⟨Z3254,Z6616,Z3254,Z3254⟩⟩,⟨⟨Z564,Z4482,Z564,Z564⟩,⟨(R u1 Z1666 1),Z5262,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2451,Z5842,Z2451,Z2451⟩,⟨Z3488,(R Z6861 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z814 1),(R Z4782 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1834,Z5463,Z1834,Z1834⟩,⟨Z2668,(R Z6130 u28 28),Z2668,Z2668⟩,⟨Z3690,(R Z7136 u28 28),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3754,(R Z7253 u28 28),(R u1 Z7 1)⟩,⟨(R u26 Z884 26),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1895,(R (R Z5511 u93 93) u96 96),Z1895,Z1895⟩,⟨(R u62 Z2780 62),Z6236,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z3995 u76 76) u93 93),(R (R Z7613 u99 99) u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R (R Z5097 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2140,(R Z5616 u96 96),Z2140,Z2140⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6460,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z386 u104 104),Z4248,(R (R Z7835 u104 104) u116 116),(R Z386 u104 104)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨Z2308,(R Z5734 u117 117),Z2308,Z2308⟩,⟨Z3328,(R Z6696 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z689 78),Z4582,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1739,Z5297,Z1739,Z1739⟩,⟨(R Z2503 u110 110),Z5984,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3551,(R Z6894 u99 99),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3801,Z7332,(R u65 Z27 65)⟩,⟨Z961,(R Z4847 u76 76),Z961,Z961⟩,⟨Z1935,(R Z5531 u93 93),Z1935,Z1935⟩,⟨(R u120 Z2860 120),Z6292,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4030 u76 76),(R (R Z7713 u99 99) u104 104),(R u78 Z287 78)⟩,⟨Z1182,(R (R (R Z5116 u20 20) u84 84) u96 96),Z1182,Z1182⟩,⟨Z2177,(R Z5646 u96 96),Z2177,Z2177⟩,⟨(R Z3118 u116 116),(R (R Z6542 u28 28) u99 99),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z440,(R Z4393 u93 93),Z440,Z440⟩,⟨Z1556,(R Z5227 u93 93),Z1556,Z1556⟩,⟨(R u62 Z2354 62),Z5767,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3380,Z6761,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z720 7),Z4702,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1759,(R Z5424 u93 93),Z1759,Z1759⟩,⟨Z2576,Z6028,Z2576,Z2576⟩,⟨Z3609,Z6976,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R (R Z7446 u28 28) u99 99),(R u1 Z43 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z4879 u76 76) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1990 7),(R (R Z5562 u93 93) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2944 57),Z6350,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4152 u20 20) u84 84),(R (R (R Z7749 u28 28) u99 99) u104 104),(R u71 Z318 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5136 u20 20) u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 (R Z2239 u99 99) 107),Z5680,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨(R u126 Z3200 126),(R Z6576 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4443 u96 96),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5246 u96 96),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R u107 Z2432 107),Z5821,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3437,(R Z6839 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z775,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z775,Z775⟩,⟨Z1822,Z5444,Z1822,Z1822⟩,⟨Z2630,Z6078,Z2630,Z2630⟩,⟨Z3647,(R Z7046 u99 99),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R Z7520 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1107,(R (R Z5063 u20 20) u84 84),Z1107,Z1107⟩,⟨(R Z2055 u56 56),(R Z5588 u96 96),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2961 121),Z6400,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4183 u20 20) u84 84),(R (R Z7768 u28 28) u116 116),(R u7 Z335 7)⟩,⟨Z1372,(R (R Z5156 u20 20) u84 84),Z1372,Z1372⟩,⟨(R u107 Z2271 107),Z5701,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3260,(R Z6632 u99 99),Z3260,Z3260⟩⟩,⟨⟨Z615,Z4494,Z615,Z615⟩,⟨(R u1 Z1675 1),Z5267,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2458,(R Z5849 u117 117),Z2458,Z2458⟩,⟨Z3500,(R (R Z6867 u99 99) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z825 1),(R Z4801 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1838,Z5472,Z1838,Z1838⟩,⟨(R Z2687 u56 56),(R Z6152 u104 104),(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3703,(R Z7154 u99 99),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3760,(R (R Z7273 u99 99) u104 104),(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4828 u76 76) u96 96),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1902,(R (R Z5516 u93 93) u96 96),Z1902,Z1902⟩,⟨(R u62 Z2792 62),Z6246,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z3999 u76 76) u96 96),Z7639,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2147,(R (R Z5628 u96 96) u117 117),Z2147,Z2147⟩,⟨(R u121 Z3057 121),(R Z6476 u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4322,(R Z7849 u116 116),(R u1 Z396 1)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R Z5189 u20 20) u84 84) u117 117),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨Z2320,Z5741,Z2320,Z2320⟩,⟨Z3341,Z6713,Z3341,Z3341⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4628,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1744,Z5302,Z1744,Z1744⟩,⟨(R u57 Z2509 57),Z5996,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3568,Z6898,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3808,Z7337,(R u65 Z31 65)⟩,⟨(R Z968 u84 84),(R Z4853 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1949,(R Z5537 u93 93),Z1949,Z1949⟩,⟨(R u120 Z2913 120),Z6304,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z292,(R (R Z4124 u20 20) u84 84),(R Z7733 u28 28),Z292⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R Z5121 u20 20) u84 84) u96 96),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2187 u110 110),Z5655,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3124,(R (R Z6550 u28 28) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u78 Z484 78),(R Z4404 u93 93),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1564,(R (R Z5231 u93 93) u117 117),Z1564,Z1564⟩,⟨(R u62 Z2365 62),Z5772,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3386,(R Z6783 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z733 71),Z4732,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1763,(R Z5429 u93 93),Z1763,Z1763⟩,⟨(R Z2585 u58 58),Z6036,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3614,(R Z6990 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R Z7461 u99 99),(R u65 Z63 65)⟩,⟨Z1077,(R Z4887 u76 76),Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R Z5567 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6363 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4164 u20 20) u84 84),(R (R Z7753 u28 28) u99 99),(R u71 Z322 71)⟩,⟨Z1341,(R (R Z5141 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2253,Z5685,Z2253,Z2253⟩,⟨Z3211,Z6592,Z3211,Z3211⟩⟩,⟨⟨Z548,(R (R Z4455 u96 96) u117 117),Z548,Z548⟩,⟨Z1614,Z5251,Z1614,Z1614⟩,⟨Z2437,Z5826,Z2437,Z2437⟩,⟨Z3446,(R Z6844 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4770 u76 76) u93 93),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1826,Z5449,Z1826,Z1826⟩,⟨Z2652,Z6090,Z2652,Z2652⟩,⟨Z3663,(R Z7080 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3886,(R Z7562 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1116,(R (R Z5068 u20 20) u84 84),Z1116,Z1116⟩,⟨(R u57 Z2093 57),(R Z5596 u96 96),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6411 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4199 u93 93),(R Z7799 u99 99),(R u7 Z339 7)⟩,⟨Z1378,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1378,Z1378⟩,⟨Z2279,Z5709,Z2279,Z2279⟩,⟨(R u126 Z3293 126),(R Z6644 u99 99),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z623 u14 14),Z4511,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u65 Z1703 65),(R Z5273 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2465,(R Z5859 u117 117),Z2465,Z2465⟩,⟨Z3506,(R Z6879 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z845 65),(R Z4806 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5488,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2722,Z6188,Z2722,Z2722⟩,⟨Z3712,(R (R Z7165 u104 104) u116 116),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3776,(R (R Z7285 u104 104) u116 116),(R u65 Z19 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4834 u76 76) u96 96) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),(R Z5521 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2842,(R Z6256 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4010 u76 76),(R (R Z7650 u28 28) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2157 u58 58),(R Z5633 u96 96),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3071,Z6500,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),Z4362,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1469 u30 30),Z5211,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2336,(R Z5748 u117 117),Z2336,Z2336⟩,⟨Z3355,(R Z6741 u99 99),Z3355,Z3355⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4644,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1751,(R Z5308 u117 117),Z1751,Z1751⟩,⟨(R u121 Z2541 121),(R Z6004 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3574,Z6920,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z35,Z3830,(R Z7377 u99 99),Z35⟩,⟨Z1032,(R Z4862 u76 76),Z1032,Z1032⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R Z5544 u93 93),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z6316,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4136 u20 20) u84 84) u93 93),(R Z7737 u28 28),(R u7 Z304 7)⟩,⟨Z1235,(R (R (R Z5126 u20 20) u84 84) u96 96),Z1235,Z1235⟩,⟨(R u107 Z2221 107),Z5662,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6556 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z499,(R Z4416 u93 93),Z499,Z499⟩,⟨Z1574,(R Z5236 u96 96),Z1574,Z1574⟩,⟨Z2411,Z5778,Z2411,Z2411⟩,⟨Z3415,(R Z6791 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z4755 u20 20) u76 76) u84 84) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1788,(R Z5433 u96 96),Z1788,Z1788⟩,⟨(R (R Z2608 u116 116) u118 118),Z6046,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3619,(R Z6995 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R (R Z7472 u99 99) u116 116),(R u65 Z67 65)⟩,⟨Z1083,(R Z4893 u76 76),Z1083,Z1083⟩,⟨(R u71 Z2023 71),(R (R Z5573 u93 93) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2953 121),(R Z6374 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4169 u20 20) u84 84),(R (R Z7759 u28 28) u104 104),(R u71 Z327 71)⟩,⟨Z1359,(R (R Z5146 u20 20) u84 84),Z1359,Z1359⟩,⟨Z2257,Z5691,Z2257,Z2257⟩,⟨(R Z3233 u64 64),(R Z6604 u99 99),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z555,(R Z4467 u96 96),Z555,Z555⟩,⟨(R (R Z1631 u28 28) u64 64),Z5257,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2441,Z5837,Z2441,Z2441⟩,⟨Z3470,(R Z6854 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u78 Z788 78),(R Z4777 u76 76),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1830,Z5454,Z1830,Z1830⟩,⟨(R (R Z2662 u99 99) u116 116),Z6108,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3672,(R (R Z7132 u28 28) u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z163,(R Z3919 u93 93),(R Z7589 u28 28),Z163⟩,⟨(R Z1126 u118 118),(R (R (R Z5088 u20 20) u84 84) u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2117 121),(R Z5603 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),(R Z6424 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4208,(R Z7813 u116 116),(R u7 Z343 7)⟩,⟨Z1386,(R (R Z5173 u20 20) u84 84),Z1386,Z1386⟩,⟨(R Z2294 u76 76),Z5715,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3317,(R Z6656 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z632 78),Z4536,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1720,Z5286,Z1720,Z1720⟩,⟨(R Z2475 u64 64),(R Z5871 u117 117),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3525,Z6886,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z853 65),(R Z4812 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5495 u117 117),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2735,Z6200,Z2735,Z2735⟩,⟨Z3735,(R Z7195 u99 99),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3750,(R (R Z7250 u28 28) u99 99),(R u1 Z4 1)⟩,⟨(R u26 Z869 26),(R (R Z4818 u76 76) u93 93),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1888,(R Z5505 u117 117),Z1888,Z1888⟩,⟨Z2744,Z6224,Z2744,Z2744⟩⟩,⟨⟨(R Z189 u76 76),(R Z3984 u76 76),(R Z7594 u28 28),(R Z189 u76 76)⟩,⟨(R u7 Z1135 7),(R (R Z5094 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),(R Z5610 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),Z6452,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4237 u117 117),(R (R Z7828 u99 99) u116 116),(R u71 Z365 71)⟩,⟨Z1391,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1391,Z1391⟩,⟨Z2302,Z5730,Z2302,Z2302⟩,⟨Z3323,(R (R Z6682 u104 104) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z683 78),Z4562,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1732,Z5293,Z1732,Z1732⟩,⟨Z2499,Z5972,Z2499,Z2499⟩,⟨Z3546,(R Z6891 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3789,Z7320,(R u65 Z24 65)⟩,⟨(R Z942 u20 20),(R Z4843 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1927,(R Z5527 u93 93),Z1927,Z1927⟩,⟨(R u120 Z2857 120),(R Z6276 u104 104),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z270,(R Z4026 u76 76),(R Z7688 u28 28),Z270⟩,⟨(R u71 Z1172 71),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2164,(R Z5641 u96 96),Z2164,Z2164⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6534 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4380 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1553,(R Z5223 u93 93),Z1553,Z1553⟩,⟨(R Z2346 u110 110),Z5763,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3375,(R Z6754 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z714 7),Z4665,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1756,(R Z5420 u93 93),Z1756,Z1756⟩,⟨Z2560,Z6020,Z2560,Z2560⟩,⟨Z3593,(R Z6957 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3840,(R Z7413 u28 28),(R u1 Z40 1)⟩,⟨Z1049,(R Z4876 u76 76),Z1049,Z1049⟩,⟨(R u7 Z1984 7),(R Z5559 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2941 57),(R Z6332 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4144 u20 20) u84 84),(R Z7742 u28 28),(R u7 Z314 7)⟩,⟨(R u121 Z1276 121),(R (R Z5132 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 (R Z2236 u99 99) 107),(R Z5668 u117 117),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6566 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4439 u96 96),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1598,(R Z5242 u96 96),Z1598,Z1598⟩,⟨(R u107 Z2428 107),Z5817,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3427,(R Z6819 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1819,(R (R Z5439 u96 96) u117 117),Z1819,Z1819⟩,⟨Z2619,Z6068,Z2619,Z2619⟩,⟨Z3642,(R Z7032 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,Z3878,Z7508,Z88⟩,⟨Z1103,(R (R (R Z5060 u20 20) u84 84) u96 96),Z1103,Z1103⟩,⟨Z2052,(R (R Z5582 u93 93) u117 117),Z2052,Z2052⟩,⟨(R u121 Z2958 121),(R Z6384 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4175 u20 20) u84 84) u117 117),(R (R Z7764 u28 28) u116 116),(R u71 Z332 71)⟩,⟨Z1368,(R (R Z5152 u20 20) u84 84),Z1368,Z1368⟩,⟨Z2262,Z5697,Z2262,Z2262⟩,⟨Z3257,Z6620,Z3257,Z3257⟩⟩,⟨⟨(R Z570 u28 28),Z4484,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u1 Z1668 1),Z5263,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2454,Z5845,Z2454,Z2454⟩,⟨Z3489,(R (R Z6864 u99 99) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z817 1),(R Z4783 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1835,Z5466,Z1835,Z1835⟩,⟨Z2669,Z6136,Z2669,Z2669⟩,⟨Z3691,(R Z7138 u99 99),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R (R Z7255 u28 28) u116 116),(R u1 Z12 1)⟩,⟨(R Z887 u20 20),(R (R Z4825 u76 76) u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1897,(R (R Z5513 u93 93) u96 96),Z1897,Z1897⟩,⟨(R u62 Z2781 62),Z6238,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z194,(R (R Z3996 u76 76) u93 93),(R (R Z7616 u99 99) u116 116),Z194⟩,⟨(R u7 Z1143 7),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2141,(R Z5625 u96 96),Z2141,Z2141⟩,⟨(R u121 Z3048 121),Z6464,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z387,Z4251,(R Z7838 u116 116),Z387⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5185 u20 20) u84 84),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2310,Z5736,Z2310,Z2310⟩,⟨Z3333,(R Z6704 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z690 78),Z4586,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1740,Z5298,Z1740,Z1740⟩,⟨(R (R Z2504 u104 104) u110 110),Z5988,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3563,Z6895,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3803,(R Z7333 u28 28),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),(R Z4848 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1936,(R Z5534 u93 93),Z1936,Z1936⟩,⟨Z2868,Z6294,Z2868,Z2868⟩⟩,⟨⟨(R u78 Z288 78),(R Z4042 u76 76),(R (R Z7716 u99 99) u116 116),(R u78 Z288 78)⟩,⟨Z1184,(R (R (R Z5117 u20 20) u84 84) u96 96),Z1184,Z1184⟩,⟨(R Z2183 u110 110),(R (R Z5648 u96 96) u117 117),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3119 u116 116),(R (R Z6544 u28 28) u99 99),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4396 u93 93),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1557,(R Z5228 u93 93),Z1557,Z1557⟩,⟨(R u62 Z2356 62),Z5768,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3382,(R Z6762 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z722 7),(R Z4716 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1760,(R Z5425 u93 93),Z1760,Z1760⟩,⟨(R Z2581 u58 58),Z6030,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3610,Z6978,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R Z7449 u28 28),(R u1 Z44 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4883 u76 76),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),(R Z5564 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),Z6354,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4160 u20 20) u84 84),(R (R Z7750 u28 28) u99 99),(R u71 Z319 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5137 u20 20) u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 (R Z2240 u99 99) 107),Z5681,(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨(R u126 Z3203 126),Z6580,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4447 u96 96),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1603 u93 93) u96 96),Z5247,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R u107 Z2433 107),Z5822,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3441,(R Z6840 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z776,(R (R (R Z4766 u20 20) u76 76) u84 84),Z776,Z776⟩,⟨Z1823,Z5446,Z1823,Z1823⟩,⟨Z2632,Z6080,Z2632,Z2632⟩,⟨Z3649,(R Z7072 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3882,(R Z7522 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R (R Z5065 u20 20) u84 84),Z1108,Z1108⟩,⟨(R Z2056 u56 56),(R Z5590 u96 96),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2962 121),Z6404,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4184 u20 20) u84 84),(R (R Z7780 u99 99) u116 116),(R u7 Z336 7)⟩,⟨Z1373,(R (R Z5165 u20 20) u84 84),Z1373,Z1373⟩,⟨(R u107 Z2273 107),(R Z5703 u117 117),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3263,(R (R Z6634 u99 99) u104 104),Z3263,Z3263⟩⟩,⟨⟨Z618,(R Z4498 u117 117),Z618,Z618⟩,⟨(R u65 Z1692 65),Z5269,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2459,Z5852,Z2459,Z2459⟩,⟨Z3501,(R Z6872 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z827 1),(R Z4802 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1844,Z5482,Z1844,Z1844⟩,⟨(R (R Z2689 u20 20) u56 56),Z6172,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3707,(R (R Z7156 u99 99) u116 116),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3762,(R Z7274 u99 99),(R u1 Z16 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4830 u76 76) u96 96),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1908,(R (R (R Z5517 u93 93) u96 96) u117 117),Z1908,Z1908⟩,⟨Z2825,Z6248,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4002 u76 76),(R Z7641 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2149,(R Z5630 u96 96),Z2149,Z2149⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6484,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4326,(R Z7851 u116 116),(R u1 Z398 1)⟩,⟨Z1458,(R (R Z5192 u20 20) u84 84),Z1458,Z1458⟩,⟨Z2321,Z5742,Z2321,Z2321⟩,⟨Z3351,(R Z6724 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4630,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1746,(R Z5303 u117 117),Z1746,Z1746⟩,⟨(R u57 Z2512 57),Z5998,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3569,(R Z6899 u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R Z7341 u116 116),(R u65 Z32 65)⟩,⟨Z969,(R (R Z4855 u76 76) u117 117),Z969,Z969⟩,⟨Z1957,(R (R Z5538 u93 93) u117 117),Z1957,Z1957⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),Z6308,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4130 u20 20) u84 84),(R (R Z7734 u28 28) u99 99),(R u78 Z293 78)⟩,⟨(R u120 Z1212 120),(R (R (R Z5122 u20 20) u84 84) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2188 u110 110),Z5657,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6552 u28 28) u104 104),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4407 u93 93) u117 117),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1566,(R Z5233 u93 93),Z1566,Z1566⟩,⟨(R Z2370 u14 14),Z5773,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3388,(R Z6786 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1764,(R Z5430 u93 93),Z1764,Z1764⟩,⟨(R Z2586 u58 58),Z6040,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3615,(R Z6992 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,(R Z7463 u104 104),(R u65 Z64 65)⟩,⟨Z1079,(R Z4888 u76 76),Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R (R Z5568 u93 93) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2949 121),(R Z6364 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4166 u20 20) u84 84),(R (R Z7754 u28 28) u104 104),(R u71 Z324 71)⟩,⟨Z1352,(R (R Z5142 u20 20) u84 84),Z1352,Z1352⟩,⟨Z2254,Z5687,Z2254,Z2254⟩,⟨Z3230,(R Z6596 u116 116),Z3230,Z3230⟩⟩,⟨⟨Z550,(R (R Z4456 u96 96) u117 117),Z550,Z550⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5252,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2438 107),Z5831,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3447,(R Z6845 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4771 u76 76) u96 96),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1827,(R Z5450 u117 117),Z1827,Z1827⟩,⟨Z2657,Z6092,Z2657,Z2657⟩,⟨Z3665,(R Z7097 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,(R Z3895 u76 76),(R Z7568 u28 28),Z141⟩,⟨Z1119,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1119,Z1119⟩,⟨(R Z2105 u43 43),(R Z5597 u96 96),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6412 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4203 u96 96),(R Z7800 u99 99),(R u7 Z340 7)⟩,⟨Z1379,(R (R Z5170 u20 20) u84 84),Z1379,Z1379⟩,⟨Z2280,Z5710,Z2280,Z2280⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z6646 u99 99) u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z625,Z4516,Z625,Z625⟩,⟨(R u65 Z1704 65),Z5275,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2467,Z5862,Z2467,Z2467⟩,⟨Z3519,(R Z6881 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z847 65),(R Z4807 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z5489,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z2723,Z6192,Z2723,Z2723⟩,⟨Z3713,(R Z7168 u116 116),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3778,(R Z7290 u116 116),(R u65 Z20 65)⟩,⟨Z917,(R (R Z4837 u76 76) u96 96),Z917,Z917⟩,⟨(R Z1922 u117 117),(R Z5522 u93 93),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2843,Z6260,Z2843,Z2843⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4018 u76 76),(R (R Z7671 u99 99) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2159 u58 58),(R (R Z5634 u96 96) u117 117),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3079,(R Z6508 u99 99),Z3079,Z3079⟩⟩,⟨⟨(R u65 Z422 65),Z4366,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1470 u30 30),Z5216,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2339,(R Z5749 u117 117),Z2339,Z2339⟩,⟨Z3357,(R Z6743 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z705,Z4646,Z705,Z705⟩,⟨Z1752,(R Z5309 u117 117),Z1752,Z1752⟩,⟨(R u121 Z2542 121),Z6008,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3575,Z6926,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3833,(R (R Z7378 u99 99) u104 104),(R u1 Z36 1)⟩,⟨Z1038,(R Z4863 u76 76),Z1038,Z1038⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5545 u93 93),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),Z6318,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4137 u20 20) u84 84) u96 96),(R Z7738 u28 28),(R u7 Z305 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5127 u20 20) u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u107 Z2222 107),Z5664,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6558 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z514,(R Z4418 u93 93),Z514,Z514⟩,⟨Z1577,(R Z5237 u96 96),Z1577,Z1577⟩,⟨Z2415,Z5782,Z2415,Z2415⟩,⟨Z3417,(R Z6808 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1789 u43 43),(R Z5435 u96 96),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2611 u118 118),Z6048,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3620,(R (R Z6996 u28 28) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R (R Z7481 u104 104) u116 116),(R u65 Z68 65)⟩,⟨Z1088,(R Z4897 u76 76),Z1088,Z1088⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5576 u93 93),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z2954 121),(R Z6376 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4170 u20 20) u84 84),(R (R Z7760 u28 28) u104 104),(R u71 Z328 71)⟩,⟨Z1361,(R (R Z5147 u20 20) u84 84),Z1361,Z1361⟩,⟨Z2258,Z5692,Z2258,Z2258⟩,⟨(R Z3234 u64 64),(R Z6610 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z557,Z4470,Z557,Z557⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5258,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2443,Z5838,Z2443,Z2443⟩,⟨Z3471,(R Z6856 u99 99),Z3471,Z3471⟩⟩,⟨⟨(R u78 Z799 78),(R Z4778 u76 76),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1831,Z5457,Z1831,Z1831⟩,⟨(R (R Z2663 u99 99) u116 116),Z6112,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3675,(R Z7133 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z3978 u20 20) u76 76) u84 84),(R (R Z7590 u28 28) u99 99),(R Z164 u20 20)⟩,⟨(R Z1127 u118 118),(R (R (R Z5089 u20 20) u84 84) u96 96),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2119 121),(R (R Z5604 u96 96) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z6428,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4212,(R (R Z7823 u99 99) u104 104),(R u7 Z344 7)⟩,⟨Z1387,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1387,Z1387⟩,⟨Z2295,Z5716,Z2295,Z2295⟩,⟨Z3318,Z6664,Z3318,Z3318⟩⟩,⟨⟨(R Z651 u93 93),(R Z4540 u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1723,Z5287,Z1723,Z1723⟩,⟨(R Z2477 u64 64),Z5956,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3527,Z6887,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4813 u76 76) u93 93) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z5497,Z1871,Z1871⟩,⟨Z2738,Z6204,Z2738,Z2738⟩,⟨Z3737,(R Z7200 u116 116),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3752,(R Z7251 u28 28),(R u1 Z5 1)⟩,⟨(R u26 Z873 26),(R (R Z4819 u76 76) u93 93),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1893,Z5508,Z1893,Z1893⟩,⟨Z2745,(R Z6228 u116 116),Z2745,Z2745⟩⟩,⟨⟨(R Z190 u84 84),(R Z3990 u76 76),(R (R Z7595 u28 28) u116 116),(R Z190 u84 84)⟩,⟨(R u7 Z1137 7),(R (R Z5095 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),(R Z5611 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3045 121),(R Z6454 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4239 u117 117),(R (R Z7830 u99 99) u116 116),(R u71 Z366 71)⟩,⟨Z1392,(R (R Z5181 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2304,Z5731,Z2304,Z2304⟩,⟨Z3325,(R (R Z6684 u104 104) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z684 78),Z4570,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1734,(R Z5294 u117 117),Z1734,Z1734⟩,⟨(R (R Z2501 u104 104) u110 110),Z5976,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3547,Z6892,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3799,(R Z7322 u28 28),(R u65 Z25 65)⟩,⟨Z943,(R Z4844 u76 76),Z943,Z943⟩,⟨Z1928,(R (R Z5528 u93 93) u117 117),Z1928,Z1928⟩,⟨(R u120 Z2858 120),Z6284,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4027 u76 76),(R Z7693 u28 28),(R Z271 u14 14)⟩,⟨(R u71 Z1174 71),(R (R (R Z5114 u20 20) u84 84) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2166,(R Z5642 u96 96),Z2166,Z2166⟩,⟨Z3107,(R Z6536 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z431 65),(R Z4383 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1554,(R Z5224 u93 93),Z1554,Z1554⟩,⟨Z2347,(R Z5764 u117 117),Z2347,Z2347⟩,⟨Z3376,(R Z6757 u99 99),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z716 7),Z4691,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1757,(R Z5421 u93 93),Z1757,Z1757⟩,⟨Z2566,(R Z6022 u116 116),Z2566,Z2566⟩,⟨Z3594,(R Z6961 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R Z7442 u116 116),(R u1 Z41 1)⟩,⟨(R Z1070 u93 93),(R Z4877 u76 76),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1986 7),(R Z5560 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2942 57),Z6340,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4149 u20 20) u84 84),(R (R Z7743 u28 28) u104 104),(R u7 Z316 7)⟩,⟨(R u121 Z1277 121),(R (R Z5133 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 (R Z2237 u99 99) 107),Z5670,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨(R u126 Z3195 126),(R Z6568 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z531,(R Z4440 u96 96),Z531,Z531⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R Z5243 u96 96) u117 117),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2430,Z5818,Z2430,Z2430⟩,⟨Z3428,(R Z6822 u99 99),Z3428,Z3428⟩⟩,⟨⟨Z754,(R (R (R Z4762 u20 20) u76 76) u84 84),Z754,Z754⟩,⟨Z1820,(R Z5441 u96 96),Z1820,Z1820⟩,⟨Z2620,Z6070,Z2620,Z2620⟩,⟨Z3644,Z7037,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3879,(R Z7510 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1104,(R (R Z5061 u20 20) u84 84),Z1104,Z1104⟩,⟨(R Z2053 u56 56),(R (R Z5583 u93 93) u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2959 121),Z6390,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z7765 u28 28),(R u71 Z333 71)⟩,⟨Z1369,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1369,Z1369⟩,⟨(R u107 Z2269 107),(R Z5698 u117 117),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3258,(R Z6622 u116 116),Z3258,Z3258⟩⟩,⟨⟨(R Z572 u28 28),Z4486,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u1 Z1672 1),(R Z5264 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2455,Z5846,Z2455,Z2455⟩,⟨Z3495,(R Z6865 u99 99),Z3495,Z3495⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4799 u76 76) u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1836,(R Z5469 u117 117),Z1836,Z1836⟩,⟨Z2674,(R Z6144 u99 99),Z2674,Z2674⟩,⟨Z3692,(R Z7145 u99 99),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3757,(R Z7263 u116 116),(R u1 Z13 1)⟩,⟨Z897,(R (R Z4826 u76 76) u96 96),Z897,Z897⟩,⟨Z1898,(R (R Z5514 u93 93) u96 96),Z1898,Z1898⟩,⟨(R u62 Z2789 62),Z6240,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3997 u76 76) u96 96),(R (R Z7625 u104 104) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5100 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2143,(R Z5626 u96 96),Z2143,Z2143⟩,⟨(R u121 Z3055 121),(R Z6468 u99 99),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4314 u93 93),(R (R Z7844 u104 104) u116 116),(R u1 Z389 1)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5186 u20 20) u84 84),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2313,Z5737,Z2313,Z2313⟩,⟨Z3337,Z6708,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z692 78),Z4587,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1741,(R Z5299 u117 117),Z1741,Z1741⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z5990 u28 28),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3564,(R Z6896 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3805,Z7335,(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R Z4849 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1937,(R Z5535 u93 93),Z1937,Z1937⟩,⟨Z2869,Z6296,Z2869,Z2869⟩⟩,⟨⟨(R u78 Z290 78),(R Z4046 u76 76),(R (R Z7725 u104 104) u116 116),(R u78 Z290 78)⟩,⟨(R Z1203 u20 20),(R (R (R Z5119 u20 20) u84 84) u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2185 u110 110),(R (R Z5649 u96 96) u117 117),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3120,(R Z6546 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R Z462 u14 14),(R Z4399 u93 93),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1560,(R Z5229 u93 93),Z1560,Z1560⟩,⟨(R u62 Z2360 62),Z5769,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3384,Z6767,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z723 7),(R Z4719 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1761,(R Z5426 u93 93),Z1761,Z1761⟩,⟨(R Z2582 u58 58),Z6031,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3611,(R Z6980 u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R Z7450 u28 28),(R u1 Z45 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4884 u76 76),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R Z5565 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2946 57),Z6360,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4162 u20 20) u84 84),(R (R Z7751 u28 28) u99 99),(R u71 Z320 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5138 u20 20) u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z5682,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R u126 Z3206 126),(R Z6584 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4448 u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1604 u96 96),Z5248,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u107 Z2434 107),Z5823,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3443,(R (R Z6841 u28 28) u99 99),Z3443,Z3443⟩⟩,⟨⟨Z777,(R (R (R Z4767 u20 20) u76 76) u84 84),Z777,Z777⟩,⟨Z1824,Z5447,Z1824,Z1824⟩,⟨Z2634,(R Z6082 u104 104),Z2634,Z2634⟩,⟨Z3651,(R Z7075 u99 99),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3883,(R (R Z7529 u28 28) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1113,(R (R Z5066 u20 20) u84 84),Z1113,Z1113⟩,⟨Z2083,(R Z5591 u96 96),Z2083,Z2083⟩,⟨(R u121 Z2963 121),Z6408,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4187 u20 20) u84 84),(R Z7792 u116 116),(R u7 Z337 7)⟩,⟨Z1375,(R (R Z5166 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u107 Z2274 107),(R Z5704 u117 117),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3291 126),(R (R Z6636 u99 99) u104 104),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z620 u14 14),Z4506,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u65 Z1694 65),Z5270,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2461,Z5856,Z2461,Z2461⟩,⟨Z3503,(R Z6874 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z840 65),(R Z4803 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1859,Z5483,Z1859,Z1859⟩,⟨(R (R Z2691 u20 20) u56 56),Z6176,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,⟨Z3708,(R Z7158 u104 104),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3763,(R Z7275 u99 99),(R u1 Z17 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4831 u76 76) u96 96),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1919,(R (R Z5519 u93 93) u96 96),Z1919,Z1919⟩,⟨Z2836,Z6252,Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4004 u76 76),(R Z7643 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2151,(R Z5631 u96 96),Z2151,Z2151⟩,⟨(R u121 Z3059 121),(R Z6488 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4330,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,(R Z5208 u93 93),Z1461,Z1461⟩,⟨Z2332,(R Z5743 u117 117),Z2332,Z2332⟩,⟨Z3352,(R Z6729 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4632,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1749,Z5305,Z1749,Z1749⟩,⟨(R u57 Z2518 57),Z6000,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3570,Z6900,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3824,(R Z7353 u28 28),(R u65 Z33 65)⟩,⟨Z1023,(R Z4857 u76 76),Z1023,Z1023⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R Z5540 u93 93),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6310 u28 28),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨Z296,(R (R Z4131 u20 20) u84 84),(R Z7735 u28 28),Z296⟩,⟨(R u120 Z1224 120),(R (R (R (R Z5123 u20 20) u84 84) u96 96) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2216 107),(R Z5659 u117 117),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6554 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z493,(R (R Z4408 u93 93) u117 117),Z493,Z493⟩,⟨Z1568,(R Z5234 u93 93),Z1568,Z1568⟩,⟨Z2401,(R Z5775 u117 117),Z2401,Z2401⟩,⟨Z3390,(R Z6788 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1768,(R Z5431 u96 96),Z1768,Z1768⟩,⟨Z2596,Z6042,Z2596,Z2596⟩,⟨Z3616,(R Z6993 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R (R Z7469 u99 99) u104 104),(R u65 Z65 65)⟩,⟨Z1080,(R (R Z4890 u76 76) u117 117),Z1080,Z1080⟩,⟨(R u71 Z2018 71),(R Z5570 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),Z6366,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4167 u20 20) u84 84),(R Z7755 u28 28),(R u71 Z325 71)⟩,⟨Z1355,(R (R Z5143 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2255,Z5688,Z2255,Z2255⟩,⟨Z3231,Z6600,Z3231,Z3231⟩⟩,⟨⟨Z551,(R Z4462 u96 96),Z551,Z551⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5254 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2439 107),(R Z5833 u117 117),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3449,(R (R Z6846 u28 28) u116 116),Z3449,Z3449⟩⟩,⟨⟨(R Z782 u14 14),(R Z4772 u76 76),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1828,Z5452,Z1828,Z1828⟩,⟨(R (R Z2660 u99 99) u116 116),Z6098,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3668,Z7098,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z159,Z3915,(R Z7578 u28 28),Z159⟩,⟨(R Z1124 u118 118),(R (R Z5071 u20 20) u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5600 u96 96),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6416,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4204 u96 96),(R (R Z7801 u99 99) u116 116),(R u7 Z341 7)⟩,⟨Z1381,(R (R Z5171 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2282,Z5711,Z2282,Z2282⟩,⟨(R u126 Z3302 126),(R (R Z6648 u99 99) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z626 78),Z4524,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1706 u99 99),Z5276,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2469,(R Z5864 u117 117),Z2469,Z2469⟩,⟨Z3521,Z6884,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z849 65),(R Z4808 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z5490 u117 117),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2729,(R Z6194 u28 28),Z2729,Z2729⟩,⟨Z3715,Z7176,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,Z7295,(R u65 Z21 65)⟩,⟨(R Z938 u20 20),(R Z4839 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1923 u117 117),(R Z5524 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2848 u56 56),Z6264,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z247,(R Z4020 u76 76),(R Z7676 u116 116),Z247⟩,⟨(R u71 Z1167 71),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2160 u58 58),(R Z5636 u96 96),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6512,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4371 u93 93) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1471 u30 30),(R Z5218 u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2342 u110 110),Z5752,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3359,Z6744,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z707 7),Z4648,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1753,Z5312,Z1753,Z1753⟩,⟨(R u121 Z2547 121),(R Z6010 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3579,Z6934,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3835,(R Z7401 u28 28),(R u1 Z37 1)⟩,⟨Z1044,(R (R Z4864 u76 76) u117 117),Z1044,Z1044⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R Z5547 u93 93) u117 117),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2938 57),(R Z6324 u99 99),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4138 u20 20) u84 84) u96 96),(R (R Z7739 u28 28) u116 116),(R u7 Z308 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5128 u20 20) u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u107 Z2225 107),Z5665,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6560 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4422 u96 96),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1578,(R Z5239 u96 96),Z1578,Z1578⟩,⟨(R Z2423 u43 43),(R Z5784 u117 117),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3422,(R Z6811 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1790 u43 43),(R Z5436 u96 96),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6052,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3632,(R Z6997 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R Z7484 u116 116),(R u65 Z69 65)⟩,⟨(R Z1098 u30 30),(R (R Z4900 u76 76) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2035,(R (R Z5577 u93 93) u117 117),Z2035,Z2035⟩,⟨(R u121 Z2955 121),Z6378,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4171 u20 20) u84 84),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u71 Z329 71)⟩,⟨(R Z1363 u28 28),(R (R Z5149 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2259,Z5693,Z2259,Z2259⟩,⟨(R Z3235 u64 64),(R Z6612 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z559,Z4472,Z559,Z559⟩,⟨Z1659,Z5260,Z1659,Z1659⟩,⟨(R u107 Z2444 107),(R Z5839 u117 117),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3472,(R Z6858 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z4779 u76 76),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1832,Z5459,Z1832,Z1832⟩,⟨(R (R Z2664 u99 99) u116 116),Z6114,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3677,(R Z7134 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z3979 u20 20) u76 76) u84 84),(R Z7591 u28 28),(R Z166 u20 20)⟩,⟨(R Z1128 u118 118),(R (R Z5090 u20 20) u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5606 u96 96),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3022 57),(R Z6432 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4215,(R (R Z7824 u99 99) u104 104),(R u71 Z361 71)⟩,⟨Z1388,(R (R Z5176 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2297,Z5725,Z2297,Z2297⟩,⟨Z3319,(R Z6668 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z679 78),Z4548,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1724,(R Z5288 u117 117),Z1724,Z1724⟩,⟨(R Z2479 u64 64),Z5960,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3530,Z6888,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4814 u76 76) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1874,Z5498,Z1874,Z1874⟩,⟨Z2740,(R Z6208 u99 99),Z2740,Z2740⟩,⟨Z3739,(R Z7217 u28 28),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3753,(R (R Z7252 u28 28) u104 104),(R u1 Z6 1)⟩,⟨(R u26 Z882 26),(R (R Z4820 u76 76) u93 93),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1894,(R (R Z5509 u93 93) u96 96),Z1894,Z1894⟩,⟨(R u62 Z2777 62),Z6232,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z3994 u76 76) u93 93),(R Z7596 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),(R (R Z5096 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,(R Z5615 u96 96),Z2136,Z2136⟩,⟨(R u121 Z3046 121),(R Z6456 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4240 u117 117),(R (R Z7832 u99 99) u116 116),(R u71 Z368 71)⟩,⟨Z1393,(R (R Z5182 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2306,Z5732,Z2306,Z2306⟩,⟨Z3326,(R Z6688 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z686 78),(R Z4575 u117 117),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1735,Z5296,Z1735,Z1735⟩,⟨(R (R Z2502 u104 104) u110 110),Z5980,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3550,Z6893,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3800,Z7326,(R u65 Z26 65)⟩,⟨Z958,(R (R Z4845 u76 76) u117 117),Z958,Z958⟩,⟨Z1931,(R Z5530 u93 93),Z1931,Z1931⟩,⟨(R u120 Z2859 120),(R Z6288 u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4028 u76 76),(R (R Z7695 u28 28) u116 116),(R Z272 u14 14)⟩,⟨(R u71 Z1175 71),(R (R (R Z5115 u20 20) u84 84) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2171,(R Z5645 u96 96),Z2171,Z2171⟩,⟨Z3116,(R Z6538 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z436,(R Z4392 u93 93),Z436,Z436⟩,⟨Z1555,(R Z5225 u93 93),Z1555,Z1555⟩,⟨(R u62 Z2351 62),Z5766,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3378,(R Z6759 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z719 7),Z4692,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,(R Z5423 u93 93),Z1758,Z1758⟩,⟨Z2573,(R Z6024 u116 116),Z2573,Z2573⟩,⟨Z3596,(R Z6972 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R Z7444 u28 28),(R u1 Z42 1)⟩,⟨(R Z1072 u117 117),(R Z4878 u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1987 7),(R Z5561 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2943 57),(R Z6344 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4150 u20 20) u84 84),(R (R Z7746 u28 28) u116 116),(R u7 Z317 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z5134 u20 20) u84 84) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2238 107),Z5671,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3199 126),Z6572,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4441 u96 96),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5245 u96 96),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2431,(R Z5819 u117 117),Z2431,Z2431⟩,⟨Z3430,(R Z6827 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z758,(R (R (R Z4763 u20 20) u76 76) u84 84),Z758,Z758⟩,⟨Z1821,(R Z5442 u96 96),Z1821,Z1821⟩,⟨Z2623,(R Z6076 u99 99),Z2623,Z2623⟩,⟨Z3645,(R Z7043 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3880,Z7518,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R (R Z5062 u20 20) u84 84),Z1105,Z1105⟩,⟨(R Z2054 u56 56),(R Z5586 u93 93),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2960 121),Z6392,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z334,(R (R Z4182 u20 20) u84 84),(R (R Z7766 u28 28) u116 116),Z334⟩,⟨Z1370,(R (R Z5155 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u107 Z2270 107),Z5700,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3259,Z6628,Z3259,Z3259⟩⟩,⟨⟨Z599,Z4488,Z599,Z599⟩,⟨(R u1 Z1674 1),Z5266,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2456,(R Z5848 u117 117),Z2456,Z2456⟩,⟨Z3498,(R Z6866 u99 99),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4800 u76 76) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1837,Z5471,Z1837,Z1837⟩,⟨Z2680,Z6148,Z2680,Z2680⟩,⟨Z3696,(R (R Z7153 u99 99) u104 104),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3759,(R Z7265 u99 99),(R u1 Z14 1)⟩,⟨Z909,(R (R Z4827 u76 76) u96 96),Z909,Z909⟩,⟨Z1899,(R (R Z5515 u93 93) u96 96),Z1899,Z1899⟩,⟨(R u62 Z2790 62),Z6244,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z3998 u76 76) u96 96),(R Z7628 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5101 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2145,(R Z5627 u96 96),Z2145,Z2145⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6472,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4319 u96 96),(R (R Z7848 u104 104) u116 116),(R u1 Z392 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z5188 u20 20) u84 84) u117 117),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2316,(R Z5739 u117 117),Z2316,Z2316⟩,⟨Z3339,(R Z6712 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z695 78),Z4624,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1743,Z5301,Z1743,Z1743⟩,⟨Z2507,(R Z5992 u28 28),Z2507,Z2507⟩,⟨Z3566,Z6897,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3806,(R Z7336 u99 99),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),(R Z4852 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1945,(R Z5536 u93 93),Z1945,Z1945⟩,⟨(R Z2877 u117 117),Z6300,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4047 u76 76),(R Z7728 u116 116),(R u78 Z291 78)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R (R Z5120 u20 20) u84 84) u96 96),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2186,(R Z5652 u96 96),Z2186,Z2186⟩,⟨(R Z3121 u116 116),(R Z6548 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4400 u93 93),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1563,(R Z5230 u93 93),Z1563,Z1563⟩,⟨(R u62 Z2362 62),(R Z5770 u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3385,(R Z6777 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z725 7),Z4730,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1762,(R (R Z5427 u93 93) u117 117),Z1762,Z1762⟩,⟨(R Z2584 u58 58),Z6032,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3613,Z6988,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R (R Z7451 u28 28) u116 116),(R u65 Z62 65)⟩,⟨Z1076,(R (R Z4885 u76 76) u117 117),Z1076,Z1076⟩,⟨(R u7 Z1995 7),(R Z5566 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),(R Z6362 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4163 u20 20) u84 84),(R (R (R Z7752 u28 28) u99 99) u116 116),(R u71 Z321 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5140 u20 20) u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2242,(R Z5683 u117 117),Z2242,Z2242⟩,⟨(R u126 (R (R Z3210 u110 110) u118 118) 126),Z6588,(R u126 (R (R Z3210 u110 110) u118 118) 126),(R u126 (R (R Z3210 u110 110) u118 118) 126)⟩⟩,⟨⟨Z547,(R Z4450 u96 96),Z547,Z547⟩,⟨(R Z1605 u93 93),Z5250,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2435,(R Z5824 u117 117),Z2435,Z2435⟩,⟨Z3445,(R (R Z6843 u28 28) u104 104),Z3445,Z3445⟩⟩,⟨⟨Z778,(R Z4769 u76 76),Z778,Z778⟩,⟨Z1825,Z5448,Z1825,Z1825⟩,⟨Z2635,(R Z6084 u104 104),Z2635,Z2635⟩,⟨Z3656,Z7079,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3885,(R Z7558 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R (R Z5067 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u57 Z2089 57),(R Z5592 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2964 121),(R Z6410 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4197 u93 93),(R (R Z7798 u99 99) u104 104),(R u7 Z338 7)⟩,⟨Z1376,(R (R Z5167 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u107 Z2276 107),Z5707,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6640 u99 99),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R Z621 u14 14),Z4510,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1695 65),Z5271,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2463,(R Z5858 u117 117),Z2463,Z2463⟩,⟨Z3505,(R (R Z6876 u104 104) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z843 65),(R Z4805 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z5487,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R (R Z2692 u20 20) u56 56),Z6184,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3710,Z7159,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,(R (R Z7276 u99 99) u116 116),(R u1 Z18 1)⟩,⟨(R Z915 u90 90),(R (R Z4832 u76 76) u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1920 u117 117),(R (R Z5520 u93 93) u96 96),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2839,(R Z6254 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4006 u76 76),(R Z7648 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2154,(R Z5632 u96 96),Z2154,Z2154⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6492,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4340,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1464,(R Z5209 u96 96),Z1464,Z1464⟩,⟨Z2334,Z5746,Z2334,Z2334⟩,⟨Z3353,(R Z6738 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4636 u117 117),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1750,Z5306,Z1750,Z1750⟩,⟨(R u121 Z2535 121),(R Z6002 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3572,Z6905,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3825,(R (R Z7360 u28 28) u116 116),(R u65 Z34 65)⟩,⟨Z1030,(R Z4861 u76 76),Z1030,Z1030⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5543 u93 93),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R Z6312 u28 28),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4135 u20 20) u84 84) u93 93),(R (R Z7736 u28 28) u104 104),(R u7 Z302 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z5125 u20 20) u84 84) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u107 Z2219 107),Z5661,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6555 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z496,(R Z4414 u93 93),Z496,Z496⟩,⟨Z1571,(R Z5235 u96 96),Z1571,Z1571⟩,⟨Z2404,Z5777,Z2404,Z2404⟩,⟨Z3413,Z6790,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1787 u43 43),(R Z5432 u96 96),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6044,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3618,(R (R Z6994 u28 28) u99 99),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R Z7470 u99 99),(R u65 Z66 65)⟩,⟨Z1082,(R Z4892 u76 76),Z1082,Z1082⟩,⟨(R u71 Z2019 71),(R Z5571 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2952 121),Z6370,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4168 u20 20) u84 84),(R (R Z7757 u28 28) u116 116),(R u71 Z326 71)⟩,⟨Z1358,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1358,Z1358⟩,⟨Z2256,(R Z5689 u117 117),Z2256,Z2256⟩,⟨(R Z3232 u64 64),(R Z6602 u99 99),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z553,(R Z4464 u96 96),Z553,Z553⟩,⟨(R (R Z1630 u30 30) u64 64),Z5256,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u107 Z2440 107),(R Z5834 u117 117),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3469,(R Z6847 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z783,(R Z4774 u76 76),Z783,Z783⟩,⟨Z1829,Z5453,Z1829,Z1829⟩,⟨(R Z2661 u116 116),Z6104,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3670,(R Z7128 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3918 u93 93),(R Z7588 u28 28),(R Z162 u20 20)⟩,⟨(R Z1125 u118 118),(R (R Z5072 u20 20) u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2115 121),(R Z5601 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,Z6420,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z342 7),Z4206,(R (R Z7810 u104 104) u116 116),(R u7 Z342 7)⟩,⟨Z1384,(R (R Z5172 u20 20) u84 84),Z1384,Z1384⟩,⟨Z2285,(R Z5713 u117 117),Z2285,Z2285⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6652 u99 99),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u78 Z629 78),Z4528,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1712,Z5285,Z1712,Z1712⟩,⟨Z2472,(R Z5865 u117 117),Z2472,Z2472⟩,⟨Z3524,Z6885,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4809 u76 76) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),Z5492,(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨Z2732,(R Z6196 u28 28),Z2732,Z2732⟩,⟨Z3733,(R Z7192 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3782,(R Z7305 u116 116),(R u65 Z22 65)⟩,⟨(R Z940 u20 20),(R Z4841 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1924,(R Z5525 u93 93),Z1924,Z1924⟩,⟨(R Z2850 u56 56),(R Z6268 u99 99),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4022 u76 76),(R (R Z7680 u104 104) u116 116),(R Z268 u14 14)⟩,⟨(R u71 Z1169 71),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2161 u58 58),(R Z5637 u96 96),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6516 u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4372 u93 93) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1472 u30 30),Z5221,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2344 u110 110),Z5761,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3372,Z6745,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z710 7),Z4652,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1754,(R (R Z5418 u93 93) u96 96),Z1754,Z1754⟩,⟨(R u121 Z2548 121),(R Z6012 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,(R Z6944 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3837,(R Z7406 u104 104),(R u1 Z38 1)⟩,⟨Z1046,(R Z4866 u76 76),Z1046,Z1046⟩,⟨Z1977,(R Z5549 u93 93),Z1977,Z1977⟩,⟨(R u57 Z2939 57),Z6328,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4139 u20 20) u84 84) u96 96),(R Z7740 u28 28),(R u7 Z309 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5130 u20 20) u84 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u107 Z2228 107),Z5666,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 Z3182 62),(R (R Z6562 u28 28) u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4428 u96 96),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1579,(R Z5240 u96 96),Z1579,Z1579⟩,⟨(R Z2426 u43 43),(R Z5785 u117 117),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3424,(R Z6813 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1791 u43 43),(R Z5437 u96 96),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2613,Z6056,Z2613,Z2613⟩,⟨Z3633,(R (R Z6999 u28 28) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R Z7488 u116 116),(R u65 Z70 65)⟩,⟨(R Z1101 u30 30),(R (R Z5058 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2041,(R Z5579 u93 93),Z2041,Z2041⟩,⟨(R u121 Z2956 121),Z6380,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4173 u20 20) u84 84) u117 117),(R (R Z7762 u28 28) u104 104),(R u71 Z330 71)⟩,⟨(R Z1364 u28 28),(R (R Z5150 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2260,(R Z5694 u117 117),Z2260,Z2260⟩,⟨Z3247,Z6614,Z3247,Z3247⟩⟩,⟨⟨Z561,Z4474,Z561,Z561⟩,⟨(R u1 Z1663 1),Z5261,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2446 107),Z5841,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3475,Z6859,Z3475,Z3475⟩⟩,⟨⟨Z811,(R (R Z4780 u76 76) u117 117),Z811,Z811⟩,⟨Z1833,(R Z5460 u117 117),Z1833,Z1833⟩,⟨(R Z2665 u99 99),Z6124,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3689,(R (R Z7135 u28 28) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z180,(R (R (R Z3980 u20 20) u76 76) u84 84),(R (R Z7592 u28 28) u104 104),Z180⟩,⟨Z1129,(R (R Z5091 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5607 u96 96),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3029 57),Z6440,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4228,(R (R (R Z7825 u99 99) u104 104) u116 116),(R u71 Z362 71)⟩,⟨Z1389,(R (R Z5177 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2299,Z5726,Z2299,Z2299⟩,⟨Z3321,Z6672,Z3321,Z3321⟩⟩,⟨⟨(R u78 Z680 78),Z4551,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1726,Z5290,Z1726,Z1726⟩,⟨(R Z2480 u64 64),Z5964,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3531,Z6889,Z3531,Z3531⟩⟩,⟨⟨Z859,(R (R Z4815 u76 76) u93 93),Z859,Z859⟩,⟨Z1879,(R Z5499 u117 117),Z1879,Z1879⟩,⟨Z2741,Z6212,Z2741,Z2741⟩,⟨Z3741,(R Z7238 u28 28),Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40532 ok40532)
